/-
# Green slime: computed indices in constructor return types

McBride's rule for indexed inductive families: in a constructor's
**return type**, every index should be a variable, or a constructor
applied to variables — never a *function* applied to anything. A
function application in that position ("green slime") is not invertible,
so `cases`, `injection` and dependent pattern matching cannot decompose
it. Every proof over the family then has to transport across an equation
the unifier refuses to solve.

The damage is not unsoundness — a slimed development can still be
kernel-checked. The damage is that the *statements* bend to fit what can
be case-analysed: normalisation gets welded into the indices so the
computed forms come out syntactically equal, and the judgment silently
stops being the one the source defines. That is a fidelity failure, and
it is invisible from a green build.

`#slime J` reports, for each constructor of `J`, which indices of its
conclusion are computed and which function heads compute them.

Inert (clean): free variables, sorts, literals, constructor applications
and type formers, recursively — and `Nat` offsets (`n + 1`), which the
unifier inverts natively, so height-indexed families are not slimed. Everything else is reported, named by the
head symbol that does the computing — including a schematic function
applied to an argument (`Δs i`), which is equally uninvertible.

Premises are NOT examined. Computation in a premise (`LaxND (φ :: Γ) ψ`)
is harmless and normal; only the return type matters.

This command reports; it does not fail a build. FRJ carries slime today,
and a check that broke the build would leave the repo unbuildable.
-/
import Lean

open Lean Elab Command Meta

namespace Audit

/-- What walking an index found.

    `opaque` is the real thing: the head is stuck, so the unifier cannot
    invert it.  `transparent` is a head that WHNFs to a constructor
    application — a notation-level abbreviation.  The unifier unfolds it and
    inverts it after all, so it is a style finding, not a fidelity one, and
    it is reported separately rather than counted as slime.

    The distinction is not cosmetic: without it the check flags every
    abbreviation used in a rule, and a check that flags everything is worth
    nothing (see the `slime` skill §6). -/
private inductive Verdict where
  | opaque (h : Name)
  | transparent (h : Name)
  | fixed (h : Name)

/-- Is this argument a type (its own type is a sort)? -/
private def isTypeArg (a : Expr) : MetaM Bool := do
  try return (← whnf (← inferType a)).isSort catch _ => return false

/-- Is this expression's head a constructor, a type former or a sort? -/
private def inertHead (e : Expr) : MetaM Bool := do
  match e.getAppFn with
  | .const c _ =>
      match ← getConstInfo c with
      | .ctorInfo _ | .inductInfo _ => return true
      | _ => return false
  | .sort _ => return true
  | _ => return false

/-- `none` = inert; `some v` = computed, with `v` naming the offending head
    and saying whether it is stuck or merely an abbreviation. -/
private partial def slimeIn (bound : Array FVarId) (e : Expr) : MetaM (Option Verdict) := do
  -- `Nat` offsets are the standard exception: `n + 1` is definitionally
  -- `Nat.succ n`, and the unifier inverts it natively, so a height-indexed
  -- family is NOT slimed. Classify the base instead.
  if let some (base, k) ← isOffset? e then
    if k > 0 then return ← slimeIn bound base
  match e with
  | .mdata _ b => slimeIn bound b
  | .fvar _ | .bvar _ | .sort _ | .lit _ | .mvar _ => return none
  | .proj s _ _ => classify e s
  | .lam .. | .forallE .. | .letE .. => return none
  | _ =>
    let f := e.getAppFn
    let args := e.getAppArgs
    match f with
    | .const c _ =>
        match ← getConstInfo c with
        | .ctorInfo _ | .inductInfo _ =>
            -- a constructor, or a type former: inert in itself, but its
            -- arguments may still compute.  An `opaque` finding anywhere
            -- outranks a `transparent` one.
            let mut soft : Option Verdict := none
            for a in args do
              -- A TYPE argument is not something the unifier solves for its
              -- own sake: it is checked once the value arguments are solved,
              -- and it carries the same head on both sides.  Only value
              -- positions can block inversion.  (`slime` skill §3.)
              if ← isTypeArg a then continue
              match ← slimeIn bound a with
              | some (.opaque h) => return some (.opaque h)
              | some (.transparent h) => soft := some (.transparent h)
              | some v => if soft.isNone then soft := some v
              | none => pure ()
            return soft
        | _ => classify e c
    | .fvar id =>
        -- a bare schematic variable is fine; applied to anything it is not
        if args.isEmpty then return none
        else classify e (← id.getUserName)
    | _ => return some (.opaque `«?»)
where
  /-- A computed head: is it stuck, or does it unfold to a constructor
      application?  If it unfolds, keep walking — an abbreviation may still
      be hiding a stuck head among its arguments. -/
  classify (e : Expr) (h : Name) : MetaM (Option Verdict) := do
    -- Closed over the family's parameters: nothing to invert.
    let mentions := bound.any (fun id => e.containsFVar id)
    unless mentions do return some (.fixed h)
    let e' ← try whnf e catch _ => pure e
    if e' == e then return some (.opaque h)
    unless ← inertHead e' do return some (.opaque h)
    match ← slimeIn bound e' with
    | some (.opaque h') => return some (.opaque h')
    | _ => return some (.transparent h)

private structure Report where
  ctor : Name
  bad  : Array (Nat × String × Name)   -- stuck: index position, form, head
  soft : Array (Nat × String × Name)   -- unfolds to a ctor app, or is fixed

/-- Examine one constructor's conclusion. -/
private def inspect (numParams : Nat) (ctor : Name) : MetaM Report := do
  let ci ← getConstInfo ctor
  forallTelescope ci.type fun xs body => do
    let bound := (xs.extract numParams xs.size).filterMap (·.fvarId?)
    let idxs := body.getAppArgs.extract numParams body.getAppArgs.size
    let mut bad : Array (Nat × String × Name) := #[]
    let mut soft : Array (Nat × String × Name) := #[]
    for i in [0 : idxs.size] do
      let e := idxs[i]!
      match ← slimeIn bound e with
      | some (.opaque head) => bad := bad.push (i + 1, (← ppExpr e).pretty, head)
      | some (.transparent head) | some (.fixed head) =>
          soft := soft.push (i + 1, (← ppExpr e).pretty, head)
      | none => pure ()
    return { ctor := ctor, bad := bad, soft := soft }

/-- `#slime J …` — report computed indices in the return types of the
constructors of each inductive family `J`. -/
syntax (name := slimeCmd) "#slime " ident+ : command

@[command_elab slimeCmd] def elabSlime : CommandElab
  | `(#slime $ids*) => do
      for id in ids do
        let cs ← liftCoreM <| realizeGlobalConstWithInfos id
        let n := cs.head!
        liftTermElabM do
          withTheReader Core.Context
              (fun ctx => { ctx with currNamespace := n.getPrefix }) do
            let iv ← getConstInfoInduct n
            let mut reports : Array Report := #[]
            for c in iv.ctors do
              reports := reports.push (← inspect iv.numParams c)
            let slimed := reports.filter (fun r => !r.bad.isEmpty)
            let softOnly := reports.filter (fun r => r.bad.isEmpty && !r.soft.isEmpty)
            let clean := reports.filter (fun r => r.bad.isEmpty && r.soft.isEmpty)
            let mut out :=
              s!"{n} — {iv.numIndices} indices, {reports.size} constructors, "
                ++ s!"{slimed.size} carrying green slime"
            for r in slimed do
              out := out ++ s!"\n\n  {r.ctor.getString!}"
              for (i, printed, head) in r.bad do
                out := out ++ s!"\n    index {i}  {printed}\n              ↳ computed by  {head}"
            unless softOnly.isEmpty do
              out := out ++ s!"\n\n  {softOnly.size} more computed but INVERTIBLE"
                ++ " (the head unfolds to a constructor application, or the"
                ++ " subterm is closed over the family's parameters, so the"
                ++ " unifier has nothing to solve — not counted): "
                ++ String.intercalate ", " (softOnly.toList.map (·.ctor.getString!))
            unless clean.isEmpty do
              out := out ++ "\n\n  clean: "
                ++ String.intercalate ", " (clean.toList.map (·.ctor.getString!))
            if slimed.isEmpty then logInfo out else logWarning out
  | _ => throwUnsupportedSyntax

end Audit
