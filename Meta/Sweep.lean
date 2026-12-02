/-
  The axiom sweep: every declaration of a library, not only the bounded ones.

  `#axioms_within` (`Meta/Audit.lean`) checks a declaration that carries a
  bound.  Bounds are opt-in, so a declaration without one is not checked,
  and Audit's own notes record the gap: *"Enforcing 'no `sorryAx` anywhere
  in this estate' therefore needs a sweep over every declaration in a named
  library, independent of whether anyone wrote a pin."*  This is that
  sweep.

      #axiom_sweep [Classical.choice, sorryAx] in [Locus, Bigraph]
        except [Locus.draw]

  visits every constant declared in a module whose name starts with one of
  the roots (`Locus`, `Locus.Core`, … but not `LocusGate`), asks
  `collectAxioms` for its axioms, and fails if any of them is forbidden.
  Compiler auxiliaries (`f._unsafe_rec`, `f.match_1`, private names) are
  swept too: an axiom can enter through them.

  An exception `e` exempts `e` and every declaration named under it (its
  auxiliaries), compared on the user-facing name, so a private declaration
  is written as it is in its source.  An exception that names nothing under
  the roots is an error (a typo would otherwise exempt nothing silently).
  An exception that no longer needs exempting is not an error: needing
  fewer axioms never fails a check.

  Imports only `Lean`.
-/
import Lean

open Lean Elab Command

namespace Sweep

syntax (name := axiomSweepCmd)
  "#axiom_sweep " "[" ident,* "]" " in " "[" ident,* "]"
    (" except " "[" ident,* "]")? : command

/-- The name a declaration is written with in its source. -/
private def userName (c : Name) : Name := (privateToUserName? c).getD c

@[command_elab axiomSweepCmd] def elabAxiomSweep : CommandElab
  | `(#axiom_sweep [$axs,*] in [$roots,*] $[except [$exc,*]]?) => do
      let env ← getEnv
      let forbidden ← axs.getElems.mapM fun a => liftCoreM (realizeGlobalConstNoOverload a)
      for a in forbidden do
        unless (env.find? a).any (·.isAxiom) do throwError m!"{a} is not an axiom"
      let roots := roots.getElems.map (·.getId)
      let exceptions := (exc.map (·.getElems.map (·.getId))).getD #[]
      let under (m : Name) : Bool := roots.any (·.isPrefixOf m)
      for r in roots do
        unless env.header.moduleNames.any (r.isPrefixOf ·) do
          throwError m!"no imported module lies under the root {r}"
      let mut swept : Nat := 0
      let mut exempt : Nat := 0
      let mut matched : Array Name := #[]
      let mut bad : Array (Name × Array Name) := #[]
      for (c, _) in env.constants.toList do
        let some idx := env.getModuleIdxFor? c | continue
        unless under env.header.moduleNames[idx.toNat]! do continue
        swept := swept + 1
        match exceptions.find? (·.isPrefixOf (userName c)) with
        | some e =>
            exempt := exempt + 1
            unless matched.contains e do matched := matched.push e
        | none =>
            let used ← liftCoreM (collectAxioms c)
            let hit := used.filter forbidden.contains
            unless hit.isEmpty do bad := bad.push (c, hit)
      for e in exceptions do
        unless matched.contains e do
          throwError m!"the exception {e} names no declaration under {roots.toList}"
      unless bad.isEmpty do
        let sorted := bad.qsort (fun x y => x.1.lt y.1)
        let lines := sorted.toList.map fun (c, hit) =>
          m!"\n  {userName c} uses {(hit.qsort Name.lt).toList}"
        throwError m!"{bad.size} declaration(s) under {roots.toList} use a forbidden axiom:\
          {MessageData.joinSep lines ""}\nLocate the entry with:  #axiom_path <axiom> <name>"
      logInfo m!"swept {swept} declarations under {roots.toList}; none uses \
        {forbidden.toList} ({exempt} exempt under {exceptions.toList})"
  | _ => throwUnsupportedSyntax


/-! ## The allow-list form

    #axiom_sweep_within [propext, Quot.sound] in [Locus, Bigraph]
      except [Locus.draw] within [propext, Quot.sound, Classical.choice]

visits the same declarations as `#axiom_sweep` and fails unless every
axiom a declaration uses is in the first list.  A declaration under an
exception is checked against the second list instead: an exception widens
the bound, it does not lift it, so an exempted declaration that came to use
`Lean.ofReduceBool` (from `native_decide`) or `sorryAx` would still be
named.  An exception that names nothing under the roots is an error, as
for `#axiom_sweep`.  Every name in either list must be an axiom. -/

syntax (name := axiomSweepWithinCmd)
  "#axiom_sweep_within " "[" ident,* "]" " in " "[" ident,* "]"
    (" except " "[" ident,* "]" " within " "[" ident,* "]")? : command

@[command_elab axiomSweepWithinCmd] def elabAxiomSweepWithin : CommandElab
  | `(#axiom_sweep_within [$axs,*] in [$roots,*] $[except [$exc,*] within [$wide,*]]?) => do
      let env ← getEnv
      let resolve (xs : Array Ident) : CommandElabM (Array Name) := xs.mapM fun a => do
        let n ← liftCoreM (realizeGlobalConstNoOverload a)
        unless (env.find? n).any (·.isAxiom) do throwError m!"{n} is not an axiom"
        pure n
      let allowed ← resolve axs.getElems
      let allowedExc ← resolve ((wide.map (·.getElems)).getD #[])
      let roots := roots.getElems.map (·.getId)
      let exceptions := (exc.map (·.getElems.map (·.getId))).getD #[]
      let under (m : Name) : Bool := roots.any (·.isPrefixOf m)
      for r in roots do
        unless env.header.moduleNames.any (r.isPrefixOf ·) do
          throwError m!"no imported module lies under the root {r}"
      let mut swept : Nat := 0
      let mut exempt : Nat := 0
      let mut matched : Array Name := #[]
      let mut bad : Array (Name × Array Name) := #[]
      for (c, _) in env.constants.toList do
        let some idx := env.getModuleIdxFor? c | continue
        unless under env.header.moduleNames[idx.toNat]! do continue
        swept := swept + 1
        let bound ← match exceptions.find? (·.isPrefixOf (userName c)) with
          | some e =>
              exempt := exempt + 1
              unless matched.contains e do matched := matched.push e
              pure allowedExc
          | none => pure allowed
        let used ← liftCoreM (collectAxioms c)
        let outside := used.filter (fun a => !bound.contains a)
        unless outside.isEmpty do bad := bad.push (c, outside)
      for e in exceptions do
        unless matched.contains e do
          throwError m!"the exception {e} names no declaration under {roots.toList}"
      unless bad.isEmpty do
        let sorted := bad.qsort (fun x y => x.1.lt y.1)
        let lines := sorted.toList.map fun (c, hit) =>
          m!"\n  {userName c} uses {(hit.qsort Name.lt).toList}"
        throwError m!"{bad.size} declaration(s) under {roots.toList} use an axiom outside \
          their bound:{MessageData.joinSep lines ""}\nLocate the entry with:  #axiom_path <axiom> <name>"
      logInfo m!"swept {swept} declarations under {roots.toList}; all within {allowed.toList} \
        ({exempt} under {exceptions.toList} within {allowedExc.toList})"
  | _ => throwUnsupportedSyntax

end Sweep
