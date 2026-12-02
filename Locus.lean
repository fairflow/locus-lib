/-
  locus — library root.

  Importing `Locus` gets the whole development.  Two modules so far:

  * `Locus.Core`  — the syntax: types, a signature, morphisms, and `MEq`,
                    the equational presentation.  Imports nothing.
  * `Locus.Model` — a writer-monad model, an interpretation of the syntax
                    into it, and soundness of every `MEq` constructor.

  * `Locus.RelModel` — a second model, morphisms as relations.  Exists to
                    refute what a model of functions cannot.
  * `Locus.Hyper` — the hypergraph layer: `merge` and `create` adjoined to
                    the signature, and why they cannot go in `Mor`.
  * `Locus.Bigraph` — the three-layer calculus: controls as nesting
                    formers, and why `◯` cannot be one of them.
  * `Locus.BigraphModel` — a model for it; all 46 equations sound.
  * `Locus.Conservativity` — the place layer proves nothing new, by erasure.
  * `Locus.Reaction` — a dynamics: reaction rules, activity, and what a
                    passive control blocks.
  * `Locus.LTS` — labelled transitions with contexts as labels, and
                    bisimilarity as a congruence.
  * `Locus.Coreader` — option (ii): the coreader comonad carries the
                    context, the monad carries the constraint, and a
                    chosen interaction discharges one against the other.
  * `Locus.Render` — diagrams generated from the terms, exhaustively.
  * `Locus.Independence` — what the presentation does NOT decide, shown by
                    countermodel.  Kock commutativity is the first entry.

  The dependency runs one way only, and should stay that way: `Core` states
  the presentation, `Model` is one thing that satisfies it.  A second model
  belongs beside `Model`, not inside it.

  BUILD:  `lake build`  from the repo root.  No dependencies; the toolchain
  is pinned in `lean-toolchain`.
-/
import Locus.Core
import Locus.ModalConservativity
import Locus.Monad
import Locus.Model
import Locus.RelModel
import Locus.Hyper
import Locus.Bigraph
import Locus.BigraphModel
import Locus.Conservativity
import Locus.Reaction
import Locus.LTS
import Locus.Coreader
import Locus.Render
import Locus.Steps
import Locus.Match
import Locus.Modal
import Locus.Data
import Locus.Term
import Locus.Sum
import Locus.Lang
import Locus.Theory
import Locus.Terminate
import Locus.Confluence
import Locus.LocalConfluence
import Locus.RPO
import Locus.Fragment
import Locus.Pushout
import Locus.L2
import Locus.Normalise
import Locus.CCSRef
import Locus.CCSFull
import Locus.CCS
import Locus.L3
import Locus.CCSCanon
import Locus.Register
import Locus.Independence
