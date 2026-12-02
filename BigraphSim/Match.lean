/-
  **The matcher**.

  UNTRUSTED: the matcher searches for occurrences of a
  rule's redex in an agent and PROPOSES certificates (`Occ`); the proved
  checker `Occ.check` adjudicates every one (`Occ.sound`), and only checked
  certificates leave `occurrences`.  The rule: build unsafely, verify
  surely.

  The search: control-preserving injective maps `φ` from the redex's nodes
  to the agent's, then, for each, the parts of the decomposition
  `a ≅ D ∘ ((R ⊗ id_X) ∘ d)` read off the agent:
  * the PLACE of each redex root (where its contents sit in the agent);
  * the PARAMETER: under each site, the agent's extra children and all
    their descendants, each port on a fresh name (so the parameter is
    discrete), the fresh names forming `X`;
  * the redex's edges (an agent edge with exactly the images of their
    points) and outer names (one agent link each);
  * the CONTEXT: every other node and edge, its sites at the root places;
  * the RENUMBERING of `D ∘ ((R ⊗ id_X) ∘ d)` onto the agent.

  A candidate that fails says WHY (`whyNot`): the diagnostic is read from
  the term.

  Completeness (corrected 2026-10-10; this header used to say OPEN).
  PROVED in the project's logic library for `Match.step` on a finite rule LIST whose
  rules all satisfy guard G1 (`RuleG.g1`: every redex root has a node
  child), from a checked ground agent: every reaction of the library is
  found up to support equivalence (`Bigraph.Logic.cocc_G1`,
  `Logic/COccG1.lean`).  Not proved: without G1 (OPEN), and for a rule
  FAMILY with a generator (`stepD`, `stepM`, `stepA`).  The first matcher,
  kept below as V1, is REFUTED complete (`COccCounter.cocc_refuted`); the
  two simplifications this header used to list were its, and the redesign
  removed them.  The stage named `guard` below is the parent test of the
  search, not guard G1.
-/
import BigraphSim.Occ

set_option autoImplicit false

namespace BigraphSim

open Bigraph Bigraph.Concrete

namespace Match

variable {Ctrl : Type} [DecidableEq Ctrl]

/-- Look a key up in an association list. -/
def look (l : List (Nat × Nat)) (k : Nat) : Option Nat := (l.find? (·.1 == k)).map (·.2)

/-- All equal to the first, if any. -/
def allSame {α : Type} [DecidableEq α] : List α → Option α
  | [] => none
  | x :: xs => if xs.all (· == x) then some x else none

/-- The nodes of a description. -/
def nodes (d : BD Ctrl) : List Nat := (List.range d.n).filter fun v => (d.ctrl v).isSome

/-- The edges of a description. -/
def edges (d : BD Ctrl) : List Nat := (List.range d.n).filter d.isEdge

/-- The node children of a place. -/
def children (d : BD Ctrl) (p : Par) : List Nat := (nodes d).filter fun v => d.parOf v == some p

/-- The points (ports) linked to a link. -/
def portsOn (d : BD Ctrl) (l : Lk) : List (Nat × Nat) :=
  (nodes d).flatMap fun v => match d.ports v with
    | some ls => ((List.range ls.length).filter fun i => ls[i]? == some l).map fun i => (v, i)
    | none => []

/-- Descendants (the nodes themselves included), within `f` generations. -/
def descend (d : BD Ctrl) : Nat → List Nat → List Nat
  | 0, vs => vs
  | f + 1, vs => vs ++ descend d f (vs.flatMap fun v => children d (.node v))

/-- **Control-preserving injective maps** from the redex's nodes to the agent's. -/
def embeds (R a : BD Ctrl) : List (List (Nat × Nat)) :=
  (nodes R).foldl (fun acc v => acc.flatMap fun φ =>
    ((nodes a).filter fun u => a.ctrl u == R.ctrl v && !(φ.any (·.2 == u))).map
      fun u => φ ++ [(v, u)]) [[]]

/-- A link of the agent, read in the context: an edge by its context number. -/
def trLk (Didx : Nat → Nat) : Lk → Lk
  | .edge e => .edge (Didx e)
  | .name y => .name y

/-- A parent of the agent, read in the context. -/
def trPar (Didx : Nat → Nat) : Par → Par
  | .node u => .node (Didx u)
  | .root r => .root r

/-- **One candidate**: the certificate read off the agent for the map `φ`, or
    the reason it is not an occurrence. -/
def build (rule : RuleD Ctrl) (a : BD Ctrl) (φ : List (Nat × Nat)) : Except String (Occ Ctrl) := do
  let R := rule.redex
  let img := φ.map (·.2)
  let φf : Nat → Nat := fun v => (look φ v).getD 0
  -- 1. parents inside the redex are kept
  for (v, u) in φ do
    match R.parOf v with
    | some (.node v') =>
        if a.parOf u != some (.node (φf v')) then
          throw s!"redex node {v}: its image {u} is not inside the image of its parent {v'}"
    | _ => pure ()
  -- 2. the place of each redex root
  let mut places : List Par := []
  for r in List.range R.width do
    let ps := (children R (.root r)).map fun v => a.parOf (φf v)
    match allSame ps with
    | some (some p) =>
        match p with
        | .node u => if img.contains u then
            throw s!"redex root {r}: its contents sit inside another image node {u}"
        | .root _ => pure ()
        places := places ++ [p]
    | _ => throw s!"redex root {r}: no single place for its contents (or it has none)"
  let placeOf : Par → Par := fun p => match p with
    | .node v => .node (φf v)
    | .root r => places.getD r (.root 0)
  -- 3. the parameter: under each site, the extra children of its place
  let siteParents := R.sites.map placeOf
  let mut regions : List (List Nat) := []
  for s in List.range R.sites.length do
    let P := siteParents.getD s (.root 0)
    let extra := (children a P).filter fun w => !img.contains w
    if extra.isEmpty then
      throw s!"site {s}: nothing to put in it (a hard parameter is never empty)"
    regions := regions ++ [extra]
  -- redex nodes without a site child have no extra children
  for (v, u) in φ do
    if !R.sites.contains (.node v) then
      let extra := (children a (.node u)).filter fun w => !img.contains w
      if !extra.isEmpty then
        throw s!"redex node {v}: its image {u} holds {extra}, but the redex has no site there"
  let tops := regions.flatten
  let param := descend a a.n tops
  if param.any img.contains then throw "the parameter would contain part of the redex"
  -- 4. the redex's edges
  let mut eMap : List (Nat × Nat) := []
  for e in edges R do
    let pts := portsOn R (.edge e)
    let tgts := pts.map fun (v, i) => (a.ports (φf v)).bind (·[i]?)
    match allSame (α := Option Lk) tgts with
    | some (some (Lk.edge E)) =>
        if (portsOn a (.edge E)).length != pts.length ||
            a.inner.any (fun x => x.2 == .edge E) then
          throw s!"redex edge {e}: agent edge {E} has points outside the redex"
        eMap := eMap ++ [(e, E)]
    | _ => throw s!"redex edge {e}: its ports are not on one agent edge"
  let imgE := eMap.map (·.2)
  -- 5. the redex's outer names
  let mut yMap : List (Nat × Lk) := []
  for y in R.outer do
    let pts := portsOn R (.name y)
    let tgts := pts.map fun (v, i) => (a.ports (φf v)).bind (·[i]?)
    match allSame (α := Option Lk) tgts with
    | some (some l) =>
        match l with
        | .edge E => if imgE.contains E then throw s!"outer name {y}: linked to a redex edge"
        | .name _ => pure ()
        yMap := yMap ++ [(y, l)]
    | _ => throw s!"outer name {y}: no points, or points on different links"
  -- 6. the context: everything else
  let Dlist := (List.range a.n).filter fun w =>
    !img.contains w && !param.contains w && !imgE.contains w
  let Didx : Nat → Nat := fun w => Dlist.idxOf w
  -- 7. the parameter as data, each port on a fresh name
  let base := supL R.outer
  let mut pItems : List (Item Ctrl) := []
  let mut xs : List Nat := []
  let mut xLinks : List (Nat × Lk) := []
  for w in param do
    match a.items[w]? with
    | some (.node c p ls) =>
        let par : Par := match regions.findIdx? (·.contains w) with
          | some s => .root s
          | none => match p with
            | .node u => .node (param.idxOf u)
            | .root r => .root r
        let names := (List.range ls.length).map fun i => base + xs.length + i
        xLinks := xLinks ++ (names.zip ls).map fun (x, l) => (x, trLk Didx l)
        xs := xs ++ names
        pItems := pItems ++ [.node c par (names.map Lk.name)]
    | _ => throw "internal: a parameter item is not a node"
  let paramD : BD Ctrl := ⟨R.sites.length, [], pItems, [], xs⟩
  -- 8. the context as data
  let mut dItems : List (Item Ctrl) := []
  for w in Dlist do
    match a.items[w]? with
    | some (.node c p ls) => dItems := dItems ++ [.node c (trPar Didx p) (ls.map (trLk Didx))]
    | _ => dItems := dItems ++ [.edge]
  let ctx : BD Ctrl := ⟨a.width, places.map (trPar Didx), dItems,
    yMap.map (fun (y, l) => (y, trLk Didx l)) ++ xLinks, a.outer⟩
  -- 9. the renumbering of `D ∘ ((R ⊗ id_X) ∘ d)` onto the agent
  let redexImg := (List.range R.n).map fun v =>
    if (R.ctrl v).isSome then φf v else (look eMap v).getD 0
  -- `fwd[i]`: the agent's number of the composite's item `i`; `bwd` its inverse
  let fwd := Dlist ++ redexImg ++ param
  let bwd := (List.range a.n).map fun x => fwd.idxOf x
  return ⟨rule, xs, ctx, paramD, ⟨fwd, bwd⟩⟩

/-! ## The complete builder (C-occ″)

`build` above makes ONE certificate per node map, and so misses
occurrences (the regression rows 1–6 at the end of this file).  The
builder below separates three stages:

* `guard`: the checks that fix the node map's reading (parents kept, the
  place of each redex root), or the reason it fails;
* `choices`: every way to fill the sites, match idle redex edges and link
  unlinked outer names, as a plain list;
* `assemble`: one certificate per choice, the parameter defined by
  membership (a node is in it iff it or an ancestor is a chosen top).

Every certificate is still filtered by `Occ.check` in `occurrences`, so
soundness is untouched.  `build` is kept, unused, for the logic library's
statements that mention it (L3, until restated). -/

/-- All functions from `xs` to `[0, k)`, as lists of pairs. -/
def assigns : List Nat → Nat → List (List (Nat × Nat))
  | [], _ => [[]]
  | x :: xs, k => (assigns xs k).flatMap fun f => (List.range k).map fun j => (x, j) :: f

/-- The elements assigned `j`. -/
def part (f : List (Nat × Nat)) (j : Nat) : List Nat := (f.filter (·.2 == j)).map (·.1)

/-- `v` and its ancestors in `a` (within `f` steps). -/
def anc (a : BD Ctrl) : Nat → Nat → List Nat
  | 0, v => [v]
  | f + 1, v => v :: match a.parOf v with
    | some (.node u) => anc a f u
    | _ => []

/-- A choice: the tops of each site's region (by site index), the redex
    edge map, the outer-name map. -/
structure Choice where
  regions : List (List Nat)
  eMap : List (Nat × Nat)
  yMap : List (Nat × Lk)

/-- The node map as a function. -/
def phiF (φ : List (Nat × Nat)) : Nat → Nat := fun v => (look φ v).getD 0

/-- **Stage 1, the guard**: the parent check and the place of each redex
    root (steps 1–2 of `build`), or the reason. -/
def guard (rule : RuleD Ctrl) (a : BD Ctrl) (φ : List (Nat × Nat)) : Except String (List Par) := do
  let R := rule.redex
  let img := φ.map (·.2)
  let φf := phiF φ
  for (v, u) in φ do
    match R.parOf v with
    | some (.node v') =>
        if a.parOf u != some (.node (φf v')) then
          throw s!"redex node {v}: its image {u} is not inside the image of its parent {v'}"
    | _ => pure ()
  let mut places : List Par := []
  for r in List.range R.width do
    let ps := (children R (.root r)).map fun v => a.parOf (φf v)
    match allSame ps with
    | some (some p) =>
        match p with
        | .node u => if img.contains u then
            throw s!"redex root {r}: its contents sit inside another image node {u}"
        | .root _ => pure ()
        places := places ++ [p]
    | _ => throw s!"redex root {r}: no single place for its contents (or it has none)"
  return places

/-- A root site `s` is **kept** (spec (B)): exactly one reactum site `j`
    has `η j = s`, and its parent is the same root. -/
def kept (rule : RuleD Ctrl) (s : Nat) : Bool :=
  match ((List.range rule.eta.length).filter fun j => rule.eta[j]? == some s), rule.redex.sites[s]? with
  | [j], some (.root k) => rule.reactum.sites[j]? == some (.root k)
  | _, _ => false

/-- The ways to fill one group of sites (all under one place) from the
    children `cs`: each child to a site (`< n`) or, if `ctxOk`, to the
    context (`= n`); every site non-empty.  Each way is a list of
    (site, tops). -/
def fills (sites : List Nat) (cs : List Nat) (ctxOk : Bool) : List (List (Nat × List Nat)) :=
  let n := sites.length
  ((assigns cs (if ctxOk then n + 1 else n)).filter fun f =>
      (List.range n).all fun j => !(part f j).isEmpty).map fun f =>
    (List.range n).filterMap fun j => (sites[j]?).map fun s => (s, part f j)

/-- Combine independent choices (a product of lists). -/
def prod {α : Type} : List (List (List α)) → List (List α)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (prod rest).map fun y => x ++ y

/-- **Stage 2, the choices**: every way to fill the sites (spec (A), (B)),
    match idle redex edges (C) and link unlinked outer names (D), or the
    reason there is none. -/
def choices (rule : RuleD Ctrl) (a : BD Ctrl) (φ : List (Nat × Nat)) (places : List Par) :
    Except String (List Choice) := do
  let R := rule.redex
  let img := φ.map (·.2)
  let φf := phiF φ
  let placeOf : Par → Par := fun p => match p with
    | .node v => .node (φf v)
    | .root r => places.getD r (.root 0)
  let nsites := R.sites.length
  -- (A) sites under a redex node: partition the image's non-image children
  let mut groups : List (List (List (Nat × List Nat))) := []
  for (v, u) in φ do
    let ss := (List.range nsites).filter fun s => R.sites[s]? == some (.node v)
    let cs := (children a (.node u)).filter fun w => !img.contains w
    if ss.isEmpty then
      if !cs.isEmpty then
        throw s!"redex node {v}: its image {u} holds {cs}, but the redex has no site there"
    else
      let opts := fills ss cs false
      if opts.isEmpty then
        throw s!"site {ss.headD 0}: nothing to put in it (a hard parameter is never empty)"
      groups := groups ++ [opts]
  -- (B) sites under redex roots, grouped by place: distribute the free children
  let rootSites := (List.range nsites).filter fun s => match R.sites[s]? with
    | some (.root _) => true
    | _ => false
  let sitePlace : Nat → Par := fun s => placeOf ((R.sites[s]?).getD (.root 0))
  let mut seen : List Par := []
  for s in rootSites do
    let p := sitePlace s
    if !seen.contains p then
      seen := seen ++ [p]
      let ss := rootSites.filter fun t => sitePlace t == p
      let free := (children a p).filter fun w =>
        !img.contains w && !((descend a a.n [w]).any img.contains)
      let opts := fills ss free !(ss.any (kept rule))
      if opts.isEmpty then
        throw s!"site {ss.headD 0}: nothing to put in it (a hard parameter is never empty)"
      groups := groups ++ [opts]
  -- (C) the redex's edges: linked ones by their points, idle ones to idle agent edges
  let mut eMap : List (Nat × Nat) := []
  for e in edges R do
    let pts := portsOn R (.edge e)
    if !pts.isEmpty then
      let tgts := pts.map fun (v, i) => (a.ports (φf v)).bind (·[i]?)
      match allSame (α := Option Lk) tgts with
      | some (some (Lk.edge E)) =>
          if (portsOn a (.edge E)).length != pts.length ||
              a.inner.any (fun x => x.2 == .edge E) then
            throw s!"redex edge {e}: agent edge {E} has points outside the redex"
          eMap := eMap ++ [(e, E)]
      | _ => throw s!"redex edge {e}: its ports are not on one agent edge"
  for e in edges R do
    if (portsOn R (.edge e)).isEmpty then
      let free := (edges a).filter fun E =>
        (portsOn a (.edge E)).isEmpty && !a.inner.any (fun x => x.2 == .edge E) &&
          !(eMap.map (·.2)).contains E
      match free with
      | E :: _ => eMap := eMap ++ [(e, E)]
      | [] => throw s!"redex edge {e}: no idle agent edge left for it"
  let imgE := eMap.map (·.2)
  -- (D) the redex's outer names: linked ones by their points, unlinked ones to every candidate
  let mut yGroups : List (List (List (Nat × Lk))) := []
  for y in R.outer do
    let pts := portsOn R (.name y)
    if pts.isEmpty then
      let cands := a.outer.map Lk.name ++ ((edges a).filter fun E => !imgE.contains E).map Lk.edge
      yGroups := yGroups ++ [cands.map fun l => [(y, l)]]
    else
      let tgts := pts.map fun (v, i) => (a.ports (φf v)).bind (·[i]?)
      match allSame (α := Option Lk) tgts with
      | some (some l) =>
          match l with
          | .edge E => if imgE.contains E then throw s!"outer name {y}: linked to a redex edge"
          | .name _ => pure ()
          yGroups := yGroups ++ [[[(y, l)]]]
      | _ => throw s!"outer name {y}: no points, or points on different links"
  return (prod groups).flatMap fun sel =>
    (prod yGroups).map fun ys =>
      { regions := (List.range nsites).map fun s => ((sel.find? (·.1 == s)).map (·.2)).getD [],
        eMap, yMap := ys }

/-- **Stage 3, assemble** the certificate for one choice. -/
def assemble (rule : RuleD Ctrl) (a : BD Ctrl) (φ : List (Nat × Nat)) (places : List Par)
    (ch : Choice) : Except String (Occ Ctrl) := do
  let R := rule.redex
  let img := φ.map (·.2)
  let φf := phiF φ
  let tops := ch.regions.flatten
  -- the parameter, by membership: a node with itself or an ancestor among the tops
  let inParam : Nat → Bool := fun w => (a.ctrl w).isSome && (anc a a.n w).any tops.contains
  let param := (List.range a.n).filter inParam
  if param.any img.contains then throw "the parameter would contain part of the redex"
  let imgE := ch.eMap.map (·.2)
  let Dlist := (List.range a.n).filter fun w =>
    !img.contains w && !param.contains w && !imgE.contains w
  let Didx : Nat → Nat := fun w => Dlist.idxOf w
  let base := supL R.outer
  -- the parameter as data, each port on a fresh name
  let mut pItems : List (Item Ctrl) := []
  let mut xs : List Nat := []
  let mut xLinks : List (Nat × Lk) := []
  for w in param do
    match a.items[w]? with
    | some (.node c p ls) =>
        let par : Par := match ch.regions.findIdx? (·.contains w) with
          | some s => .root s
          | none => match p with
            | .node u => .node (param.idxOf u)
            | .root r => .root r
        let names := (List.range ls.length).map fun i => base + xs.length + i
        xLinks := xLinks ++ (names.zip ls).map fun (x, l) => (x, trLk Didx l)
        xs := xs ++ names
        pItems := pItems ++ [.node c par (names.map Lk.name)]
    | _ => throw "internal: a parameter item is not a node"
  let paramD : BD Ctrl := ⟨R.sites.length, [], pItems, [], xs⟩
  -- the context as data
  let dItems : List (Item Ctrl) := Dlist.map fun w => match a.items[w]? with
    | some (Item.node c p ls) => Item.node c (trPar Didx p) (ls.map (trLk Didx))
    | _ => .edge
  let ctx : BD Ctrl := ⟨a.width, places.map (trPar Didx), dItems,
    ch.yMap.map (fun (y, l) => (y, trLk Didx l)) ++ xLinks, a.outer⟩
  -- the renumbering of `D ∘ ((R ⊗ id_X) ∘ d)` onto the agent
  let redexImg := (List.range R.n).map fun v =>
    if (R.ctrl v).isSome then φf v else (look ch.eMap v).getD 0
  let fwd := Dlist ++ redexImg ++ param
  let bwd := (List.range a.n).map fun x => fwd.idxOf x
  return ⟨rule, xs, ctx, paramD, ⟨fwd, bwd⟩⟩

/-- **Every certificate for one node map**, or the reason there is none. -/
def certs (rule : RuleD Ctrl) (a : BD Ctrl) (φ : List (Nat × Nat)) : List (Except String (Occ Ctrl)) :=
  match guard rule a φ with
  | .error e => [.error e]
  | .ok places => match choices rule a φ places with
    | .error e => [.error e]
    | .ok chs => chs.map (assemble rule a φ places)

/-- **Every candidate**, built or refused with its reason. -/
def candidates (rule : RuleD Ctrl) (a : BD Ctrl) : List (Except String (Occ Ctrl)) :=
  (embeds rule.redex a).flatMap (certs rule a)

/-- **The checked occurrences** of a rule in an agent: only certificates that
    pass the proved checker. -/
def occurrences (S : Sig Ctrl) (fam : RuleD Ctrl → Bool) (rule : RuleD Ctrl) (a : BD Ctrl) :
    List (Occ Ctrl) :=
  (candidates rule a).filterMap fun
    | .ok o => if o.check S fam a then some o else none
    | .error _ => none

/-! ### The first matcher, frozen (V1)

Copies of `candidates`, `occurrences` and `step` as they were before the
redesign for completeness, built from the
single-choice `build`.  Kept as the archived old matcher: the logic library's
kernel-checked refutations (`cocc_refuted`, `cocc_refuted_twoSites`,
`cocc_refuted_idleEdge`, `coccG_refuted`) are statements about it.  Do not
delete. -/

/-- V1: every candidate, one per node map. -/
def candidatesV1 (rule : RuleD Ctrl) (a : BD Ctrl) : List (Except String (Occ Ctrl)) :=
  (embeds rule.redex a).map (build rule a)

/-- V1: the checked occurrences. -/
def occurrencesV1 (S : Sig Ctrl) (fam : RuleD Ctrl → Bool) (rule : RuleD Ctrl) (a : BD Ctrl) :
    List (Occ Ctrl) :=
  (candidatesV1 rule a).filterMap fun
    | .ok o => if o.check S fam a then some o else none
    | .error _ => none

/-- V1: the one-step successors. -/
def stepV1 (S : Sig Ctrl) (rules : List (RuleD Ctrl)) (a : BD Ctrl) :
    List (Nat × Occ Ctrl × BD Ctrl) :=
  (List.range rules.length).flatMap fun k => match rules[k]? with
    | some rule => (occurrencesV1 S (fun r => rules.contains r) rule a).map fun o => (k, o, o.result)
    | none => []

/-- Why the checker refused a built certificate, read from the failing condition. -/
def refusal (S : Sig Ctrl) (fam : RuleD Ctrl → Bool) (a : BD Ctrl) (o : Occ Ctrl) : String :=
  if !fam o.rule then "the rule is not in the family"
  else if !o.rule.check S then "the rule fails its own check"
  else if !o.ctx.active S then
    "a passive control above the match blocks it (the context is not active)"
  else if !(o.param.check S && o.param.discrete) then "the parameter is not a good discrete bigraph"
  else if !(o.whole.perm o.ren == a) then "internal: the certificate does not reproduce the agent"
  else "a hardness or face condition of the result failed"

/-- **Why a rule does not fire**: the distinct reasons its candidates were
    refused (the checker's refusal included), or that there were none. -/
def whyNot (S : Sig Ctrl) (fam : RuleD Ctrl → Bool) (rule : RuleD Ctrl) (a : BD Ctrl) :
    List String :=
  let rs := (candidates rule a).map fun
    | .ok o => if o.check S fam a then "fires" else refusal S fam a o
    | .error e => e
  if rs.isEmpty then ["no node of the agent has the redex's controls"] else rs.eraseDups

/-- **The one-step successors** of an agent: for each rule (by index), each
    checked occurrence and its result. -/
def step (S : Sig Ctrl) (rules : List (RuleD Ctrl)) (a : BD Ctrl) :
    List (Nat × Occ Ctrl × BD Ctrl) :=
  (List.range rules.length).flatMap fun k => match rules[k]? with
    | some rule => (occurrences S (fun r => rules.contains r) rule a).map fun o => (k, o, o.result)
    | none => []

/-- **What the matcher returns passes the proved checker.** -/
theorem occurrences_check {S : Sig Ctrl} {fam : RuleD Ctrl → Bool} {rule : RuleD Ctrl}
    {a : BD Ctrl} {o : Occ Ctrl} (h : o ∈ occurrences S fam rule a) : o.check S fam a = true := by
  unfold occurrences at h
  rw [List.mem_filterMap] at h
  obtain ⟨c, -, hc⟩ := h
  cases c with
  | error _ => cases hc
  | ok o' =>
      simp only at hc
      cases hk : o'.check S fam a with
      | false => rw [hk] at hc; cases hc
      | true => rw [hk] at hc; cases hc; exact hk

/-- **Every successor the simulator offers is a reaction** of the library's
    bigraphical reactive system of the rule list, by `Occ.sound`. -/
theorem step_sound {S : Sig Ctrl} {rules : List (RuleD Ctrl)} {a : BD Ctrl}
    (ha : a.check S = true) (has : a.sites = []) (hai : a.inner = [])
    {k : Nat} {o : Occ Ctrl} {r : BD Ctrl} (h : (k, o, r) ∈ step S rules a) :
    ∃ (hc : o.check S (fun r => rules.contains r) a = true),
      r = o.result ∧
      (BRS (rulesOf (S := S) (fun r' => (fun r => rules.contains r) r' = true))).React
        (BD.toBigAt Face.origin a.outFace a ha (Occ.agent_fits has hai))
        (BD.toBigAt Face.origin a.outFace o.result (Occ.ok_of_check hc).result
          (Occ.fits_result (Occ.ok_of_check hc))) := by
  unfold step at h
  rw [List.mem_flatMap] at h
  obtain ⟨k', -, hk'⟩ := h
  cases hr : rules[k']? with
  | none => rw [hr] at hk'; cases hk'
  | some rule =>
      rw [hr, List.mem_map] at hk'
      obtain ⟨o', ho', he⟩ := hk'
      cases he
      have hc := occurrences_check ho'
      exact ⟨hc, rfl, Occ.sound ha has hai hc⟩

end Match

end BigraphSim


/-! ## Tests -/

namespace BigraphSim.Test

open BigraphSim BigraphSim.Match

/-- A room inside a room, holding two `k`s on one edge. -/
def nest : BD T := wrap.comp good

/-- A rule deleting a `k` from a room: `room.(k[y] ∣ □₀) → room.□₀`, the
    name `y` left idle in the reactum. -/
def delK : RuleD T where
  redex := ⟨1, [.node 0], [.node .room (.root 0) [], .node .k (.node 0) [.name 7]], [], [7]⟩
  reactum := ⟨1, [.node 0], [.node .room (.root 0) []], [], [7]⟩
  eta := [0]

example : delK.check sig = true := by decide
/-- The matcher finds the occurrence written by hand in `Occ.lean`, and its
    certificate passes the proved checker. -/
example : (occurrences sig (fun _ => true) addK good).length = 1 := by decide
/-- Two rooms, two occurrences. -/
example : (occurrences sig (fun _ => true) addK nest).length = 2 := by decide
/-- With every room passive, only the outer occurrence fires; the inner one
    is refused, and says why. -/
example : whyNot sigPassive (fun _ => true) addK nest =
    ["fires", "a passive control above the match blocks it (the context is not active)"] := by
  decide
/-- A redex with an outer name: either `k` of `good` can be deleted. -/
example : (occurrences sig (fun _ => true) delK good).length = 2 := by decide
/-- One step from `good`: one `addK`, two `delK`; every result a good bigraph. -/
example : ((step sig [addK, delK] good).map fun x => (x.1, x.2.2.check sig)) =
    [(0, true), (1, true), (1, true)] := by decide
/-- Why `outRule` cannot fire on `good`: its `k` needs an edge of its own. -/
example : whyNot sig (fun _ => true) outRule good =
    ["redex edge 2: agent edge 3 has points outside the redex"] := by decide
/-- Why `addK` cannot fire on `wrap`: the room is empty, and a hard
    parameter never is. -/
example : whyNot sig (fun _ => true) addK wrap =
    ["site 0: nothing to put in it (a hard parameter is never empty)"] := by decide

/-! ### Regression: the occurrences the single-choice builder missed
(rows 1–6; rows 1, 2, 3, 5 are the logic library's kernel-checked
countermodels, copied as data). -/

/-- Row 1: `k ∣ □₀ → k` in `k ∣ room.k ∣ room.k`: the parameter is ONE
    room (a non-kept root site, so the context may keep the other). -/
def dropR : RuleD T where
  redex := ⟨1, [.root 0], [.node .k (.root 0) [.edge 1], .edge], [], []⟩
  reactum := ⟨1, [], [.node .k (.root 0) [.edge 1], .edge], [], []⟩
  eta := []
def agentA : BD T := ⟨1, [], [.node .k (.root 0) [.edge 1], .edge,
  .node .room (.root 0) [], .node .k (.node 2) [.edge 4], .edge,
  .node .room (.root 0) [], .node .k (.node 5) [.edge 7], .edge], [], []⟩
/-- One room, the other, or both go into the parameter. -/
example : (step sig [dropR] agentA).length = 3 := by decide

/-- Row 2: identity on `(k ∣ □₀) ∥ room.k` in `room.(k ∣ k ∣ room.room.k)`:
    the middle room holds root 1's place, so it stays in the context. -/
def rB : RuleD T where
  redex := ⟨2, [.root 0], [.node .k (.root 0) [.edge 1], .edge, .node .room (.root 1) [],
    .node .k (.node 2) [.edge 4], .edge], [], []⟩
  reactum := ⟨2, [.root 0], [.node .k (.root 0) [.edge 1], .edge, .node .room (.root 1) [],
    .node .k (.node 2) [.edge 4], .edge], [], []⟩
  eta := [0]
def aB : BD T := ⟨1, [], [.node .room (.root 0) [], .node .k (.node 0) [.edge 2], .edge,
  .node .k (.node 0) [.edge 4], .edge, .node .room (.node 0) [], .node .room (.node 5) [],
  .node .k (.node 6) [.edge 8], .edge], [], []⟩
example : (step sig [rB] aB).length ≠ 0 := by decide

/-- Row 3: two sites under one node, `room.(□₀ ∣ □₁)` in `room.(k ∣ k)`:
    one `k` to each site, either way round. -/
def twoR : RuleD T where
  redex := ⟨1, [.node 0, .node 0], [.node .room (.root 0) []], [], []⟩
  reactum := ⟨1, [.node 0, .node 0], [.node .room (.root 0) []], [], []⟩
  eta := [0, 1]
def agentB : BD T := ⟨1, [], [.node .room (.root 0) [], .node .k (.node 0) [.edge 2], .edge,
  .node .k (.node 0) [.edge 4], .edge], [], []⟩
example : (step sig [twoR] agentB).length = 2 := by decide

/-- Row 4: two roots placed at ONE agent root, `(k ∣ □₀) ∥ (k ∣ □₁)` in
    `k ∣ k ∣ room.k ∣ room.k`: each site gets one room. -/
def twoRootsR : RuleD T where
  redex := ⟨2, [.root 0, .root 1], [.node .k (.root 0) [.edge 1], .edge,
    .node .k (.root 1) [.edge 3], .edge], [], []⟩
  reactum := ⟨2, [.root 0, .root 1], [.node .k (.root 0) [.edge 1], .edge,
    .node .k (.root 1) [.edge 3], .edge], [], []⟩
  eta := [0, 1]
def agentD : BD T := ⟨1, [], [.node .k (.root 0) [.edge 1], .edge, .node .k (.root 0) [.edge 3], .edge,
  .node .room (.root 0) [], .node .k (.node 4) [.edge 6], .edge,
  .node .room (.root 0) [], .node .k (.node 7) [.edge 9], .edge], [], []⟩
example : twoRootsR.check sig = true := by decide
example : (step sig [twoRootsR] agentD).length ≠ 0 := by decide

/-- Row 5: an idle redex edge, matched to an idle agent edge. -/
def idleR : RuleD T where
  redex := ⟨1, [], [.node .k (.root 0) [.edge 1], .edge, .edge], [], []⟩
  reactum := ⟨1, [], [.node .k (.root 0) [.edge 1], .edge], [], []⟩
  eta := []
def agentC : BD T := ⟨1, [], [.node .k (.root 0) [.edge 1], .edge, .edge], [], []⟩
example : (step sig [idleR] agentC).length = 1 := by decide

/-- Row 6: a redex outer name `y` with no points, linked by the context to
    the agent's outer name `z`. -/
def nameR : RuleD T where
  redex := ⟨1, [], [.node .k (.root 0) [.edge 1], .edge], [], [0]⟩
  reactum := ⟨1, [], [.node .k (.root 0) [.name 0]], [], [0]⟩
  eta := []
def agentE : BD T := ⟨1, [], [.node .k (.root 0) [.edge 1], .edge], [], [5]⟩
example : nameR.check sig = true := by decide
example : (step sig [nameR] agentE).length ≠ 0 := by decide

end BigraphSim.Test
