/-
  locus — diagrams generated from the terms.

  The original plan was to serialise `Mor`
  and `BMor` so an outside renderer could read them.  That was the wrong
  plan.  Lean emits the SVG itself, and doing it here rather than downstream
  buys the one thing a separate renderer cannot have:

  **`draw`, `term` and `atomLabel` are EXHAUSTIVE matches over `BMor`.**  Add
  a constructor to the syntax and this file stops compiling until the new
  former is given a drawing AND a printed form.  A diagram that disagrees
  with the calculus cannot be produced, because the renderer is typechecked
  against the same inductive the theorems are about.  That is the gate
  register's discipline, applied to notation, for free.

  It also removes an interchange format, a parser, and the drift between
  them — three things that exist only to carry a term from one language to
  another, when the term never needed to leave.

  THE VOCABULARY, as fixed for the graphical interface: a control is a
  dashed rounded boundary that contains; a wire is a solid line that crosses
  boundaries freely; and `◯` is a SHEATH ON THE WIRE, never a region —
  because `dischargeC` says a boundary links may leave carries nothing.  Two
  dynamic marks were added when the reaction relation arrived: a REDEX is
  outlined in the "go" accent, and a PASSIVE control is drawn with a solid
  grey boundary instead of a dashed one, because dashes read as permeable
  and a passive region is precisely the one nothing gets through.

  Both dynamic marks are supplied by the CALLER, as `hot` and `psv`.  The
  renderer does not decide what can fire: `Reacts` does, and a page that
  highlights the wrong box is a page that lied, not a renderer that was
  wrong.  `hot` receives the enclosing control names, outermost first, so a
  redex inside `hall` can be marked while an identical term inside `note`
  is not — which is the whole of the activity story, in one argument.

  Layout is deliberately plain: `comp` runs left to right with a connecting
  wire, `tens` stacks, a control insets its contents by one cell.  Good
  enough to be read, and honest about being a first pass; the interesting
  work is that the drawing is derived rather than drawn.
-/
import Locus.Bigraph

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

variable {C B : Type}

/-- Width in cells. -/
def wid {S : BSig C B} : {a b : BTy C B} → BMor S a b → Nat
  | _, _, .comp f g  => wid f + wid g + 1
  | _, _, .tens f g  => Nat.max (wid f) (wid g)
  | _, _, .cmapC _ f => wid f + 2
  | _, _, .cmap f    => wid f + 2
  | _, _, _          => 3

/-- **How many wires a type carries**: one per tensor leaf.  `unit` carries
    none.  A control and a `◯` carry ONE however much they contain, because
    a boundary is one thing — which is why both have to FAN at their edge,
    and why the fan is drawn. -/
def arity : BTy C B → Nat
  | .tensor a b => arity a + arity b
  | .unit       => 0
  | _           => 1

/-- `n` port offsets, evenly spaced down a box of height `h`. -/
def spread (n h : Nat) : List Nat :=
  (List.range n).map (fun i => h * (2 * i + 1) / (2 * n))

/-- Height in cells.  An atom is as tall as its widest interface, so a
    `copy` with two outputs is drawn with room for two. -/
def hgt {S : BSig C B} : {a b : BTy C B} → BMor S a b → Nat
  | _, _, .comp f g  => Nat.max (hgt f) (hgt g)
  | _, _, .tens f g  => hgt f + hgt g
  | _, _, .cmapC _ f => hgt f + 2
  | _, _, .cmap f    => hgt f + 2
  | a, b, _          => Nat.max 2 (Nat.max (arity a) (arity b))

/-- The label an atomic former carries.  EXHAUSTIVE: adding a constructor to
    `BMor` breaks this match until it is given a drawing. -/
def atomLabel [ToString C] {S : BSig C B}
    (lbl : {a b : BTy C B} → S.Box a b → String) :
    {a b : BTy C B} → BMor S a b → String
  | _, _, .box f        => lbl f
  | _, _, .id _         => "id"
  | _, _, .swap _ _     => "×"
  | _, _, .assoc _ _ _  => "α"
  | _, _, .assoc' _ _ _ => "α⁻"
  | _, _, .lunit _      => "λ"
  | _, _, .lunit' _     => "λ⁻"
  | _, _, .runit _      => "ρ"
  | _, _, .runit' _     => "ρ⁻"
  | _, _, .eta _        => "η"
  | _, _, .mu _         => "μ"
  | _, _, .str _ _      => "str"
  | _, _, .strC k _ _   => "str " ++ toString k
  | _, _, .copy _       => "▲"
  | _, _, .del _        => "⊣"
  | _, _, .comp _ _     => "∘"
  | _, _, .tens _ _     => "⊗"
  | _, _, .cmap _       => "◯"
  | _, _, .cmapC k _    => toString k

/-- The term, written out.  Same exhaustiveness guarantee as `draw`, and it
    is worth having both: the diagram is what a reader looks at and the term
    is what they can check the diagram against, and neither can drift from
    the syntax without the build stopping. -/
def term [ToString C] {S : BSig C B}
    (lbl : {a b : BTy C B} → S.Box a b → String) :
    {a b : BTy C B} → BMor S a b → String
  | _, _, .comp f g  => "(" ++ term lbl f ++ " ; " ++ term lbl g ++ ")"
  | _, _, .tens f g  => "(" ++ term lbl f ++ " ⊗ " ++ term lbl g ++ ")"
  | _, _, .cmapC k f => toString k ++ "[" ++ term lbl f ++ "]"
  | _, _, .cmap f    => "◯(" ++ term lbl f ++ ")"
  | _, _, m          => atomLabel lbl m


private def ind (n : Nat) : String := String.join (List.replicate (2 * n) " ")

/-- A type as Lean source, consulting a caller-supplied abbreviation table
    first.  The table is display only: get it wrong and the listing fails to
    re-elaborate, which is a check that can be run. -/
def tySrc [ToString C] [ToString B] (nm : BTy C B → Option String) :
    BTy C B → String
  | .base b     => (nm (.base b)).getD ("(.base \"" ++ toString b ++ "\")")
  | .unit       => (nm .unit).getD ".unit"
  | .tensor a b => (nm (.tensor a b)).getD ("(.tensor " ++ tySrc nm a ++ " " ++ tySrc nm b ++ ")")
  | .circ a     => (nm (.circ a)).getD ("(.circ " ++ tySrc nm a ++ ")")
  | .ctrl k a   => (nm (.ctrl k a)).getD ("(.ctrl \"" ++ toString k ++ "\" " ++ tySrc nm a ++ ")")

/-- The term as LEAN SOURCE, so the definition shown to a reader is emitted
    rather than copied by hand.  Same exhaustiveness guarantee as `draw`.

    The box payload is printed via `lbl` inside quotes, which is right when a
    signature names its boxes by strings and wrong otherwise; a signature
    with structured boxes needs its own printer. -/
def leanSrc [ToString C] [ToString B] {S : BSig C B}
    (lbl : {a b : BTy C B} → S.Box a b → String) (nm : BTy C B → Option String) :
    {a b : BTy C B} → BMor S a b → Nat → String
  | _, _, @BMor.comp _ _ _ _ bt _ f g, d =>
      -- the middle type is NOT recoverable from the endpoints, so it is
      -- printed: without it the listing would not re-elaborate
      "(.comp (b := " ++ tySrc nm bt ++ ")\n" ++ ind (d+1) ++ leanSrc lbl nm f (d+1)
        ++ "\n" ++ ind (d+1) ++ leanSrc lbl nm g (d+1) ++ ")"
  | _, _, .tens f g, d =>
      "(.tens\n" ++ ind (d+1) ++ leanSrc lbl nm f (d+1)
        ++ "\n" ++ ind (d+1) ++ leanSrc lbl nm g (d+1) ++ ")"
  | _, _, .cmapC k f, d => "(.cmapC \"" ++ toString k ++ "\" " ++ leanSrc lbl nm f d ++ ")"
  | _, _, .cmap f, d    => "(.cmap " ++ leanSrc lbl nm f d ++ ")"
  | _, _, .box f, _     => "(.box \"" ++ lbl f ++ "\")"
  | _, _, .id _, _      => "(.id _)"
  | _, _, .swap _ _, _  => "(.swap _ _)"
  | _, _, .assoc _ _ _, _  => "(.assoc _ _ _)"
  | _, _, .assoc' _ _ _, _ => "(.assoc' _ _ _)"
  | _, _, .lunit _, _   => "(.lunit _)"
  | _, _, .lunit' _, _  => "(.lunit' _)"
  | _, _, .runit _, _   => "(.runit _)"
  | _, _, .runit' _, _  => "(.runit' _)"
  | _, _, .eta _, _     => "(.eta _)"
  | _, _, .mu _, _      => "(.mu _)"
  | _, _, .str _ _, _   => "(.str _ _)"
  | _, _, .strC k _ _, _ => "(.strC \"" ++ toString k ++ "\" _ _)"
  | _, _, .copy _, _    => "(.copy _)"
  | _, _, .del _, _     => "(.del _)"

def cellPx : Nat := 30

/-- Where wires meet a term's LEFT edge, as `(dx, dy)` from the top-left of
    the term's own cell box.  ONE PER WIRE OF THE TYPE, and carrying its own
    `dx`, which is the whole point: in a `tens` the rows have different
    widths, so their right edges are at different places, and a connector
    drawn to the parent's edge instead of the row's own comes adrift the
    moment a row shrinks — which is exactly what firing a rule does. -/
def lports {S : BSig C B} : {a b : BTy C B} → BMor S a b → List (Nat × Nat)
  | _, _, .comp f g =>
      let h := Nat.max (hgt f) (hgt g)
      (lports f).map (fun q => (q.1, q.2 + cellPx * (h - hgt f) / 2))
  | _, _, .tens f g =>
      lports f ++ (lports g).map (fun q => (q.1, q.2 + cellPx * hgt f))
  | _, _, .cmapC _ f => [(0, cellPx * (hgt f + 2) / 2)]
  | _, _, .cmap f    => [(0, cellPx * (hgt f + 2) / 2)]
  | a, _, m          => (spread (arity a) (cellPx * hgt m)).map (fun y => (0, y))

/-- Where wires meet a term's RIGHT edge. -/
def rports {S : BSig C B} : {a b : BTy C B} → BMor S a b → List (Nat × Nat)
  | _, _, .comp f g =>
      let h := Nat.max (hgt f) (hgt g)
      (rports g).map (fun q => (q.1 + cellPx * (wid f + 1), q.2 + cellPx * (h - hgt g) / 2))
  | _, _, .tens f g =>
      rports f ++ (rports g).map (fun q => (q.1, q.2 + cellPx * hgt f))
  | _, _, .cmapC _ f => [(cellPx * (wid f + 2), cellPx * (hgt f + 2) / 2)]
  | _, _, .cmap f    => [(cellPx * (wid f + 2), cellPx * (hgt f + 2) / 2)]
  | _, b, m          => (spread (arity b) (cellPx * hgt m)).map (fun y => (cellPx * wid m, y))

/-- Escape for XML text.

    AXIOM NOTE.  This module's profile is `[propext, Classical.choice,
    Quot.sound]`, wider than the rest of the development, and the choice
    arrives entirely through `String.toList` in core — string iteration is
    proved by well-founded recursion.  `String.replace` brings it in too, so
    there is no version of this function that avoids it.

    That is recorded rather than worked around, because it costs nothing
    here: `draw` is a PROGRAM, and no theorem in this repository depends on
    it.  Should one ever — a faithfulness result, that distinct terms draw
    differently, would be the obvious candidate — this is the line to
    revisit first. -/
def esc (s : String) : String :=
  String.join (s.toList.map fun c =>
    if c == '&' then "&amp;"
    else if c == '<' then "&lt;"
    else if c == '>' then "&gt;"
    else String.singleton c)

/-- Is this type under the modality? -/
private def isMod : BTy C B → Bool
  | .circ _ => true
  | _       => false

/-- One wire, sheathed when the type it carries is `◯`-ed.  The sheath is
    read off the TYPE, not off the term: `◯` is a property of a wire, so a
    renderer that decided it from syntax would be guessing. -/
private def strand (mod : Bool) (d : String) : String :=
  (if mod then s!"<path class=\"sheath\" d=\"{d}\"/>" else "")
    ++ s!"<path class=\"wire\" d=\"{d}\"/>"

private def cell (label : String) (isHot : Bool) (x y w h : Nat) : String :=
  let cls := if isHot then "bx hot" else "bx"
  s!"<rect class=\"{cls}\" x=\"{x+4}\" y=\"{y+4}\" width=\"{w-8}\" height=\"{h-8}\" rx=\"5\"/>" ++
  s!"<text class=\"bxl\" x=\"{x + w/2}\" y=\"{y + h/2}\">{esc label}</text>"

/-- SVG for a term, placed at `(x,y)` in its own `wid × hgt` cell box.

    `hot` is given the enclosing control names, outermost first, and the
    atom's label; `psv` is given a control name.  EXHAUSTIVE over `BMor`,
    which is the point: the renderer cannot fall behind the syntax without
    failing to compile. -/
def draw [ToString C] {S : BSig C B}
    (lbl : {a b : BTy C B} → S.Box a b → String)
    (hot : List String → String → Bool)
    (psv : String → Bool) :
    {a b : BTy C B} → BMor S a b → List String → Nat → Nat → String
  | _, _, @BMor.comp _ _ _ _ bt _ f g, p, x, y =>
      -- centre both halves in the combined height, then join port to port,
      -- each wire from the SOURCE's own right edge rather than the parent's
      let h := Nat.max (hgt f) (hgt g)
      let yf := y + cellPx * (h - hgt f) / 2
      let yg := y + cellPx * (h - hgt g) / 2
      let wf := cellPx * wid f
      let rs := (rports f).map (fun q => (x + q.1, yf + q.2))
      let ls := (lports g).map (fun q => (x + wf + cellPx + q.1, yg + q.2))
      let n := Nat.max 1 (Nat.min rs.length ls.length)
      let ds : List String :=
        (List.zip rs ls).mapIdx fun i ab =>
          let bx := x + wf + cellPx * (i + 1) / (n + 1)
          s!"M{ab.1.1 - 4} {ab.1.2} H{bx} V{ab.2.2} H{ab.2.1 + 4}"
      draw lbl hot psv f p x yf
        ++ String.join (ds.map (strand (isMod bt)))
        ++ draw lbl hot psv g p (x + wf + cellPx) yg
  | _, _, .tens f g, p, x, y =>
      draw lbl hot psv f p x y ++ draw lbl hot psv g p x (y + cellPx * hgt f)
  | _, _, @BMor.cmapC _ _ _ k ain bout f, p, x, y =>
      let w := cellPx * (wid f + 2)
      let h := cellPx * (hgt f + 2)
      let nm := toString k
      let rc := if psv nm then "rgn psv" else "rgn"
      let lc := if psv nm then "rgl psv" else "rgl"
      let mid := y + h / 2
      -- ONE wire outside, as many as the interior needs inside: the fan is
      -- where a boundary bundles, and it has to be drawn or the picture
      -- claims a control has the arity of its contents
      let fin := (lports f).map fun q =>
        strand (isMod ain) s!"M{x+2} {mid} H{x + cellPx - 10} V{y + cellPx + q.2} H{x + cellPx + q.1 + 4}"
      let fout := (rports f).map fun q =>
        strand (isMod bout) s!"M{x + cellPx + q.1 - 4} {y + cellPx + q.2} H{x + w - cellPx + 10} V{mid} H{x + w - 2}"
      s!"<rect class=\"{rc}\" x=\"{x+6}\" y=\"{y+6}\" width=\"{w-12}\" height=\"{h-12}\" rx=\"12\"/>"
        ++ s!"<text class=\"{lc}\" x=\"{x+16}\" y=\"{y+26}\">{esc nm}</text>"
        ++ String.join fin ++ String.join fout
        ++ draw lbl hot psv f (p ++ [nm]) (x + cellPx) (y + cellPx)
  | _, _, .cmap f, p, x, y =>
      -- `◯` is ON THE WIRE.  Outside the lens the wire is violet and there
      -- is one of it; inside, the value is NOT modal and has as many wires
      -- as its type.  The violet stops at the lens, which is the honest
      -- picture: a sheath spanning the interior would say the contents are
      -- themselves under the constraint, and they are not.
      let w := cellPx * (wid f + 2)
      let h := cellPx * (hgt f + 2)
      let mid := y + h / 2
      let lx := x + cellPx - 10
      let rx := x + w - cellPx + 10
      let fin := (lports f).map fun q =>
        s!"<path class=\"wire\" d=\"M{lx} {y + cellPx + q.2} H{x + cellPx + q.1 + 4}\"/>"
      let fout := (rports f).map fun q =>
        s!"<path class=\"wire\" d=\"M{x + cellPx + q.1 - 4} {y + cellPx + q.2} H{rx}\"/>"
      strand true s!"M{x+2} {mid} H{lx}" ++ strand true s!"M{rx} {mid} H{x + w - 2}"
        ++ s!"<path class=\"lens\" d=\"M{lx} {y + cellPx - 6} V{y + h - cellPx + 6}\"/>"
        ++ s!"<path class=\"lens\" d=\"M{rx} {y + cellPx - 6} V{y + h - cellPx + 6}\"/>"
        ++ String.join fin ++ String.join fout
        ++ draw lbl hot psv f p (x + cellPx) (y + cellPx)
  | _, _, m, p, x, y =>
      let l := atomLabel lbl m
      cell l (hot p l) x y (cellPx * wid m) (cellPx * hgt m)

/-- A whole diagram, with lead-in and lead-out wires so that the interface
    of the term is visible — and so that a `◯` codomain shows up as violet
    on the outgoing wire rather than only as a box called `η`. -/
def svgWith [ToString C] {S : BSig C B} (extra : String)
    (lbl : {a b : BTy C B} → S.Box a b → String)
    (hot : List String → String → Bool) (psv : String → Bool)
    {a b : BTy C B} (m : BMor S a b) : String :=
  let lead := 40
  let w := cellPx * wid m + 2 * lead
  let h := cellPx * hgt m + 16
  let ins := String.join ((lports m).map fun q =>
    strand (isMod a) s!"M0 {q.2 + 8} H{lead + q.1 + 2}")
  let outs := String.join ((rports m).map fun q =>
    strand (isMod b) s!"M{lead + q.1 - 2} {q.2 + 8} H{w}")
  s!"<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 {w} {h}\" width=\"{w}\" height=\"{h}\" role=\"img\">"
    ++ extra ++ ins ++ outs ++ draw lbl hot psv m [] lead 8 ++ "</svg>"

def svg [ToString C] {S : BSig C B}
    (lbl : {a b : BTy C B} → S.Box a b → String)
    (hot : List String → String → Bool) (psv : String → Bool)
    {a b : BTy C B} (m : BMor S a b) : String :=
  svgWith "" lbl hot psv m

/-- Nothing is a redex. -/
def noHot : List String → String → Bool := fun _ _ => false

/-- Everything directly inside one of these controls is a redex. -/
def hotIn (ks : List String) : List String → String → Bool :=
  fun p _ => ks.any (fun k => p == [k])

/-- No control is passive. -/
def noPsv : String → Bool := fun _ => false

end Locus
