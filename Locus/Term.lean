/-
  locus — VARIABLES AND BINDING, with the modality left general.

  THE CLAIM TO BE CAREFUL ABOUT.  "Programs polymorphic in the monad" in
  Haskell means `Monad m => ...`: a dictionary the program receives and may
  use.  Here it is stronger and simpler, and the difference is worth stating
  because it is the whole type-soundness story.

  `◯` is a type former of the OBJECT language.  A term of `Tm S Γ a` — and
  the `BMor` it compiles to — mentions no `LaxMonad` anywhere.  There is no
  dictionary, so there is nothing instance-specific a program could reach
  for: the only things it can do to a `◯` are `η`, `μ`, `cmap` and `str`,
  which is parametricity enforced by the syntax rather than promised by a
  convention.  The choice of monad happens in the MODEL, at `BFrame.mon`,
  after the program is written and after it has run.

  So "write under the general monad, call in instances later" is not a
  discipline to keep to.  It is the only thing the types permit.

  WHAT BINDING IS HERE.

  * A variable is a WIRE.  A term with free variables `Γ` is a morphism out
    of `tyOf Γ`, and `proj` builds the projections from `del` and the
    unitors (`copy` shares the context between two subterms) — which the
    calculus already has, so no new term former.
  * `let x = e in f` is `copy ; (e ⊗ id) ; f`.  Cartesian binding, free.
  * `x ⇐ e ; f` — Moggi's computational let, the one that matters — is

        Γ --copy--> Γ ⊗ Γ --e⊗id--> ◯a ⊗ Γ --str--> ◯(a ⊗ Γ)
                                    --cmap f--> ◯◯b --μ--> ◯b

    DEFINABLE from `str`, `cmap` and `μ`.  Nothing is added to `BMor`,
    `BMEq` or `Reacts`, so every instance supports binding automatically and
    none can support it differently.
  * `inCtrl` is the binder the PLACE layer forces, and it is the interesting
    one.  `strC` carries the context INTO a control, so a variable may be
    used inside a node; there is no costrength, so nothing may be carried
    out (`no_discharge_without_costrength`).  The locality discipline of
    binding bigraphs shows up here as a typing rule.

  THE TYPE SOUNDNESS THEOREM.  `compile_sound`:

      beval I (compile t) (envTup γ)  =  evalTm I t γ

  for EVERY frame and every `LaxMonad`.  The right-hand side is the direct
  interpreter — an environment-passing recursion whose `bind` case is
  Kleisli `μ ∘ map` and mentions `str` nowhere.  The left is what the
  calculus computes.  They agree, universally in the monad, and the step
  that makes them agree is `LaxMonad.str_eq`: the eleven laws PIN the
  strength to the canonical one, so a `bind` routed through `str` cannot
  diverge from the `bind` an interpreter writes.  Without that lemma
  "monad-general" would be a claim about syntax with no semantic force.

  AND EXECUTION IS MONAD-INDEPENDENT.  Reduction is syntactic: `steps`
  never looks at a frame.  `reduce_then_instantiate` says running first and
  interpreting after agrees with interpreting first, in every instance at
  once.  That is the square the phrase "call in instances later" names.

  NOT DONE.  No internal hom, so no λ: a function is a morphism, not a
  value, and higher-order programs are out of reach until `BTy` gains an
  arrow.  No recursion.  Named surface syntax is a macro layer over the de
  Bruijn indices here and is not written.
-/
import Locus.Monad
import Locus.BigraphModel
import Locus.Steps
import Locus.Reaction

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

variable {C B : Type}

/-! ## Contexts and variables

A TYPING context: `TCtx`, a list of types, denoting their tensor.  (Not
`Locus.Ctx`, which is the one-hole TERM context of `Locus/LTS.lean` — two
different things that both want the word.)  A variable is a typed de Bruijn
index, and compiles to a projection built from `copy` and `del`, so
variables cost the calculus nothing it did not already have. -/

abbrev TCtx (C B : Type) := List (BTy C B)

def tyOf : TCtx C B → BTy C B
  | []     => .unit
  | a :: Γ => .tensor a (tyOf Γ)

inductive Var : TCtx C B → BTy C B → Type where
  | z {a : BTy C B} {Γ : TCtx C B}   : Var (a :: Γ) a
  | s {a b : BTy C B} {Γ : TCtx C B} : Var Γ b → Var (a :: Γ) b

def proj {S : BSig C B} :
    {Γ : TCtx C B} → {a : BTy C B} → Var Γ a → BMor S (tyOf Γ) a
  | _ :: Γ, a,     .z   => .comp (.tens (.id a) (.del (tyOf Γ))) (.runit a)
  | a :: Γ, _,     .s v => .comp (.tens (.del a) (.id (tyOf Γ)))
                             (.comp (.lunit (tyOf Γ)) (proj v))

/-! ## Terms

Typed, so "well-typed programs compile" is by construction rather than by
theorem: there is no untyped term to rule out. -/

inductive Tm (S : BSig C B) : TCtx C B → BTy C B → Type where
  | var    {Γ a}      : Var Γ a → Tm S Γ a
  | star   {Γ}        : Tm S Γ .unit
  | pair   {Γ a b}    : Tm S Γ a → Tm S Γ b → Tm S Γ (.tensor a b)
  | fst    {Γ a b}    : Tm S Γ (.tensor a b) → Tm S Γ a
  | snd    {Γ a b}    : Tm S Γ (.tensor a b) → Tm S Γ b
  /-- `let x = s in t` — cartesian binding. -/
  | letIn  {Γ a b}    : Tm S Γ a → Tm S (a :: Γ) b → Tm S Γ b
  /-- `η` — a value as a trivially-constrained computation. -/
  | ret    {Γ a}      : Tm S Γ a → Tm S Γ (.circ a)
  /-- `x ⇐ s ; t` — Moggi's computational let.  The only way to open a
      `◯`, and it is monad-general by construction. -/
  | bind   {Γ a b}    : Tm S Γ (.circ a) → Tm S (a :: Γ) (.circ b) → Tm S Γ (.circ b)
  /-- A primitive of the signature, applied. -/
  | prim   {Γ a b}    : S.Box a b → Tm S Γ a → Tm S Γ b
  /-- Work inside a control node, with the context carried in by `strC`.
      There is no rule the other way: a variable bound inside a node does
      not escape it. -/
  | inCtrl {Γ k a b}  : Tm S Γ (.ctrl k a) → Tm S (a :: Γ) b → Tm S Γ (.ctrl k b)

/-- Left strength, from the right one by conjugating with the crossing.
    `Locus/Core.lean` has this for `Mor`; the place layer needs its own. -/
def strLB {S : BSig C B} (a b : BTy C B) :
    BMor S (.tensor (.circ a) b) (.circ (.tensor a b)) :=
  .comp (.swap (.circ a) b) (.comp (.str b a) (.cmap (.swap b a)))

/-! ## Compilation

Every clause is built from term formers the calculus already had.  Nothing
here extends `BMor`, which is why binding is available in every model and
identically in each. -/

def compile {S : BSig C B} :
    {Γ : TCtx C B} → {a : BTy C B} → Tm S Γ a → BMor S (tyOf Γ) a
  | _, _, .var v      => proj v
  | Γ, _, .star       => .del (tyOf Γ)
  | Γ, _, .pair s t   => .comp (.copy (tyOf Γ)) (.tens (compile s) (compile t))
  | _, a, .fst (b := b) t =>
      .comp (compile t) (.comp (.tens (.id a) (.del b)) (.runit a))
  | _, b, .snd (a := a) t =>
      .comp (compile t) (.comp (.tens (.del a) (.id b)) (.lunit b))
  | Γ, _, .letIn s t  =>
      .comp (.copy (tyOf Γ)) (.comp (.tens (compile s) (.id (tyOf Γ))) (compile t))
  | _, _, .ret t      => .comp (compile t) (.eta _)
  | Γ, _, .bind (a := a) s t =>
      .comp (.copy (tyOf Γ))
        (.comp (.tens (compile s) (.id (tyOf Γ)))
          (.comp (strLB a (tyOf Γ))
            (.comp (.cmap (compile t)) (.mu _))))
  | _, _, .prim f t   => .comp (compile t) (.box f)
  | Γ, _, .inCtrl (k := k) (a := a) s t =>
      .comp (.copy (tyOf Γ))
        (.comp (.tens (.id (tyOf Γ)) (compile s))
          (.comp (.strC k (tyOf Γ) a)
            (.cmapC k (.comp (.swap (tyOf Γ) a) (compile t)))))

/-! ## Notation

Terse rather than named: a named surface syntax is a macro layer over these
indices and is not the semantics. -/

namespace TmNotation

scoped notation:max "#0" => Tm.var Var.z
scoped notation:max "#1" => Tm.var (Var.s Var.z)
scoped notation:max "#2" => Tm.var (Var.s (Var.s Var.z))
/-- `s ⤜ t` is `x ⇐ s ; t`, with `x` as `#0` in `t`. -/
scoped infixr:55 " ⤜ " => Tm.bind
/-- `s ⤙ t` is `let x = s in t`. -/
scoped infixr:55 " ⤙ " => Tm.letIn
scoped notation:max "η[" t "]" => Tm.ret t
scoped notation:max "⟪" f "⟫" t:max => Tm.prim f t

end TmNotation

/-! ## The direct interpreter

What one would write without a calculus: environments and a recursion.  Its
`bind` case is Kleisli — `μ ∘ map` — and mentions `str` nowhere. -/

inductive Env (M : BFrame C B) : TCtx C B → Type where
  | nil  : Env M []
  | cons {a : BTy C B} {Γ : TCtx C B} : bden M a → Env M Γ → Env M (a :: Γ)

def envTup {M : BFrame C B} : {Γ : TCtx C B} → Env M Γ → bden M (tyOf Γ)
  | [],     .nil      => PUnit.unit
  | _ :: _, .cons x γ => (x, envTup γ)

def lookupE {M : BFrame C B} :
    {Γ : TCtx C B} → {a : BTy C B} → Var Γ a → Env M Γ → bden M a
  | _ :: _, _, .z,   .cons x _ => x
  | _ :: _, _, .s v, .cons _ γ => lookupE v γ

def evalTm {S : BSig C B} {M : BFrame C B} (I : BInterp S M) :
    {Γ : TCtx C B} → {a : BTy C B} → Tm S Γ a → Env M Γ → bden M a
  | _, _, .var v,      γ => lookupE v γ
  | _, _, .star,       _ => PUnit.unit
  | _, _, .pair s t,   γ => (evalTm I s γ, evalTm I t γ)
  | _, _, .fst t,      γ => (evalTm I t γ).1
  | _, _, .snd t,      γ => (evalTm I t γ).2
  | _, _, .letIn s t,  γ => evalTm I t (.cons (evalTm I s γ) γ)
  | _, _, .ret t,      γ => M.mon.eta (evalTm I t γ)
  | _, _, .bind s t,   γ =>
      M.mon.mu (M.mon.map (fun x => evalTm I t (.cons x γ)) (evalTm I s γ))
  | _, _, .prim f t,   γ => I.box f (evalTm I t γ)
  | _, _, .inCtrl s t, γ =>
      ((evalTm I s γ).1, evalTm I t (.cons (evalTm I s γ).2 γ))

/-! ## Type soundness, universally in the monad -/

theorem proj_sound {S : BSig C B} {M : BFrame C B} (I : BInterp S M) :
    ∀ {Γ : TCtx C B} {a : BTy C B} (v : Var Γ a) (γ : Env M Γ),
      beval I (proj v) (envTup γ) = lookupE v γ := by
  intro Γ a v
  induction v with
  | z => intro γ; cases γ; rfl
  | s v ih => intro γ; cases γ; exact ih _

/-- The one place the calculus and the interpreter could have diverged: the
    compiled `bind` goes through `str`, the interpreter's does not.
    `str_eq` closes the gap, and it holds of every `LaxMonad`. -/
theorem bind_den {M : BFrame C B} {a b : BTy C B} {G : BTy C B}
    (f : bden M G → M.mon.T (bden M a))
    (h : bden M a × bden M G → M.mon.T (bden M b))
    (g : bden M G) :
    M.mon.mu (M.mon.map h
        (M.mon.map (fun q => (q.2, q.1)) (M.mon.str (g, f g))))
      = M.mon.mu (M.mon.map (fun x => h (x, g)) (f g)) := by
  rw [M.mon.str_eq, ← M.mon.map_comp, ← M.mon.map_comp]

/-- **Compilation is sound, for every choice of `◯`.**  The categorical
    semantics of the compiled morphism and the direct interpreter agree,
    with no hypothesis on the monad beyond the eleven laws. -/
theorem compile_sound {S : BSig C B} {M : BFrame C B} (I : BInterp S M) :
    ∀ {Γ : TCtx C B} {a : BTy C B} (t : Tm S Γ a) (γ : Env M Γ),
      beval I (compile t) (envTup γ) = evalTm I t γ := by
  intro Γ a t
  induction t with
  | var v => intro γ; exact proj_sound I v γ
  | star => intro _; rfl
  | pair s t ihs iht =>
      intro γ
      exact (congrArg (fun u => (u, beval I (compile t) (envTup γ))) (ihs γ)).trans
        (congrArg (fun v => (evalTm I s γ, v)) (iht γ))
  | fst t ih => intro γ; exact congrArg Prod.fst (ih γ)
  | snd t ih => intro γ; exact congrArg Prod.snd (ih γ)
  | letIn s t ihs iht =>
      intro γ
      exact (congrArg (fun u => beval I (compile t) (u, envTup γ)) (ihs γ)).trans
        (iht (.cons (evalTm I s γ) γ))
  | ret t ih => intro γ; exact congrArg M.mon.eta (ih γ)
  | bind s t ihs iht =>
      intro γ
      refine (bind_den (fun g => beval I (compile s) g) (beval I (compile t))
        (envTup γ)).trans ?_
      refine congrArg M.mon.mu ?_
      rw [ihs γ]
      exact congrArg (fun k => M.mon.map k (evalTm I s γ))
        (funext fun x => iht (.cons x γ))
  | prim f t ih => intro γ; exact congrArg (I.box f) (ih γ)
  | inCtrl s t ihs iht =>
      intro γ
      refine Eq.trans ?_
        (congrArg (fun z => ((evalTm I s γ).1, z)) (iht (.cons (evalTm I s γ).2 γ)))
      exact congrArg (fun p => (p.1, beval I (compile t) (p.2, envTup γ))) (ihs γ)

/-! ## Executing under the general monad, instantiating after

Reduction is syntactic — `steps` and `Reacts` never look at a frame — so a
program may be run before any monad is chosen.  This says nothing is lost
by doing so. -/

/-- **The square commutes.**  Reduce first and interpret, or interpret
    first: the same value, in every instance at once.  So running a program
    under the general modality and calling in an instance afterwards is
    sound, and it is sound for a reason — `reacts_valid` — rather than by
    construction. -/
theorem reduce_then_instantiate {S : BSig C B} {M : BFrame C B} (I : BInterp S M)
    (R : RuleSet S) (act : C → Prop)
    (hR : ∀ {x y : BTy C B} {f g : BMor S x y}, R.Rule f g → beval I f = beval I g)
    {Γ : TCtx C B} {a : BTy C B} (t : Tm S Γ a) (m : BMor S (tyOf Γ) a)
    (hstep : Reacts R act (compile t) m) (γ : Env M Γ) :
    beval I m (envTup γ) = evalTm I t γ :=
  ((congrFun (reacts_valid I hR hstep) (envTup γ)).symm).trans (compile_sound I t γ)

/-! ## One program, five monads

The demonstration the design is for.  `prog` is written once, with no
monad in sight — its type, `Tm eSig [] ◯ℕ`, has nowhere to put one.  Each
instance is called in afterwards, and `compile_sound` covers all of them
with a single theorem.

On the typeclass question: a Haskell `Monad m =>` constraint hands the
program a dictionary, and the program may use whatever that dictionary
happens to contain.  Here the modality is a type former of the object
language, so there is no dictionary and nothing instance-specific to
reach for.  Instance-specific OPERATIONS — `tick` below — enter through
the SIGNATURE instead, and that is where type soundness bites: to
interpret `tick : ℕ ⟶ ◯ℕ` you must supply a function `ℕ → Mo.T ℕ` at
exactly that type, for the `Mo` you chose.  A wrongly-typed effect is not
a runtime error, it is not a term. -/

namespace Poly

abbrev NT : BTy Unit Unit := .base ()

/-- Two pure primitives and one effect. -/
inductive EBox : BTy Unit Unit → BTy Unit Unit → Type where
  | lit  : Nat → EBox .unit NT
  | add  : EBox (.tensor NT NT) NT
  | tick : EBox NT (.circ NT)

abbrev eSig : BSig Unit Unit := { Box := EBox }

open TmNotation in
/-- `x ⇐ tick 2 ; y ⇐ tick 3 ; ret (x + y)`.

    Written under the general modality.  There is no `LaxMonad` in the
    type, in the term, or in the `BMor` it compiles to. -/
def prog : Tm eSig [] (.circ NT) :=
  .prim .tick (.prim (.lit 2) .star) ⤜
    (.prim .tick (.prim (.lit 3) .star) ⤜
      η[.prim .add (.pair #1 #0)])

/-- The compiled program is a plain morphism.  Nothing to instantiate. -/
def progMor : BMor eSig .unit (.circ NT) := compile prog

/-! ### Calling in an instance -/

def eFrame (Mo : LaxMonad) : BFrame Unit Unit where
  base   := fun _ => Nat
  region := fun _ => PUnit
  mon    := Mo

/-- An instantiation is a monad plus a meaning for each effect, AT THE
    TYPE THE SIGNATURE FIXED.  `tk` cannot be anything else. -/
def eInterp (Mo : LaxMonad) (tk : Nat → Mo.T Nat) : BInterp eSig (eFrame Mo) where
  box := fun {a b} f => match a, b, f with
    | _, _, .lit n => fun _ => (n : Nat)
    | _, _, .add   => fun p => (show Nat from p.1) + (show Nat from p.2)
    | _, _, .tick  => tk

/-- **The theorem that covers every instance at once.**  For any monad and
    any effect interpretation, the compiled morphism and the direct
    interpreter agree.  The five results below are instances of this line. -/
theorem prog_agrees (Mo : LaxMonad) (tk : Nat → Mo.T Nat) :
    beval (eInterp Mo tk) progMor PUnit.unit = evalTm (eInterp Mo tk) prog .nil :=
  compile_sound (eInterp Mo tk) prog .nil

/-- `◯a = a` — the effect is nothing. -/
theorem run_identity :
    (evalTm (eInterp identity (fun n => n)) prog .nil : Nat) = (5 : Nat) := rfl

/-- `◯a = List ℕ × a` — the effect is a log, and the ORDER survives. -/
abbrev wr : LaxMonad :=
  writer (List Nat) [] (fun x y => x ++ y) (fun _ => rfl) List.append_nil List.append_assoc

theorem run_writer :
    (evalTm (eInterp wr (fun n => ([n], n))) prog .nil : List Nat × Nat) = ((([2, 3] : List Nat), (5 : Nat)) : List Nat × Nat) := rfl

/-- `◯a = S → S × a` — the effect reads as well as writes. -/
theorem run_state :
    (evalTm (eInterp (state Nat) (fun n s => (s + n, n))) prog .nil
      : Nat → Nat × Nat) 0 = (((5 : Nat), (5 : Nat)) : Nat × Nat) := rfl

/-- `◯a = Option a` — the effect may fail. -/
theorem run_partial :
    (evalTm (eInterp partial' (fun n => if n = 0 then none else some n)) prog .nil
      : Option Nat) = (some 5 : Option Nat) := rfl

/-- `◯a = List a` — the effect branches, and the branches multiply. -/
theorem run_nondet :
    (evalTm (eInterp nondet (fun n => [n, n + 1])) prog .nil : List Nat) = ([5, 6, 6, 7] : List Nat) := rfl

/-- info: 5 -/
#guard_msgs in #eval (evalTm (eInterp identity (fun n => n)) prog .nil : Nat)
/-- info: ([2, 3], 5) -/
#guard_msgs in #eval (evalTm (eInterp wr (fun n => ([n], n))) prog .nil : List Nat × Nat)
/-- info: [5, 6, 6, 7] -/
#guard_msgs in #eval (evalTm (eInterp nondet (fun n => [n, n + 1])) prog .nil : List Nat)

/-- **Five meanings, one program, one soundness theorem.**  Nothing about
    `prog` changed between them; only what was called in afterwards. -/
theorem one_program_five_monads :
    (evalTm (eInterp identity (fun n => n)) prog .nil : Nat) = (5 : Nat)
      ∧ (evalTm (eInterp wr (fun n => ([n], n))) prog .nil : List Nat × Nat)
          = ((([2, 3] : List Nat), (5 : Nat)) : List Nat × Nat)
      ∧ (evalTm (eInterp (state Nat) (fun n s => (s + n, n))) prog .nil
          : Nat → Nat × Nat) 0 = (((5 : Nat), (5 : Nat)) : Nat × Nat)
      ∧ (evalTm (eInterp partial' (fun n => if n = 0 then none else some n)) prog .nil
          : Option Nat) = (some 5 : Option Nat)
      ∧ (evalTm (eInterp nondet (fun n => [n, n + 1])) prog .nil : List Nat)
          = ([5, 6, 6, 7] : List Nat) :=
  ⟨run_identity, run_writer, run_state, run_partial, run_nondet⟩

/-! ### The place layer's binder

`inCtrl` carries the context INTO a node.  There is no constructor taking a
variable out, and that is not an oversight: `no_discharge_without_costrength`
says the outward direction would collapse the control.  The locality
discipline of binding bigraphs is a typing rule here. -/

open TmNotation in
/-- Inside a node, `#0` is the node's contents and `#1` reaches the
    enclosing context.  Both are usable; neither escapes. -/
def underNode (s : Tm eSig [NT] (.ctrl () NT)) : Tm eSig [NT] (.ctrl () NT) :=
  .inCtrl s (.prim .add (.pair #0 #1))

end Poly

end Locus
