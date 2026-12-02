/-
  locus — HOW TO ADD AN OPERATION, and what it costs.

  THE PROBLEM THIS ANSWERS.  `Locus/Term.lean` added `tick` by writing a
  whole new signature, `eSig`, with its own `lit` and `add` duplicating
  `Locus/Data.lean`'s.  That is not extension, it is a fork: `Tm S Γ a` is
  indexed by `S`, so two signatures are two LANGUAGES, and no program can
  use data and an effect together.  Before this file the development had
  six unrelated signatures and no way to put two of them in one program.

  WHAT A SIGNATURE MAP IS FOR.  `BSigHom S T` renames primitives; `mapM`
  carries a whole morphism along one, and `Tm.map` a whole program.  The
  sum `S ⊞ T` and its two injections are then the composition operator, and
  the theorem that makes extension safe is `beval_mapM`:

      beval I (mapM h f)  =  beval J f     whenever J interprets S as I ∘ h

  So adding `tick` to a signature does not change what any existing program
  MEANS.  Not "we checked the examples" — no program over the old signature
  can observe the new one, because it has no way to name it.  That is the
  type-sound sense of "call in instances later" for operations, as
  `Locus/Term.lean` gave it for monads.

  THE RULE SIDE.  `RuleSet.union` and `reacts_union_left`: adding rules can
  only ADD reductions, never remove one.  Stated honestly, that is a
  one-way guarantee — the union may well destroy determinism, and
  `Locus/Reaction.lean`'s nondeterminism witnesses already show `Reacts`
  does not mind.  (When this was written confluence was not claimed
  anywhere; it is now, for four rule sets, in `Locus/Confluence.lean` and
  what follows it.  The guarantee here is still one-way.)

  AND THE RULES EVERY MONAD SATISFIES.  `monadRules` orients three of the
  modal equations as rewrites — `η;μ`, `◯η;μ` and `◯f;◯g` — and
  `monadValid` proves them sound for EVERY `LaxMonad` at once, from
  `mu_eta_l`, `mu_eta_r` and `map_comp`.  That is what lets the plumbing
  around an effect reduce before any instance has been chosen.  An effect
  itself does not reduce: `tick` is irreducible syntax that only a model
  gives meaning to, which is the correct division and not a gap.
-/
import Locus.Term
import Locus.Match
import Locus.Steps

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

variable {C B : Type}

/-! ## Signature maps -/

/-- A renaming of primitives, respecting interfaces. -/
structure BSigHom (S T : BSig C B) where
  onBox : {a b : BTy C B} → S.Box a b → T.Box a b

/-- Carry a morphism along a signature map.  Structural: every constructor
    but `box` is untouched, which is why meaning is preserved. -/
def mapM {S T : BSig C B} (h : BSigHom S T) :
    {a b : BTy C B} → BMor S a b → BMor T a b
  | _, _, .box f        => .box (h.onBox f)
  | _, _, .id _         => .id _
  | _, _, .comp f g     => .comp (mapM h f) (mapM h g)
  | _, _, .tens f g     => .tens (mapM h f) (mapM h g)
  | _, _, .swap _ _     => .swap _ _
  | _, _, .assoc _ _ _  => .assoc _ _ _
  | _, _, .assoc' _ _ _ => .assoc' _ _ _
  | _, _, .lunit _      => .lunit _
  | _, _, .lunit' _     => .lunit' _
  | _, _, .runit _      => .runit _
  | _, _, .runit' _     => .runit' _
  | _, _, .eta _        => .eta _
  | _, _, .mu _         => .mu _
  | _, _, .cmap f       => .cmap (mapM h f)
  | _, _, .str _ _      => .str _ _
  | _, _, .copy _       => .copy _
  | _, _, .del _        => .del _
  | _, _, .cmapC k f    => .cmapC k (mapM h f)
  | _, _, .strC k _ _   => .strC k _ _

/-- **Renaming primitives does not change meaning.**  `J` is any
    interpretation of the small signature agreeing with `I ∘ h`. -/
theorem beval_mapM {S T : BSig C B} {M : BFrame C B}
    (I : BInterp T M) (h : BSigHom S T) (J : BInterp S M)
    (hJ : ∀ {x y : BTy C B} (f : S.Box x y), J.box f = I.box (h.onBox f)) :
    ∀ {a b : BTy C B} (f : BMor S a b), beval I (mapM h f) = beval J f := by
  intro a b f
  induction f with
  | box f => exact (hJ f).symm
  | comp f g ihf ihg => funext x; show beval I _ (beval I _ x) = _; rw [ihf, ihg]; rfl
  | tens f g ihf ihg => funext x; show (beval I _ x.1, beval I _ x.2) = _; rw [ihf, ihg]; rfl
  | cmap f ihf => show M.mon.map _ = M.mon.map _; rw [ihf]
  | cmapC k f ihf => funext x; show (x.1, beval I _ x.2) = _; rw [ihf]; rfl
  | _ => rfl

/-! ## The sum of two signatures -/

/-- Both signatures' primitives, at the same interfaces.  One language
    with two vocabularies, rather than two languages. -/
def sumSig (S T : BSig C B) : BSig C B := { Box := fun a b => S.Box a b ⊕ T.Box a b }

@[inherit_doc] infixr:65 " ⊞ " => sumSig

def inlH (S T : BSig C B) : BSigHom S (S ⊞ T) := ⟨fun f => .inl f⟩
def inrH (S T : BSig C B) : BSigHom T (S ⊞ T) := ⟨fun f => .inr f⟩


/-- Two interpretations of the parts are one interpretation of the sum. -/
def pairI {S T : BSig C B} {M : BFrame C B} (I : BInterp S M) (J : BInterp T M) :
    BInterp (S ⊞ T) M where
  box := fun {a b} f => match f with
    | .inl g => I.box g
    | .inr g => J.box g

/-- **Extending a signature is conservative on meaning.**  A program
    written over `S` means, in the extended language, exactly what it meant
    before.  It cannot observe the extension: it has no name for it. -/
theorem embed_meaning {S T : BSig C B} {M : BFrame C B}
    (I : BInterp S M) (J : BInterp T M) {a b : BTy C B} (f : BMor S a b) :
    beval (pairI I J) (mapM (inlH S T) f) = beval I f :=
  beval_mapM (pairI I J) (inlH S T) I (fun _ => rfl) f

theorem embed_meaning_r {S T : BSig C B} {M : BFrame C B}
    (I : BInterp S M) (J : BInterp T M) {a b : BTy C B} (f : BMor T a b) :
    beval (pairI I J) (mapM (inrH S T) f) = beval J f :=
  beval_mapM (pairI I J) (inrH S T) J (fun _ => rfl) f

/-! ## Programs travel too

`mapM` moves morphisms; a language needs its TERMS to move, with
compilation commuting, or "the old programs still work" is a statement
about the output of the compiler and not about programs. -/

def Tm.map {S T : BSig C B} (h : BSigHom S T) :
    {Γ : TCtx C B} → {a : BTy C B} → Tm S Γ a → Tm T Γ a
  | _, _, .var v      => .var v
  | _, _, .star       => .star
  | _, _, .pair s t   => .pair (Tm.map h s) (Tm.map h t)
  | _, _, .fst t      => .fst (Tm.map h t)
  | _, _, .snd t      => .snd (Tm.map h t)
  | _, _, .letIn s t  => .letIn (Tm.map h s) (Tm.map h t)
  | _, _, .ret t      => .ret (Tm.map h t)
  | _, _, .bind s t   => .bind (Tm.map h s) (Tm.map h t)
  | _, _, .prim f t   => .prim (h.onBox f) (Tm.map h t)
  | _, _, .inCtrl s t => .inCtrl (Tm.map h s) (Tm.map h t)

theorem mapM_proj {S T : BSig C B} (h : BSigHom S T) :
    ∀ {Γ : TCtx C B} {a : BTy C B} (v : Var Γ a),
      mapM h (proj v) = (proj v : BMor T (tyOf Γ) a) := by
  intro Γ a v
  induction v with
  | z => rfl
  | s v ih => show BMor.comp _ (BMor.comp _ (mapM h (proj v))) = _; rw [ih]; rfl

/-- **Compilation commutes with extension.**  Moving a program into a
    bigger signature and compiling is compiling and moving. -/
theorem compile_map {S T : BSig C B} (h : BSigHom S T) :
    ∀ {Γ : TCtx C B} {a : BTy C B} (t : Tm S Γ a),
      compile (Tm.map h t) = mapM h (compile t) := by
  intro Γ a t
  induction t with
  | var v => exact (mapM_proj h v).symm
  | star => rfl
  | pair s t ihs iht => show BMor.comp _ (BMor.tens _ _) = _; rw [ihs, iht]; rfl
  | fst t ih => show BMor.comp _ _ = _; rw [ih]; rfl
  | snd t ih => show BMor.comp _ _ = _; rw [ih]; rfl
  | letIn s t ihs iht => show BMor.comp _ (BMor.comp (BMor.tens _ _) _) = _; rw [ihs, iht]; rfl
  | ret t ih => show BMor.comp _ _ = _; rw [ih]; rfl
  | bind s t ihs iht =>
      show BMor.comp _ (BMor.comp (BMor.tens _ _) (BMor.comp _ (BMor.comp (BMor.cmap _) _))) = _
      rw [ihs, iht]; rfl
  | prim f t ih => show BMor.comp _ _ = _; rw [ih]; rfl
  | inCtrl s t ihs iht =>
      show BMor.comp _ (BMor.comp (BMor.tens _ _) (BMor.comp _ (BMor.cmapC _ (BMor.comp _ _)))) = _
      rw [ihs, iht]; rfl

/-- **So an existing program keeps its meaning when an operation is
    added.**  This is the statement "how do we add `tick`" needs: the old
    program, moved into the extended language, computes what it always
    did, in every model of the extension. -/
theorem program_survives_extension {S T : BSig C B} {M : BFrame C B}
    (I : BInterp S M) (J : BInterp T M)
    {Γ : TCtx C B} {a : BTy C B} (t : Tm S Γ a) (γ : Env M Γ) :
    beval (pairI I J) (compile (Tm.map (inlH S T) t)) (envTup γ) = evalTm I t γ := by
  rw [compile_map, embed_meaning]
  exact compile_sound I t γ

/-! ## Rules compose -/

/-- A parametric rule moved along a signature map. -/
def PRule.map {S T : BSig C B} (h : BSigHom S T) (π : PRule S) : PRule T where
  Par     := π.Par
  dom     := π.dom
  cod     := π.cod
  redex   := fun p => mapM h (π.redex p)
  reactum := fun p => mapM h (π.reactum p)

/-- Validity travels with it. -/
theorem PRule.map_valid {S T : BSig C B} {M : BFrame C B}
    (I : BInterp T M) (h : BSigHom S T) (J : BInterp S M)
    (hJ : ∀ {x y : BTy C B} (f : S.Box x y), J.box f = I.box (h.onBox f))
    (π : PRule S) (hv : ∀ p, beval J (π.redex p) = beval J (π.reactum p)) :
    ∀ p, beval I ((π.map h).redex p) = beval I ((π.map h).reactum p) := by
  intro p
  show beval I (mapM h (π.redex p)) = beval I (mapM h (π.reactum p))
  rw [beval_mapM I h J hJ, beval_mapM I h J hJ]
  exact hv p

def RuleSet.union {S : BSig C B} (R R' : RuleSet S) : RuleSet S where
  Rule := fun {_ _} f g => R.Rule f g ∨ R'.Rule f g

/-- **Adding rules only adds reductions.**  A one-way guarantee: it says
    nothing about determinism, and the union may well destroy it. -/
theorem reacts_union_left {S : BSig C B} {R R' : RuleSet S} {act : C → Prop}
    {a b : BTy C B} {f g : BMor S a b} (h : Reacts R act f g) :
    Reacts (R.union R') act f g := by
  induction h with
  | rule hr        => exact .rule (Or.inl hr)
  | compL g _ ih   => exact .compL g ih
  | compR f _ ih   => exact .compR f ih
  | tensL g _ ih   => exact .tensL g ih
  | tensR f _ ih   => exact .tensR f ih
  | cmap _ ih      => exact .cmap ih
  | ctrl k hk _ ih => exact .ctrl k hk ih

theorem reacts_union_right {S : BSig C B} {R R' : RuleSet S} {act : C → Prop}
    {a b : BTy C B} {f g : BMor S a b} (h : Reacts R' act f g) :
    Reacts (R.union R') act f g := by
  induction h with
  | rule hr        => exact .rule (Or.inr hr)
  | compL g _ ih   => exact .compL g ih
  | compR f _ ih   => exact .compR f ih
  | tensL g _ ih   => exact .tensL g ih
  | tensR f _ ih   => exact .tensR f ih
  | cmap _ ih      => exact .cmap ih
  | ctrl k hk _ ih => exact .ctrl k hk ih

theorem union_valid {S : BSig C B} {M : BFrame C B} (I : BInterp S M)
    {R R' : RuleSet S}
    (hR : ∀ {x y : BTy C B} {f g : BMor S x y}, R.Rule f g → beval I f = beval I g)
    (hR' : ∀ {x y : BTy C B} {f g : BMor S x y}, R'.Rule f g → beval I f = beval I g) :
    ∀ {x y : BTy C B} {f g : BMor S x y}, (R.union R').Rule f g → beval I f = beval I g := by
  rintro x y f g (h | h)
  · exact hR h
  · exact hR' h

/-! ## The reductions every monad agrees to

Three of the modal equations, oriented.  They are sound in EVERY
`LaxMonad`, so the plumbing around an effect reduces before any instance
has been chosen.  The effect itself does not reduce, and should not: a
`tick` is irreducible syntax that a model gives meaning to. -/

inductive MonadStep (S : BSig C B) : {a b : BTy C B} → BMor S a b → BMor S a b → Prop where
  | etaMu (a : BTy C B) :
      MonadStep S (.comp (.eta (.circ a)) (.mu a)) (.id (.circ a))
  | cmapEtaMu (a : BTy C B) :
      MonadStep S (.comp (.cmap (.eta a)) (.mu a)) (.id (.circ a))
  | cmapFuse {a b c : BTy C B} (f : BMor S a b) (g : BMor S b c) :
      MonadStep S (.comp (.cmap f) (.cmap g)) (.cmap (.comp f g))
  /-- Binding a PURE computation is just mapping — `◯(f;η) ; μ ⟶ ◯f`.
      The law a compiler wants, and the one that actually fires on a term
      `compile` emits: `x ⇐ e ; ret (g x)` leaves exactly this shape. -/
  | retBind {a b : BTy C B} (f : BMor S a b) :
      MonadStep S (.comp (.cmap (.comp f (.eta b))) (.mu b)) (.cmap f)
  /-- `◯(id) ⟶ id`.  Found by critical-pair analysis, not by design:
      `retBind` at `f := id` and `idL` diverged to `◯(id)` and `id`,
      which are different terms, so the language was terminating and not
      confluent.  See `Locus/Confluence.lean`.  It is `map_id`, so it was
      in `BMEq` all along and had simply never been oriented. -/
  | cmapId (a : BTy C B) : MonadStep S (.cmap (.id a)) (.id (.circ a))

def monadRules (S : BSig C B) : RuleSet S := { Rule := fun {_ _} f g => MonadStep S f g }

/-- **Sound in every instance**, from `mu_eta_l`, `mu_eta_r` and
    `map_comp` — three laws, three rules, no choice of monad. -/
theorem monadValid {S : BSig C B} {M : BFrame C B} (I : BInterp S M) :
    ∀ {a b : BTy C B} {f g : BMor S a b},
      (monadRules S).Rule f g → beval I f = beval I g := by
  rintro a b f g h
  cases h with
  | etaMu a      => exact funext fun t => M.mon.mu_eta_l t
  | cmapEtaMu a  => exact funext fun t => M.mon.mu_eta_r t
  | cmapFuse f g => exact funext fun t => (M.mon.map_comp (beval I f) (beval I g) t).symm
  | cmapId a => exact funext fun t => M.mon.map_id t
  | retBind f =>
      exact funext fun t => by
        show M.mon.mu (M.mon.map (fun x => M.mon.eta (beval I f x)) t) = _
        rw [M.mon.map_comp (beval I f) M.mon.eta t, M.mon.mu_eta_r]; rfl

/-! ## The administrative reductions

A compiled term is not in the shape a hand-written rule expects, and the
first version of this file got the fix WRONG in a way worth recording.

`Locus/Term.lean` compiles a literal to `del Γ ; lit v`, because `star` is
`del` of the context.  The pairing rule wanted a bare `lit`, so the
language reduced in zero steps.  The first fix was an administrative rule
`del ι ; g ⟶ g`, which types only at the EMPTY context — so it worked for
the one top-level example and did nothing inside a binder or a control,
where the context is not `ι`.  Worse, where it did fire it produced a bare
`lit` that no rule then matched: a stuck term.

The right fix was not a rule at all.  `Locus/Data.lean`'s literal is now
`del d ; lit v` at ANY domain, and its rules are written for that shape,
so data computes wherever it sits.  What remains here are the two
identity laws, which are `rfl`-valid and harmless. -/

inductive AdminStep (S : BSig C B) : {a b : BTy C B} → BMor S a b → BMor S a b → Prop where
  | idL {a b : BTy C B} (f : BMor S a b) : AdminStep S (.comp (.id a) f) f
  | idR {a b : BTy C B} (f : BMor S a b) : AdminStep S (.comp f (.id b)) f

def adminRules (S : BSig C B) : RuleSet S := { Rule := fun {_ _} f g => AdminStep S f g }

/-- Sound by computation: `del` at the unit type is the identity on a
    singleton, and the identity is the identity. -/
theorem adminValid {S : BSig C B} {M : BFrame C B} (I : BInterp S M) :
    ∀ {a b : BTy C B} {f g : BMor S a b},
      (adminRules S).Rule f g → beval I f = beval I g := by
  rintro a b f g h
  cases h with
  | idL f => rfl
  | idR f => rfl

/-- And therefore every reaction under them preserves meaning, whatever
    `◯` turns out to be. -/
theorem monad_steps_preserve_meaning {S : BSig C B} {M : BFrame C B}
    (I : BInterp S M) (act : C → Prop) {a b : BTy C B} {f g : BMor S a b}
    (h : Reacts (monadRules S) act f g) :
    beval I f = beval I g :=
  reacts_valid I (monadValid I) h

end Locus
