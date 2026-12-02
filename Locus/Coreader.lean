/-
  locus — the coreader comonad: contexts in the COMONAD.

  Reading `◯` as a context reaches a fork.  `◯`-as-context is proved
  (`ctxFrame`), and it is proved to be non-commutative with a trivial centre
  (`ctx_not_comm`, `centre_trivial`), which contradicts the simultaneity
  bet.  Option (ii) is the escape: the COMONAD carries the context —
  ordered, non-commutative — and the MONAD carries the constraint, which may
  be commutative.  This file mechanises option (ii).

  THE DESIGN, AND WHY IT IS A LAYER.  The comonad wanted is the coreader
  (product) comonad `⊡A = E × A`, with `extract = snd` and
  `duplicate (e,a) = (e,(e,a))`.  That type former is ALREADY in the
  calculus: `bden M (ctrl k a) = M.region k × bden M a`, so a control is a
  coreader carrier and `cmapC k` is its functorial action.  What is missing
  is `extract` and `duplicate`, and — following `Locus/Hyper.lean` — those
  go into the SIGNATURE at one reserved tag `k₀`, not into `BMor`.  Nothing
  in `Core.lean`, `Bigraph.lean` or `BigraphModel.lean` changes.

  THE RESERVED TAG IS NOT NEGOTIABLE.  `Locus/Bigraph.lean` proves a
  place-layer control must be OPAQUE — `dischargeC` shows a control that
  lets links out can be erased, which is why `cmapC` is the only operation
  a control gets.  `extract : ⊡a ⟶ a` IS such an erasure.  So the coreader
  control and a bigraph control cannot be the same control, and the tag has
  to be reserved.  `coreader_not_place` is the other half: adjoining the
  coreader at `k₀` leaves controls at every other tag non-erasable, so the
  place layer survives intact.

  WHAT IS PROVED.

  * `coreader_no_structure` — **the claim option (ii) rests on.** The five
    coreader laws (two counit laws, coassociativity, and the two functor
    laws) hold for an ARBITRARY type `E`: no unit, no multiplication, no
    commutativity, no equations.  Every one is `rfl`, and the declaration
    depends on no axioms.  Naturality of `extract` and `duplicate` is the
    same story one level up: `CMEq.extractNat` and `CMEq.duplicateNat` are
    discharged by `rfl` inside `soundCor`, using nothing about the frame.
  * `writer_forces_monoid` — the contrast, and it is a theorem rather than
    an observation: if the writer `W × −` satisfies the monad laws then `W`
    IS a monoid.  So the structure the comonad does without is exactly the
    structure the monad must have.  The asymmetry option (ii) trades on is
    real.
  * `soundCor` — soundness of the whole layer, comonad laws and interaction
    laws together, in a model extending `BFrame`.
  * `context_unconstrained` — for EVERY type `E`, including `Empty`, the
    layer has a model whose context carrier is `E`.

  AND WHERE THE CLAIM BREAKS, which matters more.  "The comonad needs no
  monoid structure on `E`" is true of the COMONAD and false of the MONOIDAL
  comonad.

  * `laxcor_forces_monoid` — a lax monoidal structure on `⊡ = E × −`,
    stated with the unit and associativity coherences of a monoidal functor,
    determines a monoid on `E`.
  * `laxcorOfMonoid` — and conversely, so the correspondence is not vacuous.
  * `no_lax_on_empty` — `LaxCor Empty → False`.  There is a type carrying
    the comonad and carrying no lax monoidal structure at all, so the lax
    structure is NOT free.

  The lax map `⊡a ⊗ ⊡b ⟶ ⊡(a ⊗ b)` is what merges two contexts, which is
  what putting two context-carrying terms side by side needs.  THAT LAST
  STEP IS AN ARGUMENT, NOT A THEOREM: the three results above are about
  `⊡ = E × −` on `Type`, and no theorem here says the locus calculus must
  have the lax direction.  What IS proved is that if it does, `E` is a
  monoid.  What survives either way — and it is the part option (ii)
  actually needs — is that the forced structure is a MONOID, not a
  commutative one: non-commutative contexts still cost nothing.  The COLAX
  direction `⊡(a ⊗ b) ⟶ ⊡a ⊗ ⊡b` is free, and `cosplit` builds it from
  `copy` and `del`.

  THE INTERACTION, AND IT IS A DESIGN DECISION, NOT TAKEN FROM A SOURCE.
  The target was a monad-comonad interaction law in the sense of
  Katsumata, Rivas and Uustalu ([KRU20]).  That paper was not consulted
  when this was written, and nothing here is reconstructed from it.
  What is built instead is chosen, stated and named as this project's own:

      discharge :  ⊡◯a ⟶ ⊡a

  read as *a context absorbs the constraint accumulated inside it*.  Its
  model datum is a right action `act : E → W → E` of the constraint monoid
  on the context type, with `act e wone = e` and
  `act e (w ⊙ w') = act (act e w) w'` — that is, `⊡` factors through the
  Eilenberg–Moore category of `◯`, i.e. `⊡` is a right `◯`-module.  Whether
  that is an instance of a KRU interaction law, a special case, or a
  different notion is OPEN and unchecked.

  WHAT WAS CONSIDERED AND REFUSED.  `duplicate ; cmapC discharge` versus
  `discharge ; duplicate` — "it does not matter whether the context is
  copied before or after the constraint is discharged".  `dup_run_refuted`
  is a kernel-checked countermodel: it matters.  `duplicate` copies the
  context BEFORE absorption, so the outer copy is the un-updated context.
  `discharge` is therefore NOT a morphism of comonads, and the law is not
  given.

  OPEN, and not asserted anywhere below: any law relating `discharge` to
  `str` or `strC`; whether `CMEq` is complete for anything; whether the
  chosen interaction is a KRU interaction law.

  BUILD: `lake build`.
-/
import Locus.LTS

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

open scoped BTy

/-! ## 1.  The coreader on `Type`, with `E` a bare type

The mathematical core of the claim, stated where nothing can hide: `E` is a
`Type` and has no other argument attached to it. -/

/-- `⊡A = E × A`, the coreader (product) comonad's carrier. -/
abbrev Cor (E A : Type) : Type := E × A

/-- `extract` — the value, with its context forgotten. -/
def cex {E A : Type} : Cor E A → A := fun p => p.2

/-- `duplicate` — the context is handed to the inner layer as well. -/
def cdup {E A : Type} : Cor E A → Cor E (Cor E A) := fun p => (p.1, p)

/-- The functorial action. -/
def cmapE {E A A' : Type} (f : A → A') : Cor E A → Cor E A' := fun p => (p.1, f p.2)

/-- **THE CLAIM OF OPTION (ii), VERIFIED.**  For an arbitrary type `E` —
    carrying no unit, no multiplication, no commutativity and no equations
    whatever — `⊡ = E × −` satisfies every coreader comonad law:

    1. `extract ∘ duplicate = id`
    2. `map extract ∘ duplicate = id`
    3. `duplicate ∘ duplicate = map duplicate ∘ duplicate`
    4. `map id = id`
    5. `map (g ∘ f) = map g ∘ map f`

    Each holds by `rfl`.  Putting the non-commutative contexts in the
    comonad costs nothing AT THE LEVEL OF THE COMONAD LAWS; §4 below is
    where that stops being the whole story. -/
theorem coreader_no_structure (E : Type) :
    (∀ A : Type, cex ∘ cdup = (id : Cor E A → Cor E A))
  ∧ (∀ A : Type, cmapE cex ∘ cdup = (id : Cor E A → Cor E A))
  ∧ (∀ A : Type, cdup ∘ (cdup : Cor E A → Cor E (Cor E A))
                   = cmapE cdup ∘ cdup)
  ∧ (∀ A : Type, cmapE (id : A → A) = (id : Cor E A → Cor E A))
  ∧ (∀ (A A' A'' : Type) (f : A → A') (g : A' → A''),
        cmapE (E := E) (g ∘ f) = cmapE g ∘ cmapE f) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl⟩

/-! ### The contrast: the monad side is not free

`BFrame` demands `wid_l`, `wid_r` and `wassoc` of `W`, and that demand is
not an artefact of how the frame is written.  It is forced. -/

/-- The writer's unit. -/
def weta {W A : Type} (wone : W) : A → W × A := fun a => (wone, a)

/-- The writer's multiplication. -/
def wjoin {W A : Type} (wmul : W → W → W) : W × (W × A) → W × A :=
  fun p => (wmul p.1 p.2.1, p.2.2)

/-- **The monad side IS constrained.**  If the writer `W × −` satisfies the
    three monad laws, then `W` is a monoid.  Read beside
    `coreader_no_structure`: the comonad asks nothing of its carrier and the
    monad asks for everything, which is precisely the asymmetry option (ii)
    trades on. -/
theorem writer_forces_monoid (W : Type) (wone : W) (wmul : W → W → W)
    (hL : ∀ A : Type, (wjoin wmul ∘ weta wone : W × A → W × A) = id)
    (hR : ∀ A : Type, (wjoin wmul ∘ cmapE (weta wone) : W × A → W × A) = id)
    (hA : ∀ A : Type,
        (wjoin wmul ∘ wjoin wmul : W × (W × (W × A)) → W × A)
          = wjoin wmul ∘ cmapE (wjoin wmul)) :
    (∀ w, wmul wone w = w) ∧ (∀ w, wmul w wone = w)
      ∧ (∀ u v w, wmul (wmul u v) w = wmul u (wmul v w)) := by
  refine ⟨fun w => ?_, fun w => ?_, fun u v w => ?_⟩
  · exact congrArg Prod.fst (congrFun (hL PUnit) (w, PUnit.unit))
  · exact congrArg Prod.fst (congrFun (hR PUnit) (w, PUnit.unit))
  · exact congrArg Prod.fst (congrFun (hA PUnit) (u, (v, (w, PUnit.unit))))

/-! ## 2.  The layer: `extract` and `duplicate` adjoined at a reserved tag

Exactly `Locus/Hyper.lean`'s pattern.  The generators go into the signature,
so `BTy`, `BMor`, `BMEq`, `BFrame`, `bden` and `beval` are used unchanged and
nothing upstream moves. -/

variable {C B : Type}

/-- The coreader generators, adjoined to a signature at the reserved tag
    `k₀`.  `coex` is `extract`, `codup` is `duplicate`, `corun` is the
    interaction of §5. -/
inductive CorBox (k₀ : C) (S : BSig C B) : BTy C B → BTy C B → Type where
  | coex  (a : BTy C B) : CorBox k₀ S (.ctrl k₀ a) a
  | codup (a : BTy C B) : CorBox k₀ S (.ctrl k₀ a) (.ctrl k₀ (.ctrl k₀ a))
  | corun (a : BTy C B) : CorBox k₀ S (.ctrl k₀ (.circ a)) (.ctrl k₀ a)
  | prim  {a b : BTy C B} : S.Box a b → CorBox k₀ S a b

def corSig (k₀ : C) (S : BSig C B) : BSig C B := { Box := CorBox k₀ S }

variable {S : BSig C B}

/-- `extract : ⊡a ⟶ a`. -/
def cextract (k₀ : C) (a : BTy C B) : BMor (corSig k₀ S) (.ctrl k₀ a) a :=
  .box (CorBox.coex a)

/-- `duplicate : ⊡a ⟶ ⊡⊡a`. -/
def cduplicate (k₀ : C) (a : BTy C B) :
    BMor (corSig k₀ S) (.ctrl k₀ a) (.ctrl k₀ (.ctrl k₀ a)) :=
  .box (CorBox.codup a)

/-- `discharge : ⊡◯a ⟶ ⊡a` — the interaction, §5. -/
def cdischarge (k₀ : C) (a : BTy C B) :
    BMor (corSig k₀ S) (.ctrl k₀ (.circ a)) (.ctrl k₀ a) :=
  .box (CorBox.corun a)

/-- The equational theory of the layer: every law of `BMEq`, plus the
    coreader comonad laws, plus the three interaction laws.

    `cmapC`'s functoriality and congruence are NOT restated: `BMEq` already
    has `cmapCId`, `cmapCComp` and `congCmapC`, and they are the comonad's
    functorial action because `bden (ctrl k a) = region k × bden a`. -/
inductive CMEq {C B : Type} {k₀ : C} {S : BSig C B} :
    {a b : BTy C B} → BMor (corSig k₀ S) a b → BMor (corSig k₀ S) a b → Prop where
  | ofBMEq {a b} {f g : BMor (corSig k₀ S) a b} : BMEq f g → CMEq f g
  /- the coreader comonad -/
  | counitL (a) :
      CMEq (BMor.comp (cduplicate k₀ a) (cextract k₀ (.ctrl k₀ a)))
           (BMor.id (.ctrl k₀ a))
  | counitR (a) :
      CMEq (BMor.comp (cduplicate k₀ a) (BMor.cmapC k₀ (cextract k₀ a)))
           (BMor.id (.ctrl k₀ a))
  | coassoc (a) :
      CMEq (BMor.comp (cduplicate k₀ a) (cduplicate k₀ (.ctrl k₀ a)))
           (BMor.comp (cduplicate k₀ a) (BMor.cmapC k₀ (cduplicate k₀ a)))
  | extractNat {a b} (f : BMor (corSig k₀ S) a b) :
      CMEq (BMor.comp (BMor.cmapC k₀ f) (cextract k₀ b))
           (BMor.comp (cextract k₀ a) f)
  | duplicateNat {a b} (f : BMor (corSig k₀ S) a b) :
      CMEq (BMor.comp (BMor.cmapC k₀ f) (cduplicate k₀ b))
           (BMor.comp (cduplicate k₀ a) (BMor.cmapC k₀ (BMor.cmapC k₀ f)))
  /- the interaction: a context absorbs the constraint inside it -/
  | runEta (a) :
      CMEq (BMor.comp (BMor.cmapC k₀ (BMor.eta a)) (cdischarge k₀ a))
           (BMor.id (.ctrl k₀ a))
  | runMu (a) :
      CMEq (BMor.comp (BMor.cmapC k₀ (BMor.mu a)) (cdischarge k₀ a))
           (BMor.comp (cdischarge k₀ (.circ a)) (cdischarge k₀ a))
  | runNat {a b} (f : BMor (corSig k₀ S) a b) :
      CMEq (BMor.comp (BMor.cmapC k₀ (BMor.cmap f)) (cdischarge k₀ b))
           (BMor.comp (cdischarge k₀ a) (BMor.cmapC k₀ f))
  /- congruence -/
  | refl {a b} (f : BMor (corSig k₀ S) a b) : CMEq f f
  | symm {a b} {f g : BMor (corSig k₀ S) a b} : CMEq f g → CMEq g f
  | trans {a b} {f g h : BMor (corSig k₀ S) a b} : CMEq f g → CMEq g h → CMEq f h
  | congComp {a b c} {f f' : BMor (corSig k₀ S) a b} {g g' : BMor (corSig k₀ S) b c} :
      CMEq f f' → CMEq g g' → CMEq (BMor.comp f g) (BMor.comp f' g')
  | congTens {a b c d} {f f' : BMor (corSig k₀ S) a b} {g g' : BMor (corSig k₀ S) c d} :
      CMEq f f' → CMEq g g' → CMEq (BMor.tens f g) (BMor.tens f' g')
  | congCmap {a b} {f f' : BMor (corSig k₀ S) a b} :
      CMEq f f' → CMEq (BMor.cmap f) (BMor.cmap f')
  | congCmapC (k) {a b} {f f' : BMor (corSig k₀ S) a b} :
      CMEq f f' → CMEq (BMor.cmapC k f) (BMor.cmapC k f')

/-! ## 3.  The model

A `BFrame` already carries everything the comonad needs — `region k₀` is the
context type, and it is an arbitrary `Type` with no fields constraining it.
The only NEW datum is the one the interaction needs: a right action of the
constraint monoid on the context type. -/

/-- A frame for the coreader layer: the data of a writer frame, plus a
    right action of the constraint monoid `W` on the context type.

    The action laws are the only equations in this structure, and they
    belong to the INTERACTION (`corun`), not to the comonad.  §4's
    `anyContext` takes the trivial action and so needs nothing of `E`. -/
structure CorFrame (C B : Type) (k₀ : C) where
  base    : B → Type
  region  : C → Type
  W       : Type
  wone    : W
  wmul    : W → W → W
  wid_l   : ∀ w, wmul wone w = w
  wid_r   : ∀ w, wmul w wone = w
  wassoc  : ∀ u v w, wmul (wmul u v) w = wmul u (wmul v w)
  act     : region k₀ → W → region k₀
  act_one : ∀ e, act e wone = e
  act_mul : ∀ e w w', act e (wmul w w') = act (act e w) w'

/-- The underlying `BFrame`.  The coreader layer reads a constraint OFF a
    `◯`, so it is specific to the writer reading of `◯` and says so: the
    monoid is a field of `CorFrame`, and the frame is the writer on it.
    Generalising this to an arbitrary `LaxMonad` would need `corun` to be
    an algebra for that monad on the context type, which is a larger
    question and not settled here. -/
def CorFrame.frame {k₀ : C} (D : CorFrame C B k₀) : BFrame C B :=
  writerFrame D.base D.region D.W D.wone D.wmul D.wid_l D.wid_r D.wassoc

/-- The interpretation of the three new generators.  `coex` is `snd`,
    `codup` is the diagonal on the context, `corun` absorbs the constraint
    into the context by the action. -/
def corInterp {k₀ : C} (D : CorFrame C B k₀) (I : BInterp S D.frame) :
    BInterp (corSig k₀ S) D.frame where
  box := fun {a b} f => match a, b, f with
    | _, _, .coex _  => fun p => p.2
    | _, _, .codup _ => fun p => (p.1, p)
    | _, _, .corun _ => fun p => (D.act p.1 p.2.1, p.2.2)
    | _, _, .prim p  => I.box p

/-- **Soundness of the coreader layer.**  Every `CMEq` constructor holds in
    the model: the `BMEq` fragment by `soundB`, the five comonad laws by
    `rfl` (they use nothing about the frame), and the three interaction laws
    by the two action laws and nothing else. -/
theorem soundCor {k₀ : C} (D : CorFrame C B k₀) (I : BInterp S D.frame)
    {a b : BTy C B} {f g : BMor (corSig k₀ S) a b} (h : CMEq f g) :
    beval (corInterp D I) f = beval (corInterp D I) g := by
  induction h with
  | ofBMEq h'            => exact soundB (corInterp D I) h'
  | counitL _            => rfl
  | counitR _            => rfl
  | coassoc _            => rfl
  | extractNat _         => rfl
  | duplicateNat _       => rfl
  | runEta _             =>
      funext x
      show (D.act x.1 D.wone, x.2) = x
      exact congrArg (fun e => (e, x.2)) (D.act_one x.1)
  | runMu _              =>
      funext x
      show (D.act x.1 (D.wmul x.2.1 x.2.2.1), x.2.2.2)
         = (D.act (D.act x.1 x.2.1) x.2.2.1, x.2.2.2)
      exact congrArg (fun e => (e, x.2.2.2)) (D.act_mul x.1 x.2.1 x.2.2.1)
  | runNat _             => rfl
  | refl _               => rfl
  | symm _ ih            => exact ih.symm
  | trans _ _ ih1 ih2    => exact ih1.trans ih2
  | congComp _ _ ih1 ih2 => funext x; show _ = _; simp only [beval, ih1, ih2]; try rfl
  | congTens _ _ ih1 ih2 => funext x; show _ = _; simp only [beval, ih1, ih2]; try rfl
  | congCmap _ ih        => funext x; show _ = _; simp only [beval, ih]; try rfl
  | congCmapC _ _ ih     => funext x; show _ = _; simp only [beval, ih]; try rfl

/-! ## 4.  The context type is unconstrained — and where that stops

First the positive half, in the syntax rather than on `Type`. -/

/-- Every control made to carry `E`, with the trivial monoid and the
    trivial action.  `E` is an arbitrary type. -/
def anyContext (bs : B → Type) (k₀ : C) (E : Type) : CorFrame C B k₀ where
  base    := bs
  region  := fun _ => E
  W       := PUnit
  wone    := PUnit.unit
  wmul    := fun _ _ => PUnit.unit
  wid_l   := fun _ => rfl
  wid_r   := fun _ => rfl
  wassoc  := fun _ _ _ => rfl
  act     := fun e _ => e
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl

/-- **Nothing is required of the context type.**  For every type `E` — for
    `Empty` as much as for a monoid — the coreader layer has a model whose
    context carrier is `E`, and `soundCor` holds of it. -/
theorem context_unconstrained (bs : B → Type) (k₀ : C) (E : Type) :
    ∃ D : CorFrame C B k₀, D.region k₀ = E :=
  ⟨anyContext bs k₀ E, rfl⟩

/-! ### And here is where it stops

A comonad on a monoidal category is not usable unless it relates to `⊗`.
Two directions, and they behave differently.

The COLAX direction `⊡(a ⊗ b) ⟶ ⊡a ⊗ ⊡b` is free: the context is copied,
and a copy-discard category has copying.  `cosplit` builds it. -/

/-- **Colax monoidality is free.**  `⊡(a ⊗ b) ⟶ ⊡a ⊗ ⊡b` built from `copy`
    and `del`, asking nothing of the context type. -/
def cosplit (k₀ : C) (a b : BTy C B) :
    BMor (corSig k₀ S) (.ctrl k₀ (a ⊗ᵦ b)) (.ctrl k₀ a ⊗ᵦ .ctrl k₀ b) :=
  .comp (.copy (.ctrl k₀ (a ⊗ᵦ b)))
    (.tens (.cmapC k₀ (.comp (.tens (.id a) (.del b)) (.runit a)))
           (.cmapC k₀ (.comp (.tens (.del a) (.id b)) (.lunit b))))

theorem cosplit_den {k₀ : C} (D : CorFrame C B k₀) (I : BInterp S D.frame)
    (a b : BTy C B) :
    beval (corInterp D I) (cosplit k₀ a b)
      = fun p => ((p.1, p.2.1), (p.1, p.2.2)) := rfl

/-! The LAX direction `⊡a ⊗ ⊡b ⟶ ⊡(a ⊗ b)` is the one that MERGES two
contexts.  That a term built from two context-carrying parts needs it is an
argument and is not proved anywhere below; what is proved is what having it
costs.  A map of that type IS definable — `laxFst` — but definable is not
coherent: `laxFst` keeps the left context and drops the right, and an
operation that is a first projection has a unit only on a subsingleton.

`LaxCor` states what a coherent choice would have to be, and
`laxcor_forces_monoid` computes what it costs. -/

/-- A definable map `⊡a ⊗ ⊡b ⟶ ⊡(a ⊗ b)`: extract the right value, carry
    it into the left node by `strC`, and keep the LEFT context. -/
def laxFst (k₀ : C) (a b : BTy C B) :
    BMor (corSig k₀ S) (.ctrl k₀ a ⊗ᵦ .ctrl k₀ b) (.ctrl k₀ (a ⊗ᵦ b)) :=
  .comp (.tens (.id (.ctrl k₀ a)) (cextract k₀ b))
    (.comp (.swap (.ctrl k₀ a) b)
      (.comp (.strC k₀ b a) (.cmapC k₀ (.swap b a))))

theorem laxFst_den {k₀ : C} (D : CorFrame C B k₀) (I : BInterp S D.frame)
    (a b : BTy C B) :
    beval (corInterp D I) (laxFst k₀ a b)
      = fun p => (p.1.1, (p.1.2, p.2.2)) := rfl

/-- The operation `laxFst` induces on contexts is the first projection, and
    a first projection is unital only on a subsingleton.  So `laxFst` is not
    a coherent lax monoidal structure unless the context type has at most
    one element. -/
theorem fst_unital_forces_subsingleton (E : Type) (m0 : E)
    (hl : ∀ e : E, (fun (x : E) (_ : E) => x) m0 e = e) (e e' : E) : e = e' :=
  (hl e).symm.trans (hl e')

/-- A lax monoidal structure on `⊡ = E × −`, over `Type` with `×` and
    `Unit`: the two structure maps, naturality, and the three coherences of
    a monoidal functor written out at the concrete unitors and associator.

    This is the ordinary definition specialised, not a design decision. -/
structure LaxCor (E : Type) where
  unit  : Unit → E × Unit
  pair  : {A B : Type} → (E × A) × (E × B) → E × (A × B)
  nat   : ∀ {A A' B B' : Type} (f : A → A') (g : B → B') (p : (E × A) × (E × B)),
            cmapE (fun q : A × B => (f q.1, g q.2)) (pair p)
              = pair (cmapE f p.1, cmapE g p.2)
  lunit : ∀ {A : Type} (x : E × A),
            cmapE (fun q : Unit × A => q.2) (pair (unit Unit.unit, x)) = x
  runit : ∀ {A : Type} (x : E × A),
            cmapE (fun q : A × Unit => q.1) (pair (x, unit Unit.unit)) = x
  assoc : ∀ {A B' C' : Type} (x : E × A) (y : E × B') (z : E × C'),
            cmapE (fun t : (A × B') × C' => (t.1.1, (t.1.2, t.2)))
                  (pair (pair (x, y), z))
              = pair (x, pair (y, z))

/-- The unit element a lax structure names. -/
def LaxCor.one {E : Type} (L : LaxCor E) : E := (L.unit Unit.unit).1

/-- The binary operation a lax structure names. -/
def LaxCor.mul {E : Type} (L : LaxCor E) (e e' : E) : E :=
  (L.pair ((e, Unit.unit), (e', Unit.unit))).1

/-- Naturality pins `pair` down: it merges the contexts and pairs the
    values, and the merge is `mul`. -/
theorem LaxCor.pair_eq {E : Type} (L : LaxCor E) {A B' : Type}
    (e : E) (a : A) (e' : E) (b : B') :
    L.pair ((e, a), (e', b)) = (L.mul e e', (a, b)) :=
  (L.nat (fun _ : Unit => a) (fun _ : Unit => b)
     ((e, Unit.unit), (e', Unit.unit))).symm

theorem LaxCor.one_mul {E : Type} (L : LaxCor E) (e : E) : L.mul L.one e = e :=
  congrArg Prod.fst (L.lunit (A := Unit) (e, Unit.unit))

theorem LaxCor.mul_one {E : Type} (L : LaxCor E) (e : E) : L.mul e L.one = e :=
  congrArg Prod.fst (L.runit (A := Unit) (e, Unit.unit))

theorem LaxCor.mul_assoc {E : Type} (L : LaxCor E) (u v w : E) :
    L.mul (L.mul u v) w = L.mul u (L.mul v w) := by
  have h := L.assoc (u, Unit.unit) (v, Unit.unit) (w, Unit.unit)
  rw [L.pair_eq u Unit.unit v Unit.unit, L.pair_eq v Unit.unit w Unit.unit,
      L.pair_eq (L.mul u v) (Unit.unit, Unit.unit) w Unit.unit,
      L.pair_eq u Unit.unit (L.mul v w) (Unit.unit, Unit.unit)] at h
  have h2 := congrArg Prod.fst h
  exact h2

/-- **The cost of monoidality, and it is exactly the monoid.**  A lax
    monoidal structure on the coreader determines a monoid on the context
    type.  So "the comonad needs no monoid structure on `E`" holds of the
    comonad and fails of the monoidal comonad — and the monoidal comonad is
    what a calculus with `⊗` uses.

    What it does NOT force is commutativity, which is the half option (ii)
    actually needs: non-commutative contexts remain free. -/
theorem laxcor_forces_monoid (E : Type) (L : LaxCor E) :
    (∀ e, L.mul L.one e = e) ∧ (∀ e, L.mul e L.one = e)
      ∧ (∀ u v w, L.mul (L.mul u v) w = L.mul u (L.mul v w)) :=
  ⟨L.one_mul, L.mul_one, L.mul_assoc⟩

/-- And conversely, so the correspondence is not vacuous: every monoid gives
    a lax monoidal coreader. -/
def laxcorOfMonoid (E : Type) (one : E) (mul : E → E → E)
    (hl : ∀ e, mul one e = e) (hr : ∀ e, mul e one = e)
    (ha : ∀ u v w, mul (mul u v) w = mul u (mul v w)) : LaxCor E where
  unit  := fun _ => (one, Unit.unit)
  pair  := fun p => (mul p.1.1 p.2.1, (p.1.2, p.2.2))
  nat   := fun _ _ _ => rfl
  lunit := fun x => by show (mul one x.1, x.2) = x; rw [hl]
  runit := fun x => by show (mul x.1 one, x.2) = x; rw [hr]
  assoc := fun x y z => by
    show (mul (mul x.1 y.1) z.1, (x.2, (y.2, z.2)))
       = (mul x.1 (mul y.1 z.1), (x.2, (y.2, z.2)))
    rw [ha]

/-- **The lax structure is not free.**  `Empty` carries the coreader comonad
    — `coreader_no_structure` is stated for every type — and carries no lax
    monoidal structure at all, because a lax structure names a unit and
    `Empty` has no element.  A kernel-checked one-line refutation of "it
    costs nothing", once monoidality is in scope. -/
theorem no_lax_on_empty : LaxCor Empty → False :=
  fun L => (L.unit PUnit.unit).1.elim

/-! ## 5.  The interaction, and it is this project's own design

DESIGN DECISION, not taken from a source.  The target was an interaction
law of Katsumata, Rivas and Uustalu ([KRU20]).  That paper was not
consulted when this was written, and nothing here is reconstructed from
it.  What follows is chosen for this calculus and labelled as such.

The map is `discharge : ⊡◯a ⟶ ⊡a`, read as *the context absorbs the
constraint accumulated inside it*.  Its model datum is a right action of the
constraint monoid on the context type; its laws (`runEta`, `runMu`,
`runNat`) say that discharging the empty constraint is a no-op, that
discharging a composite is discharging in order, and that discharge does not
look at the value.  Equivalently: `⊡` is a right `◯`-module.

It is NOT a KRU interaction law: their shape is a PAIRING,
`psi : T X * D Y -> X * Y`, not a composite `D . T ==> D`.  Checked against
secondary descriptions of [KRU20], not the paper itself.  `discharge` is a module
structure, which is a different notion.

The canonical instance is the regular action, and it is the one this project
already has: contexts are the constraint monoid (`ctxFrame`), and the action
of a constraint on a context is context composition. -/

/-- **The context monoid acting on itself.**  `Endo S a₀ b₀` is both the
    constraint monoid (as in `ctxFrame`) and the context type, and the
    action is `endoComp`: discharging a constraint EXTENDS the ambient
    context.  The action laws are `endoComp_id_r` and `endoComp_assoc`. -/
def ctxCorFrame (k₀ : C) (S : BSig C B) (a₀ b₀ : BTy C B) : CorFrame C B k₀ where
  base    := fun _ => PUnit
  region  := fun _ => Endo S a₀ b₀
  W       := Endo S a₀ b₀
  wone    := Ctx.hole
  wmul    := endoComp
  wid_l   := endoComp_id_l
  wid_r   := endoComp_id_r
  wassoc  := endoComp_assoc
  act     := endoComp
  act_one := endoComp_id_r
  act_mul := fun e w w' => (endoComp_assoc e w w').symm

/-- **The order of discharge is observable.**  The action is context
    composition, and contexts do not commute (`ctx_not_comm`), so
    discharging `w` then `w'` is not discharging `w'` then `w`.  That is the
    non-commutativity of `◯`-as-context (`ctx_not_comm`), now sitting in the
    comonad's action rather than in the monad. -/
theorem discharge_not_comm (T : BTy C B) (f g : BMor S T T) :
    endoComp (Ctx.precomp f (Ctx.hole (S := S) (a := T) (b := T)))
             (Ctx.postcomp g Ctx.hole)
      ≠ endoComp (Ctx.postcomp g (Ctx.hole (S := S) (a := T) (b := T)))
                 (Ctx.precomp f Ctx.hole) :=
  ctx_not_comm T f g

/-! ### The law that was considered and REFUSED

"It does not matter whether the context is copied before or after the
constraint is discharged" — that is, `duplicate ; cmapC discharge` versus
`discharge ; duplicate`.  It matters.  `duplicate` copies the context BEFORE
absorption, so the outer copy is the OLD context while the inner one has
been updated.  `discharge` is therefore not a morphism of comonads, and no
such law is in `CMEq`.

The countermodel is concrete: contexts and constraints both `Bool`, monoid
`(false, ||)`, action the regular one. -/

/-- Contexts and constraints both `Bool`, with the `or` monoid and its
    regular action. -/
def boolCorFrame : CorFrame Unit Unit () where
  base    := fun _ => PUnit
  region  := fun _ => Bool
  W       := Bool
  wone    := false
  wmul    := or
  wid_l   := by decide
  wid_r   := by decide
  wassoc  := by decide
  act     := or
  act_one := by decide
  act_mul := by decide

/-- The empty signature interpreted in it. -/
def boolBInterp : BInterp (emptyBSig Unit Unit) boolCorFrame.frame where
  box := fun f => f.elim

/-- **REFUTED: `discharge` does not commute with `duplicate`.**  At the
    context `false` and the constraint `true`, copying first leaves the
    outer context `false` while discharging first makes it `true`.  A
    kernel-checked countermodel, so the law is not merely unproved. -/
theorem dup_run_refuted :
    beval (corInterp boolCorFrame boolBInterp)
        (BMor.comp (cduplicate () (BTy.circ BTy.unit))
                   (BMor.cmapC () (cdischarge () BTy.unit)))
        (false, (true, PUnit.unit))
      ≠ beval (corInterp boolCorFrame boolBInterp)
        (BMor.comp (cdischarge () BTy.unit) (cduplicate () BTy.unit))
        (false, (true, PUnit.unit)) := by
  intro h
  exact Bool.noConfusion (congrArg Prod.fst h : (false : Bool) = true)

/-- **…and therefore the law is not derivable.**  Soundness carries the
    countermodel back to the theory: `CMEq` does not prove `discharge`
    commutes with `duplicate`, and no strengthening of the action laws will
    make it, because `boolCorFrame` satisfies them. -/
theorem dup_run_not_derivable :
    ¬ CMEq (S := emptyBSig Unit Unit)
           (BMor.comp (cduplicate () (BTy.circ BTy.unit))
                              (BMor.cmapC () (cdischarge () BTy.unit)))
           (BMor.comp (cdischarge () BTy.unit) (cduplicate () BTy.unit)) :=
  fun h => dup_run_refuted
    (congrFun (soundCor boolCorFrame boolBInterp h) (false, (true, PUnit.unit)))

/-! ## 6.  The reserved tag, and why the place layer survives

`Locus/Bigraph.lean` proves that a control which lets anything out can be
erased (`dischargeC`), and that a control admitting links only INWARD cannot
(`no_discharge_without_costrength`).  `extract : ⊡a ⟶ a` is an erasure.  So
the coreader tag `k₀` is erasable BY DESIGN — that is what `extract` means —
and it therefore cannot also be a place-layer control.

What has to be checked is that reserving one tag does not erase the others.
It does not. -/

/-- What a control at tag `k` does to a denotation: at the reserved tag
    `true` it is transparent (its context is a point, so `⊡A ≅ A`), at every
    other tag it is a point. -/
def sepCtrl : Bool → Type → Type
  | true,  X => X
  | false, _ => PUnit

/-- A denotation separating the reserved tag from the rest.  A base type is
    empty, so a term into one is a refutation. -/
def sepDen : BTy Bool Unit → Type
  | .base _     => Empty
  | .unit       => PUnit
  | .tensor a b => sepDen a × sepDen b
  | .circ a     => sepDen a
  | .ctrl k a   => sepCtrl k (sepDen a)

def sepCmap {X Y : Type} : (k : Bool) → (X → Y) → (sepCtrl k X → sepCtrl k Y)
  | true,  f => f
  | false, _ => fun _ => PUnit.unit

def sepStr {X Y : Type} : (k : Bool) → (X × sepCtrl k Y → sepCtrl k (X × Y))
  | true  => fun p => p
  | false => fun _ => PUnit.unit

def sepEval : {a b : BTy Bool Unit} →
    BMor (corSig true (emptyBSig Bool Unit)) a b → (sepDen a → sepDen b)
  | _, _, .box f        => match f with
      | .coex _  => fun x => x
      | .codup _ => fun x => x
      | .corun _ => fun x => x
      | .prim p  => p.elim
  | _, _, .id _         => fun x => x
  | _, _, .comp f g     => fun x => sepEval g (sepEval f x)
  | _, _, .tens f g     => fun p => (sepEval f p.1, sepEval g p.2)
  | _, _, .swap _ _     => fun p => (p.2, p.1)
  | _, _, .assoc _ _ _  => fun p => (p.1.1, (p.1.2, p.2))
  | _, _, .assoc' _ _ _ => fun p => ((p.1, p.2.1), p.2.2)
  | _, _, .lunit _      => fun p => p.2
  | _, _, .lunit' _     => fun x => (PUnit.unit, x)
  | _, _, .runit _      => fun p => p.1
  | _, _, .runit' _     => fun x => (x, PUnit.unit)
  | _, _, .eta _        => fun x => x
  | _, _, .mu _         => fun x => x
  | _, _, @BMor.cmap _ _ _ a' b' f => fun x => sepEval (a := a') (b := b') f x
  | _, _, .str _ _      => fun p => p
  | _, _, .copy _       => fun x => (x, x)
  | _, _, .del _        => fun _ => PUnit.unit
  | _, _, .cmapC k f    => sepCmap k (sepEval f)
  | _, _, .strC k _ _   => sepStr k

/-- **The coreader does not collapse the place layer.**  With `extract` and
    `duplicate` adjoined at the reserved tag `true`, a control at any other
    tag is still not erasable: there is no term `ctrl false a ⟶ a`.  So the
    two disciplines coexist, provided the tags are kept apart. -/
theorem coreader_not_place :
    BMor (corSig true (emptyBSig Bool Unit)) (.ctrl false (.base ())) (.base ()) → False :=
  fun f => (sepEval f PUnit.unit).elim

/-- And at the reserved tag it IS erasable, which is not a defect but the
    definition of `extract`.  Stated so the asymmetry is on the record. -/
def coreader_discharges (k₀ : C) (a : BTy C B) :
    BMor (corSig k₀ S) (.ctrl k₀ a) a := cextract k₀ a

end Locus
