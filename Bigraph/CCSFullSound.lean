/-
  **The widened CCS check, soundness**: every reduction of CCS with
  choice, restriction and replicated prefixes is a reaction of its
  encoding (stage 1: no restriction inside a replicated body).

  THE RULES.  For each channel name `a` and each polarity, three
  parametric rules, Milner's TR-614 §11 rule for sums and two of our own
  for replication, which TR-614 does not treat:

      alt(snd_a d₀ | d₁) | alt(rcv_a d₂ | d₃)  ⊿  d₀ | d₂
      rsnd_a d₀ | alt(rcv_a d₁ | d₂)          ⊿  rsnd_a d₀ | d₀ | d₁
      rsnd_a d₀ | rrcv_a d₁                   ⊿  rsnd_a d₀ | rrcv_a d₁ | d₀ | d₁

  (and the same with `snd` and `rcv` exchanged).  The second and third
  copy a parameter region: the replicated body.

  WHERE THE PRIVATE NAMES GO.  A parameter has no used edge (the first form
  of Def 12.1 in `Bigraph/React.lean`, after TR-580's discrete
  parameters), but the continuations of a communication may hold
  restrictions.  Their edges are opened into fresh names, and the active
  context closes them again (`closeCtx`): the discrete normal form of
  TR-580 Prop 9.16, in the one place it is needed.  A region the rule
  discards leaves its closed names behind as idle edges, which the
  abstract bigraph forgets (`mk_eq_of_embed`).

  Copying a region with a private name would give both copies the same
  edge; that is why stage 1 forbids restriction inside a replicated body,
  and it is where `WF` is used.
-/
import Bigraph.CCSFull

set_option autoImplicit false

namespace Bigraph.CCSFull

open Bigraph Bg
open Bigraph.Shapes hiding Chan
open Locus.CCSFull (Chan Act Proc Sum SC SCS Red InSum co NamesIn)

/-! ## Opening edges into names -/

namespace Ref

variable {E F : Type}

/-- The name a channel denotes, under `ρ`. -/
def _root_.Locus.CCSFull.Chan.name (ρ : Nat → Nat) : Chan → Nat
  | .free n => n
  | .bound i => ρ i

theorem _root_.Locus.CCSFull.Chan.toS_name (ρ : Nat → Nat) : ∀ c : Chan, c.toS.name ρ = c.name ρ
  | .free _ => rfl
  | .bound _ => rfl

end Ref

/-! ## The rules -/

def preCtl : Bool → Ctl
  | true => .snd
  | false => .rcv

def repCtl : Bool → Ctl
  | true => .rsnd
  | false => .rrcv

/-- The polarity of a prefix: `true` for a send. -/
def isSnd : Act → Bool
  | .snd _ => true
  | .rcv _ => false

theorem ctl_pre (α : Act) : (Lab.pre α).ctl = preCtl (isSnd α) := by cases α <;> rfl

theorem ctl_rep (α : Act) : (Lab.rep α).ctl = repCtl (isSnd α) := by cases α <;> rfl

theorem isSnd_co (α : Act) : isSnd (co α) = !isSnd α := by cases α <;> rfl

/-- The nodes of the redex for two sums. -/
inductive SSNode where
  | alt₁
  | pre₁
  | alt₂
  | pre₂
deriving DecidableEq

def SSNode.fin : Finite SSNode where
  elems := [.alt₁, .pre₁, .alt₂, .pre₂]
  complete := by intro v; cases v <;> simp
  nodup := by decide
  decEq := inferInstance

/-- `alt(α_a d₀ | d₁) | alt(ᾱ_a d₂ | d₃)`, `α` a send when `b`. -/
def ssRedex (b : Bool) : SShape sig 4 where
  V := SSNode
  finV := SSNode.fin
  ctl := fun
    | .alt₁ => .alt
    | .pre₁ => preCtl b
    | .alt₂ => .alt
    | .pre₂ => preCtl (!b)
  up := fun
    | .pre₁ => some .alt₁
    | .pre₂ => some .alt₂
    | _ => none
  depth := fun
    | .pre₁ => 1
    | .pre₂ => 1
    | _ => 0
  up_depth := by
    intro v u h
    cases v <;> cases h <;> decide
  bound := 2
  depth_lt := by intro v; cases v <;> decide
  site := fun s => match s.val with
    | 0 => some .pre₁
    | 1 => some .alt₁
    | 2 => some .pre₂
    | _ => some .alt₂

/-- `d₀ | d₂`: no nodes, two sites. -/
def ssReactum : SShape sig 2 where
  V := Empty
  finV := PlaceGraph.emptyFin
  ctl := fun v => v.elim
  up := fun v => v.elim
  depth := fun v => v.elim
  up_depth := fun {v} => v.elim
  bound := 0
  depth_lt := fun v => v.elim
  site := fun _ => none

/-- The nodes of the redex for a replicated prefix and a sum. -/
inductive RSNode where
  | rep
  | alt
  | pre
deriving DecidableEq

def RSNode.fin : Finite RSNode where
  elems := [.rep, .alt, .pre]
  complete := by intro v; cases v <;> simp
  nodup := by decide
  decEq := inferInstance

/-- `!α_a d₀ | alt(ᾱ_a d₁ | d₂)`. -/
def rsRedex (b : Bool) : SShape sig 3 where
  V := RSNode
  finV := RSNode.fin
  ctl := fun
    | .rep => repCtl b
    | .alt => .alt
    | .pre => preCtl (!b)
  up := fun
    | .pre => some .alt
    | _ => none
  depth := fun
    | .pre => 1
    | _ => 0
  up_depth := by
    intro v u h
    cases v <;> cases h <;> decide
  bound := 2
  depth_lt := by intro v; cases v <;> decide
  site := fun s => match s.val with
    | 0 => some .rep
    | 1 => some .pre
    | _ => some .alt

/-- `!α_a d₀ | d₀ | d₁`: the replicated body copied. -/
def rsReactum (b : Bool) : SShape sig 3 where
  V := Unit
  finV := LinkGraph.unitFin
  ctl := fun _ => repCtl b
  up := fun _ => none
  depth := fun _ => 0
  up_depth := fun h => by cases h
  bound := 1
  depth_lt := fun _ => Nat.one_pos
  site := fun s => match s.val with
    | 0 => some ()
    | _ => none

def rsInst : Fin 3 → Fin 3 := fun s => match s.val with
  | 0 => 0
  | 1 => 0
  | _ => 1

/-- `!α_a d₀ | !ᾱ_a d₁`; the reactum keeps both and copies both bodies. -/
def rrShape (b : Bool) {m : Nat} (site : Fin m → Option Bool) : SShape sig m where
  V := Bool
  finV := CCS.boolFin
  ctl := fun
    | false => repCtl b
    | true => repCtl (!b)
  up := fun _ => none
  depth := fun _ => 0
  up_depth := fun h => by cases h
  bound := 1
  depth_lt := fun _ => Nat.one_pos
  site := site

def rrRedex (b : Bool) : SShape sig 2 := rrShape b fun s => match s.val with
  | 0 => some false
  | _ => some true

def rrReactum (b : Bool) : SShape sig 4 := rrShape b fun s => match s.val with
  | 0 => some false
  | 1 => some true
  | _ => none

def rrInst : Fin 4 → Fin 2 := fun s => match s.val with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | _ => 1

def ssRule (b : Bool) (a : Nat) : PRule sig Nat where
  redex := (ssRedex b).bg a
  reactum := ssReactum.bg a
  ϱ := ssInst

def rsRule (b : Bool) (a : Nat) : PRule sig Nat where
  redex := (rsRedex b).bg a
  reactum := (rsReactum b).bg a
  ϱ := rsInst

def rrRule (b : Bool) (a : Nat) : PRule sig Nat where
  redex := (rrRedex b).bg a
  reactum := (rrReactum b).bg a
  ϱ := rrInst

/-- **The reaction rules**: for each channel and polarity, the three. -/
def ccsRules : Rules sig Nat :=
  PRule.rules (fun P => ∃ b a, P = ssRule b a ∨ P = rsRule b a ∨ P = rrRule b a)

/-! ## Bringing a summand forward -/

theorem inSum_iso {α : Act} {p : Proc} {m : Sum} (h : InSum α p m) :
    ∃ R : Shape sig, Nonempty (Iso (shapeS m) (((shapeP p).node (Lab.pre α)).par R)) := by
  induction h with
  | here => exact ⟨Shape.empty, ⟨(Iso.parNil _).symm⟩⟩
  | left _ ih =>
      obtain ⟨R, ⟨e⟩⟩ := ih
      exact ⟨R.par (shapeS _), ⟨(Iso.par e (Iso.refl _)).trans (Iso.parAssoc _ _ _)⟩⟩
  | right _ ih =>
      obtain ⟨R, ⟨e⟩⟩ := ih
      exact ⟨(shapeS _).par R, ⟨(Iso.par (Iso.refl _) e).trans
        (((Iso.parAssoc _ _ _).symm.trans (Iso.par (Iso.parComm _ _) (Iso.refl _))).trans
          (Iso.parAssoc _ _ _))⟩⟩

/-- A prefix's port, opened: the name its channel denotes. -/
theorem Ref.opn_ofChan_mapE2 {E F G H : Type} (ρ : Nat → Nat) (c : Chan) (f : E → F)
    (g : F → G) (σ : G → Nat) (h : Empty → H) :
    (((((Ref.ofChan c.toS : Ref E).mapE f).mapE g).opn σ ρ).mapE h) = .free (c.name ρ) := by
  cases c <;> rfl

/-! ## Two sums -/

section SS

variable (α β : Act) (s₀ s₁ s₂ s₃ : Shape sig)

/-- The shape of `(α.p + M) | (β.q + N)`, the two summands brought forward. -/
abbrev ssT : Shape sig :=
  (((s₀.node (Lab.pre α)).par s₁).node Lab.alt).par (((s₂.node (Lab.pre β)).par s₃).node Lab.alt)

/-- Its parameter: `p`, the rest of the first sum, `q`, the rest of the second. -/
def ssParam (σ : (ssT α β s₀ s₁ s₂ s₃).E → Nat) (ρ : Nat → Nat) : MShape sig 4 :=
  .cons (s₀.opn (fun e => σ (.inl (.inl e))) ρ) (.cons (s₁.opn (fun e => σ (.inl (.inr e))) ρ)
    (.cons (s₂.opn (fun e => σ (.inr (.inl e))) ρ) (.cons (s₃.opn (fun e => σ (.inr (.inr e))) ρ) .nil)))

/-- **The redex instance is the process**, opened. -/
def ssRedexIso (hβ : isSnd β = !isSnd α) (hc : β.chan = α.chan)
    (σ : (ssT α β s₀ s₁ s₂ s₃).E → Nat) (ρ : Nat → Nat) :
    Iso ((ssT α β s₀ s₁ s₂ s₃).opn σ ρ)
      (plug (α.chan.name ρ) (ssRedex (isSnd α)) (ssParam α β s₀ s₁ s₂ s₃ σ ρ)) where
  to := fun
    | .inl none => .inr .alt₁
    | .inl (some (.inl none)) => .inr .pre₁
    | .inl (some (.inl (some v))) => .inl (.inl v)
    | .inl (some (.inr v)) => .inl (.inr (.inl v))
    | .inr none => .inr .alt₂
    | .inr (some (.inl none)) => .inr .pre₂
    | .inr (some (.inl (some v))) => .inl (.inr (.inr (.inl v)))
    | .inr (some (.inr v)) => .inl (.inr (.inr (.inr (.inl v))))
  fro := fun
    | .inr .alt₁ => .inl none
    | .inr .pre₁ => .inl (some (.inl none))
    | .inl (.inl v) => .inl (some (.inl (some v)))
    | .inl (.inr (.inl v)) => .inl (some (.inr v))
    | .inr .alt₂ => .inr none
    | .inr .pre₂ => .inr (some (.inl none))
    | .inl (.inr (.inr (.inl v))) => .inr (some (.inl (some v)))
    | .inl (.inr (.inr (.inr (.inl v)))) => .inr (some (.inr v))
    | .inl (.inr (.inr (.inr (.inr x)))) => x.elim
  left := fun
    | .inl none => rfl
    | .inl (some (.inl none)) => rfl
    | .inl (some (.inl (some _))) => rfl
    | .inl (some (.inr _)) => rfl
    | .inr none => rfl
    | .inr (some (.inl none)) => rfl
    | .inr (some (.inl (some _))) => rfl
    | .inr (some (.inr _)) => rfl
  right := fun
    | .inr .alt₁ => rfl
    | .inr .pre₁ => rfl
    | .inl (.inl _) => rfl
    | .inl (.inr (.inl _)) => rfl
    | .inr .alt₂ => rfl
    | .inr .pre₂ => rfl
    | .inl (.inr (.inr (.inl _))) => rfl
    | .inl (.inr (.inr (.inr (.inl _)))) => rfl
    | .inl (.inr (.inr (.inr (.inr x)))) => x.elim
  eto := fun e => e.elim
  efro := fun
    | .inl e => e
    | .inr (.inl e) => e
    | .inr (.inr (.inl e)) => e
    | .inr (.inr (.inr (.inl e))) => e
    | .inr (.inr (.inr (.inr e))) => e.elim
  eleft := fun e => e.elim
  eright := fun
    | .inl e => e.elim
    | .inr (.inl e) => e.elim
    | .inr (.inr (.inl e)) => e.elim
    | .inr (.inr (.inr (.inl e))) => e.elim
    | .inr (.inr (.inr (.inr e))) => e.elim
  ctl_eq := fun
    | .inl none => rfl
    | .inl (some (.inl none)) => (ctl_pre α).symm
    | .inl (some (.inl (some _))) => rfl
    | .inl (some (.inr _)) => rfl
    | .inr none => rfl
    | .inr (some (.inl none)) => by
        show preCtl (!isSnd α) = (Lab.pre β).ctl
        rw [ctl_pre, hβ]
    | .inr (some (.inl (some _))) => rfl
    | .inr (some (.inr _)) => rfl
  up_eq := fun
    | .inl none => rfl
    | .inl (some (.inl none)) => rfl
    | .inl (some (.inl (some v))) => by
        dsimp only [ssT, Shape.opn, Shape.par, Shape.node, plug, ssParam, MShape.cons, ssRedex]
        cases s₀.up v <;> rfl
    | .inl (some (.inr v)) => by
        dsimp only [ssT, Shape.opn, Shape.par, Shape.node, plug, ssParam, MShape.cons, ssRedex]
        cases s₁.up v <;> rfl
    | .inr none => rfl
    | .inr (some (.inl none)) => rfl
    | .inr (some (.inl (some v))) => by
        dsimp only [ssT, Shape.opn, Shape.par, Shape.node, plug, ssParam, MShape.cons, ssRedex]
        cases s₂.up v <;> rfl
    | .inr (some (.inr v)) => by
        dsimp only [ssT, Shape.opn, Shape.par, Shape.node, plug, ssParam, MShape.cons, ssRedex]
        cases s₃.up v <;> rfl
  port_eq := fun
    | .inl none, i, _, _ => i.elim0
    | .inl (some (.inl none)), _, _, _ => (Ref.opn_ofChan_mapE2 _ _ _ _ _ _).symm
    | .inl (some (.inl (some v))), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [ssT, Shape.opn, Shape.par, Shape.node, plug, ssParam, MShape.cons]
        cases s₀.port v i <;> rfl
    | .inl (some (.inr v)), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [ssT, Shape.opn, Shape.par, Shape.node, plug, ssParam, MShape.cons]
        cases s₁.port v i <;> rfl
    | .inr none, i, _, _ => i.elim0
    | .inr (some (.inl none)), _, _, _ =>
        (congrArg (fun c : Chan => (Ref.free (c.name ρ) : Ref _)) hc).symm.trans
          (Ref.opn_ofChan_mapE2 _ _ _ _ _ _).symm
    | .inr (some (.inl (some v))), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [ssT, Shape.opn, Shape.par, Shape.node, plug, ssParam, MShape.cons]
        cases s₂.port v i <;> rfl
    | .inr (some (.inr v)), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [ssT, Shape.opn, Shape.par, Shape.node, plug, ssParam, MShape.cons]
        cases s₃.port v i <;> rfl

end SS

/-! ## Plugging a copied parameter -/

section SS

variable (α β : Act) (s₀ s₁ s₂ s₃ : Shape sig)

/-- The edges of the reduct `p | q` among the redex's. -/
def ssEmb : (s₀.par s₂).E → (ssT α β s₀ s₁ s₂ s₃).E
  | .inl e => .inl (.inl e)
  | .inr e => .inr (.inl e)

theorem ssEmb_inj : ∀ e e', ssEmb α β s₀ s₁ s₂ s₃ e = ssEmb α β s₀ s₁ s₂ s₃ e' → e = e'
  | .inl _, .inl _, h => congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
  | .inr _, .inr _, h => congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))
  | .inl _, .inr _, h => by cases h
  | .inr _, .inl _, h => by cases h

/-- **The reactum instance is the reduct**, opened. -/
def ssReactumIso (a : Nat) (σ : (ssT α β s₀ s₁ s₂ s₃).E → Nat) (ρ : Nat → Nat) :
    Iso ((s₀.par s₂).opn (fun e => σ (ssEmb α β s₀ s₁ s₂ s₃ e)) ρ)
      (plug a ssReactum ((ssParam α β s₀ s₁ s₂ s₃ σ ρ).copy ssInst)) where
  to := fun
    | .inl v => .inl ⟨0, .inl v, rfl⟩
    | .inr v => .inl ⟨1, .inr (.inr (.inl v)), rfl⟩
  fro := fun
    | .inl ⟨_, .inl v, _⟩ => .inl v
    | .inl ⟨_, .inr (.inl _), h⟩ => (ssInst_ne_one h).elim
    | .inl ⟨_, .inr (.inr (.inl v)), _⟩ => .inr v
    | .inl ⟨_, .inr (.inr (.inr (.inl _))), h⟩ => (ssInst_ne_three h).elim
    | .inl ⟨_, .inr (.inr (.inr (.inr x))), _⟩ => x.elim
    | .inr x => x.elim
  left := fun
    | .inl _ => rfl
    | .inr _ => rfl
  right := fun
    | .inl ⟨_, .inl _, h⟩ => by obtain rfl := ssInst_eq_zero h; rfl
    | .inl ⟨_, .inr (.inl _), h⟩ => (ssInst_ne_one h).elim
    | .inl ⟨_, .inr (.inr (.inl _)), h⟩ => by obtain rfl := ssInst_eq_two h; rfl
    | .inl ⟨_, .inr (.inr (.inr (.inl _))), h⟩ => (ssInst_ne_three h).elim
    | .inl ⟨_, .inr (.inr (.inr (.inr x))), _⟩ => x.elim
    | .inr x => x.elim
  eto := fun e => e.elim
  efro := fun
    | .inl e => e
    | .inr (.inl e) => e
    | .inr (.inr (.inl e)) => e
    | .inr (.inr (.inr (.inl e))) => e
    | .inr (.inr (.inr (.inr e))) => e.elim
  eleft := fun e => e.elim
  eright := fun
    | .inl e => e.elim
    | .inr (.inl e) => e.elim
    | .inr (.inr (.inl e)) => e.elim
    | .inr (.inr (.inr (.inl e))) => e.elim
    | .inr (.inr (.inr (.inr e))) => e.elim
  ctl_eq := fun
    | .inl _ => rfl
    | .inr _ => rfl
  up_eq := fun
    | .inl v => by
        cases hu : s₀.up v with
        | none =>
            refine (plug_copy_up_none a ssReactum (ssParam α β s₀ s₁ s₂ s₃ σ ρ) ssInst 0 (.inl v) rfl
              (show (s₀.up v).map Sum.inl = none by rw [hu]; rfl)).trans ?_
            show none = ((s₀.up v).map Sum.inl).map _
            rw [hu]; rfl
        | some u =>
            refine (plug_copy_up_some a ssReactum (ssParam α β s₀ s₁ s₂ s₃ σ ρ) ssInst 0 (.inl v) rfl
              (show (s₀.up v).map Sum.inl = some (.inl u) by rw [hu]; rfl)).trans ?_
            show _ = ((s₀.up v).map Sum.inl).map _
            simp only [hu] <;> rfl
    | .inr v => by
        cases hu : s₂.up v with
        | none =>
            refine (plug_copy_up_none a ssReactum (ssParam α β s₀ s₁ s₂ s₃ σ ρ) ssInst 1 (.inr (.inr (.inl v))) rfl
              (show (((s₂.up v).map Sum.inl).map Sum.inr).map Sum.inr = none by rw [hu]; rfl)).trans ?_
            show none = ((s₂.up v).map Sum.inr).map _
            rw [hu]; rfl
        | some u =>
            refine (plug_copy_up_some a ssReactum (ssParam α β s₀ s₁ s₂ s₃ σ ρ) ssInst 1 (.inr (.inr (.inl v))) rfl
              (show (((s₂.up v).map Sum.inl).map Sum.inr).map Sum.inr = some (.inr (.inr (.inl u)))
                by rw [hu]; rfl)).trans ?_
            show _ = ((s₂.up v).map Sum.inr).map _
            simp only [hu] <;> rfl
  port_eq := fun
    | .inl v, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [Shape.opn, Shape.par, plug, ssParam, MShape.cons, MShape.copy, ssEmb]
        cases s₀.port v i <;> rfl
    | .inr v, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [Shape.opn, Shape.par, plug, ssParam, MShape.cons, MShape.copy, ssEmb]
        cases s₂.port v i <;> rfl

end SS

/-! ## Names of the parts -/

theorem pre_ar (α : Act) : 0 < sig.ar (Lab.pre α).ctl := by cases α <;> exact Nat.one_pos

theorem rep_ar (α : Act) : 0 < sig.ar (Lab.rep α).ctl := by cases α <;> exact Nat.one_pos

/-! ## A communication between sums is a reaction -/

/-- **The redex side of a reaction**: a process whose opened shape is a
    rule plugged with a parameter is that redex instance, closed. -/
theorem redex_eq {m : Nat} (X : NameSet Nat) (ρ : Nat → Nat) (T : Shape sig) (h : T.Names X ρ)
    (a : Nat) (R : SShape sig m) (M : MShape sig m) (hM : M.s.Names (paramNames X T) ρ)
    (e : Iso (T.opn (fresh X T) ρ) (plug a R M)) :
    Abstract.mk (T.bg X ρ h) =
      Abstract.mk (comp (closeCtx (ruleFace a (paramNames X T)) X)
        (comp (par (R.bg a) (id' sig (Iface.ofNames (paramNames X T))) (ruleITO a _ _))
          (M.bg (paramNames X T) ρ hM))) := by
  have hJ : (T.opn (fresh X T) ρ).Names (ruleFace a (paramNames X T)).names ρ :=
    Shape.opn_names h (fun _ => mem_face a X T) _ (fresh_mem_face a X T) ρ
  have hPlug := e.names hJ
  refine (close_opn T X ρ h _ ⟨0, Nat.one_pos⟩ (fresh X T) (fresh_inj X T) (fresh_mem_face a X T)
    (fresh_not_mem X T) hJ).trans ?_
  refine Abstract.mk_comp_right _ ?_
  refine (Abstract.sound (e.equivR (stop := fun _ => ⟨0, Nat.one_pos⟩)
    (ttop := fun _ => ⟨0, Nat.one_pos⟩) (fun _ => rfl) hJ hPlug)).trans ?_
  exact (plug_mk a R M _ ρ hM hPlug).symm

/-- **The reactum side**: the reduct, whose edges are among the redex's,
    is the reactum instance under the same closure. -/
theorem reactum_eq {m m' : Nat} (X : NameSet Nat) (ρ : Nat → Nat) (T T' : Shape sig)
    (h' : T'.Names X ρ) (a : Nat) (R' : SShape sig m') (ϱ : Fin m' → Fin m) (M : MShape sig m)
    (hM : M.s.Names (paramNames X T) ρ) (hE : M.s.E → False) (emb : T'.E → T.E)
    (hemb : ∀ e e', emb e = emb e' → e = e')
    (e : Iso (T'.opn (fun x => fresh X T (emb x)) ρ) (plug a R' (M.copy ϱ))) :
    Abstract.mk (T'.bg X ρ h') =
      Abstract.mk (comp (closeCtx (ruleFace a (paramNames X T)) X)
        (comp (par (R'.bg a) (id' sig (Iface.ofNames (paramNames X T))) (ruleITO a _ _))
          (inst ϱ (M.bg (paramNames X T) ρ hM) (fun e _ => hE e)))) := by
  have hJ : (T'.opn (fun x => fresh X T (emb x)) ρ).Names (ruleFace a (paramNames X T)).names ρ :=
    Shape.opn_names h' (fun _ => mem_face a X T) _ (fun x => fresh_mem_face a X T (emb x)) ρ
  have hPlug := e.names hJ
  refine (close_opn T' X ρ h' _ ⟨0, Nat.one_pos⟩ (fun x => fresh X T (emb x))
    (fun x x' hx => hemb x x' (fresh_inj X T _ _ hx)) (fun x => fresh_mem_face a X T (emb x))
    (fun x => fresh_not_mem X T (emb x)) hJ).trans ?_
  refine Abstract.mk_comp_right _ ?_
  refine (Abstract.sound (e.equivR (stop := fun _ => ⟨0, Nat.one_pos⟩)
    (ttop := fun _ => ⟨0, Nat.one_pos⟩) (fun _ => rfl) hJ hPlug)).trans ?_
  refine (plug_mk a R' (M.copy ϱ) _ ρ (fun x i => hM x.2.val i) hPlug).symm.trans ?_
  exact Abstract.mk_comp_right _ (MShape.inst_mk ϱ M _ ρ hM hE).symm

theorem opn_names_param {s T : Shape sig} {X : NameSet Nat} {ρ : Nat → Nat} (h : s.Names X ρ)
    (f : s.E → T.E) : (s.opn (fun e => fresh X T (f e)) ρ).Names (paramNames X T) ρ :=
  Shape.opn_names h (fun _ => mem_param X T) _ (fun e => fresh_mem_param X T (f e)) ρ

/-- **A communication between two sums is a reaction.** -/
theorem react_ss (X : NameSet Nat) (ρ : Nat → Nat) (α β : Act) (s₀ s₁ s₂ s₃ : Shape sig)
    (hβ : isSnd β = !isSnd α) (hc : β.chan = α.chan)
    (h : (ssT α β s₀ s₁ s₂ s₃).Names X ρ) (h' : (s₀.par s₂).Names X ρ) :
    React ccsRules (Abstract.mk ((ssT α β s₀ s₁ s₂ s₃).bg X ρ h))
      (Abstract.mk ((s₀.par s₂).bg X ρ h')) := by
  let T := ssT α β s₀ s₁ s₂ s₃
  let M := ssParam α β s₀ s₁ s₂ s₃ (fresh X T) ρ
  have hA := Shape.names_par_left h
  have hB := Shape.names_par_right h
  have hA' := Shape.names_node hA
  have hB' := Shape.names_node hB
  have hM : M.s.Names (paramNames X T) ρ :=
    MShape.cons_names (opn_names_param (Shape.names_node (Shape.names_par_left hA')) _)
      (MShape.cons_names (opn_names_param (Shape.names_par_right hA') _)
        (MShape.cons_names (opn_names_param (Shape.names_node (Shape.names_par_left hB')) _)
          (MShape.cons_names (opn_names_param (Shape.names_par_right hB') _)
            (MShape.nil_names _ ρ))))
  have hE : M.s.E → False := fun
    | .inl e => e.elim
    | .inr (.inl e) => e.elim
    | .inr (.inr (.inl e)) => e.elim
    | .inr (.inr (.inr (.inl e))) => e.elim
    | .inr (.inr (.inr (.inr e))) => e.elim
  exact ⟨(ssRule (isSnd α) (α.chan.name ρ)).ground (M.bg _ ρ hM) (fun e _ => hE e), _, _,
    ⟨_, _, _, _, ⟨isSnd α, α.chan.name ρ, .inl rfl⟩, rfl⟩, closeCtx_active _ X,
    redex_eq X ρ T h _ _ M hM (ssRedexIso α β s₀ s₁ s₂ s₃ hβ hc (fresh X T) ρ),
    reactum_eq X ρ T _ h' _ _ ssInst M hM hE _ (ssEmb_inj α β s₀ s₁ s₂ s₃)
      (ssReactumIso α β s₀ s₁ s₂ s₃ _ (fresh X T) ρ)⟩

/-! ## A replicated prefix and a sum -/

theorem Ref.opn_ofChan_mapE1 {E F H : Type} (ρ : Nat → Nat) (c : Chan) (f : E → F)
    (σ : F → Nat) (h : Empty → H) :
    ((((Ref.ofChan c.toS : Ref E).mapE f).opn σ ρ).mapE h) = .free (c.name ρ) := by
  cases c <;> rfl

theorem rsInst_eq_one {j : Fin 3} (h : (1 : Fin 3) = rsInst j) : j = 2 := by
  rcases fin3_cases j with rfl | rfl | rfl
  · cases h
  · cases h
  · rfl

theorem rsInst_ne_two {j : Fin 3} (h : (2 : Fin 3) = rsInst j) : False := by
  rcases fin3_cases j with rfl | rfl | rfl <;> cases h

theorem rsInst_ne_two' {j : Fin 3} (h : (0 : Fin 3) = rsInst j) (h' : j = 2) : False := by
  subst h'; cases h

section RS

variable (α β : Act) (s₀ s₁ s₂ : Shape sig)

/-- The shape of `!α.p | (β.q + N)`, the summand brought forward. -/
abbrev rsT : Shape sig :=
  (s₀.node (Lab.rep α)).par (((s₁.node (Lab.pre β)).par s₂).node Lab.alt)

def rsParam (σ : (rsT α β s₀ s₁ s₂).E → Nat) (ρ : Nat → Nat) : MShape sig 3 :=
  .cons (s₀.opn (fun e => σ (.inl e)) ρ) (.cons (s₁.opn (fun e => σ (.inr (.inl e))) ρ)
    (.cons (s₂.opn (fun e => σ (.inr (.inr e))) ρ) .nil))

def rsRedexIso (hβ : isSnd β = !isSnd α) (hc : β.chan = α.chan)
    (σ : (rsT α β s₀ s₁ s₂).E → Nat) (ρ : Nat → Nat) :
    Iso ((rsT α β s₀ s₁ s₂).opn σ ρ)
      (plug (α.chan.name ρ) (rsRedex (isSnd α)) (rsParam α β s₀ s₁ s₂ σ ρ)) where
  to := fun
    | .inl none => .inr .rep
    | .inl (some v) => .inl (.inl v)
    | .inr none => .inr .alt
    | .inr (some (.inl none)) => .inr .pre
    | .inr (some (.inl (some v))) => .inl (.inr (.inl v))
    | .inr (some (.inr v)) => .inl (.inr (.inr (.inl v)))
  fro := fun
    | .inr .rep => .inl none
    | .inl (.inl v) => .inl (some v)
    | .inr .alt => .inr none
    | .inr .pre => .inr (some (.inl none))
    | .inl (.inr (.inl v)) => .inr (some (.inl (some v)))
    | .inl (.inr (.inr (.inl v))) => .inr (some (.inr v))
    | .inl (.inr (.inr (.inr x))) => x.elim
  left := fun
    | .inl none => rfl
    | .inl (some _) => rfl
    | .inr none => rfl
    | .inr (some (.inl none)) => rfl
    | .inr (some (.inl (some _))) => rfl
    | .inr (some (.inr _)) => rfl
  right := fun
    | .inr .rep => rfl
    | .inl (.inl _) => rfl
    | .inr .alt => rfl
    | .inr .pre => rfl
    | .inl (.inr (.inl _)) => rfl
    | .inl (.inr (.inr (.inl _))) => rfl
    | .inl (.inr (.inr (.inr x))) => x.elim
  eto := fun e => e.elim
  efro := fun
    | .inl e => e
    | .inr (.inl e) => e
    | .inr (.inr (.inl e)) => e
    | .inr (.inr (.inr e)) => e.elim
  eleft := fun e => e.elim
  eright := fun
    | .inl e => e.elim
    | .inr (.inl e) => e.elim
    | .inr (.inr (.inl e)) => e.elim
    | .inr (.inr (.inr e)) => e.elim
  ctl_eq := fun
    | .inl none => (ctl_rep α).symm
    | .inl (some _) => rfl
    | .inr none => rfl
    | .inr (some (.inl none)) => by
        show preCtl (!isSnd α) = (Lab.pre β).ctl
        rw [ctl_pre, hβ]
    | .inr (some (.inl (some _))) => rfl
    | .inr (some (.inr _)) => rfl
  up_eq := fun
    | .inl none => rfl
    | .inl (some v) => by
        dsimp only [rsT, Shape.opn, Shape.par, Shape.node, plug, rsParam, MShape.cons, rsRedex]
        cases s₀.up v <;> rfl
    | .inr none => rfl
    | .inr (some (.inl none)) => rfl
    | .inr (some (.inl (some v))) => by
        dsimp only [rsT, Shape.opn, Shape.par, Shape.node, plug, rsParam, MShape.cons, rsRedex]
        cases s₁.up v <;> rfl
    | .inr (some (.inr v)) => by
        dsimp only [rsT, Shape.opn, Shape.par, Shape.node, plug, rsParam, MShape.cons, rsRedex]
        cases s₂.up v <;> rfl
  port_eq := fun
    | .inl none, _, _, _ => (Ref.opn_ofChan_mapE1 _ _ _ _ _).symm
    | .inl (some v), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [rsT, Shape.opn, Shape.par, Shape.node, plug, rsParam, MShape.cons]
        cases s₀.port v i <;> rfl
    | .inr none, i, _, _ => i.elim0
    | .inr (some (.inl none)), _, _, _ =>
        (congrArg (fun c : Chan => (Ref.free (c.name ρ) : Ref _)) hc).symm.trans
          (Ref.opn_ofChan_mapE2 _ _ _ _ _ _).symm
    | .inr (some (.inl (some v))), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [rsT, Shape.opn, Shape.par, Shape.node, plug, rsParam, MShape.cons]
        cases s₁.port v i <;> rfl
    | .inr (some (.inr v)), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [rsT, Shape.opn, Shape.par, Shape.node, plug, rsParam, MShape.cons]
        cases s₂.port v i <;> rfl

/-- The edges of the reduct `!α.p | p | q` among the redex's; the two
    copies of `p` share, which is harmless only because `p` has none. -/
def rsEmb : (((s₀.node (Lab.rep α)).par s₀).par s₁).E → (rsT α β s₀ s₁ s₂).E
  | .inl (.inl e) => .inl e
  | .inl (.inr e) => .inl e
  | .inr e => .inr (.inl e)

theorem rsEmb_inj (h₀ : s₀.E → False) :
    ∀ e e', rsEmb α β s₀ s₁ s₂ e = rsEmb α β s₀ s₁ s₂ e' → e = e'
  | .inl (.inl e), _, _ => (h₀ e).elim
  | .inl (.inr e), _, _ => (h₀ e).elim
  | .inr _, .inl (.inl e), _ => (h₀ e).elim
  | .inr _, .inl (.inr e), _ => (h₀ e).elim
  | .inr _, .inr _, h => congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))

def rsReactumIso (σ : (rsT α β s₀ s₁ s₂).E → Nat) (ρ : Nat → Nat) :
    Iso ((((s₀.node (Lab.rep α)).par s₀).par s₁).opn (fun e => σ (rsEmb α β s₀ s₁ s₂ e)) ρ)
      (plug (α.chan.name ρ) (rsReactum (isSnd α)) ((rsParam α β s₀ s₁ s₂ σ ρ).copy rsInst)) where
  to := fun
    | .inl (.inl none) => .inr ()
    | .inl (.inl (some v)) => .inl ⟨0, .inl v, rfl⟩
    | .inl (.inr v) => .inl ⟨1, .inl v, rfl⟩
    | .inr v => .inl ⟨2, .inr (.inl v), rfl⟩
  fro := fun
    | .inr () => .inl (.inl none)
    | .inl ⟨⟨0, _⟩, .inl v, _⟩ => .inl (.inl (some v))
    | .inl ⟨⟨1, _⟩, .inl v, _⟩ => .inl (.inr v)
    | .inl ⟨⟨2, _⟩, .inl _, h⟩ => (rsInst_ne_two' h rfl).elim
    | .inl ⟨⟨n + 3, hn⟩, _, _⟩ => absurd hn (Nat.not_lt_of_le (Nat.le_add_left 3 n))
    | .inl ⟨_, .inr (.inl v), _⟩ => .inr v
    | .inl ⟨_, .inr (.inr (.inl _)), h⟩ => (rsInst_ne_two h).elim
    | .inl ⟨_, .inr (.inr (.inr x)), _⟩ => x.elim
  left := fun
    | .inl (.inl none) => rfl
    | .inl (.inl (some _)) => rfl
    | .inl (.inr _) => rfl
    | .inr _ => rfl
  right := fun
    | .inr () => rfl
    | .inl ⟨⟨0, _⟩, .inl _, _⟩ => rfl
    | .inl ⟨⟨1, _⟩, .inl _, _⟩ => rfl
    | .inl ⟨⟨2, _⟩, .inl _, h⟩ => (rsInst_ne_two' h rfl).elim
    | .inl ⟨⟨n + 3, hn⟩, _, _⟩ => absurd hn (Nat.not_lt_of_le (Nat.le_add_left 3 n))
    | .inl ⟨_, .inr (.inl _), h⟩ => by obtain rfl := rsInst_eq_one h; rfl
    | .inl ⟨_, .inr (.inr (.inl _)), h⟩ => (rsInst_ne_two h).elim
    | .inl ⟨_, .inr (.inr (.inr x)), _⟩ => x.elim
  eto := fun e => e.elim
  efro := fun
    | .inl e => e
    | .inr (.inl e) => e
    | .inr (.inr (.inl e)) => e
    | .inr (.inr (.inr e)) => e.elim
  eleft := fun e => e.elim
  eright := fun
    | .inl e => e.elim
    | .inr (.inl e) => e.elim
    | .inr (.inr (.inl e)) => e.elim
    | .inr (.inr (.inr e)) => e.elim
  ctl_eq := fun
    | .inl (.inl none) => (ctl_rep α).symm
    | .inl (.inl (some _)) => rfl
    | .inl (.inr _) => rfl
    | .inr _ => rfl
  up_eq := fun
    | .inl (.inl none) => rfl
    | .inl (.inl (some v)) => by
        cases hu : s₀.up v with
        | none =>
            refine (plug_copy_up_none (α.chan.name ρ) (rsReactum (isSnd α)) (rsParam α β s₀ s₁ s₂ σ ρ) rsInst 0
              (.inl v) rfl (show (s₀.up v).map Sum.inl = none by rw [hu]; rfl)).trans ?_
            show _ = (((some (s₀.up v)).map Sum.inl).map Sum.inl).map _
            simp only [hu] <;> rfl
        | some u =>
            refine (plug_copy_up_some (α.chan.name ρ) (rsReactum (isSnd α)) (rsParam α β s₀ s₁ s₂ σ ρ) rsInst 0
              (.inl v) rfl (show (s₀.up v).map Sum.inl = some (.inl u) by rw [hu]; rfl)).trans ?_
            show _ = (((some (s₀.up v)).map Sum.inl).map Sum.inl).map _
            simp only [hu] <;> rfl
    | .inl (.inr v) => by
        cases hu : s₀.up v with
        | none =>
            refine (plug_copy_up_none (α.chan.name ρ) (rsReactum (isSnd α)) (rsParam α β s₀ s₁ s₂ σ ρ) rsInst 1
              (.inl v) rfl (show (s₀.up v).map Sum.inl = none by rw [hu]; rfl)).trans ?_
            show _ = (((s₀.up v).map Sum.inr).map Sum.inl).map _
            simp only [hu] <;> rfl
        | some u =>
            refine (plug_copy_up_some (α.chan.name ρ) (rsReactum (isSnd α)) (rsParam α β s₀ s₁ s₂ σ ρ) rsInst 1
              (.inl v) rfl (show (s₀.up v).map Sum.inl = some (.inl u) by rw [hu]; rfl)).trans ?_
            show _ = (((s₀.up v).map Sum.inr).map Sum.inl).map _
            simp only [hu] <;> rfl
    | .inr v => by
        cases hu : s₁.up v with
        | none =>
            refine (plug_copy_up_none (α.chan.name ρ) (rsReactum (isSnd α)) (rsParam α β s₀ s₁ s₂ σ ρ) rsInst 2
              (.inr (.inl v)) rfl (show ((s₁.up v).map Sum.inl).map Sum.inr = none by rw [hu]; rfl)).trans ?_
            show _ = ((s₁.up v).map Sum.inr).map _
            simp only [hu] <;> rfl
        | some u =>
            refine (plug_copy_up_some (α.chan.name ρ) (rsReactum (isSnd α)) (rsParam α β s₀ s₁ s₂ σ ρ) rsInst 2
              (.inr (.inl v)) rfl (show ((s₁.up v).map Sum.inl).map Sum.inr = some (.inr (.inl u))
                by rw [hu]; rfl)).trans ?_
            show _ = ((s₁.up v).map Sum.inr).map _
            simp only [hu] <;> rfl
  port_eq := fun
    | .inl (.inl none), _, _, _ => (Ref.opn_ofChan_mapE2 _ _ _ _ _ _).symm
    | .inl (.inl (some v)), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [Shape.opn, Shape.par, Shape.node, plug, rsParam, MShape.cons, MShape.copy, rsEmb]
        cases s₀.port v i <;> rfl
    | .inl (.inr v), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [Shape.opn, Shape.par, Shape.node, plug, rsParam, MShape.cons, MShape.copy, rsEmb]
        cases s₀.port v i <;> rfl
    | .inr v, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [Shape.opn, Shape.par, Shape.node, plug, rsParam, MShape.cons, MShape.copy, rsEmb]
        cases s₁.port v i <;> rfl

end RS

/-- **A replicated prefix communicating with a sum is a reaction.** -/
theorem react_rs (X : NameSet Nat) (ρ : Nat → Nat) (α β : Act) (s₀ s₁ s₂ : Shape sig)
    (hβ : isSnd β = !isSnd α) (hc : β.chan = α.chan) (h₀ : s₀.E → False)
    (h : (rsT α β s₀ s₁ s₂).Names X ρ) (h' : (((s₀.node (Lab.rep α)).par s₀).par s₁).Names X ρ) :
    React ccsRules (Abstract.mk ((rsT α β s₀ s₁ s₂).bg X ρ h))
      (Abstract.mk ((((s₀.node (Lab.rep α)).par s₀).par s₁).bg X ρ h')) := by
  let T := rsT α β s₀ s₁ s₂
  let M := rsParam α β s₀ s₁ s₂ (fresh X T) ρ
  have hA := Shape.names_par_left h
  have hB' := Shape.names_node (Shape.names_par_right h)
  have hM : M.s.Names (paramNames X T) ρ :=
    MShape.cons_names (opn_names_param (Shape.names_node hA) _)
      (MShape.cons_names (opn_names_param (Shape.names_node (Shape.names_par_left hB')) _)
        (MShape.cons_names (opn_names_param (Shape.names_par_right hB') _)
          (MShape.nil_names _ ρ)))
  have hE : M.s.E → False := fun
    | .inl e => e.elim
    | .inr (.inl e) => e.elim
    | .inr (.inr (.inl e)) => e.elim
    | .inr (.inr (.inr e)) => e.elim
  exact ⟨(rsRule (isSnd α) (α.chan.name ρ)).ground (M.bg _ ρ hM) (fun e _ => hE e), _, _,
    ⟨_, _, _, _, ⟨isSnd α, α.chan.name ρ, .inr (.inl rfl)⟩, rfl⟩, closeCtx_active _ X,
    redex_eq X ρ T h _ _ M hM (rsRedexIso α β s₀ s₁ s₂ hβ hc (fresh X T) ρ),
    reactum_eq X ρ T _ h' _ _ rsInst M hM hE _ (rsEmb_inj α β s₀ s₁ s₂ h₀)
      (rsReactumIso α β s₀ s₁ s₂ (fresh X T) ρ)⟩

/-! ## Two replicated prefixes -/

section RR

variable (α β : Act) (s₀ s₁ : Shape sig)

/-- The shape of `!α.p | !β.q`. -/
abbrev rrT : Shape sig := (s₀.node (Lab.rep α)).par (s₁.node (Lab.rep β))

def rrParam (σ : (rrT α β s₀ s₁).E → Nat) (ρ : Nat → Nat) : MShape sig 2 :=
  .cons (s₀.opn (fun e => σ (.inl e)) ρ) (.cons (s₁.opn (fun e => σ (.inr e)) ρ) .nil)

def rrRedexIso (hβ : isSnd β = !isSnd α) (hc : β.chan = α.chan)
    (σ : (rrT α β s₀ s₁).E → Nat) (ρ : Nat → Nat) :
    Iso ((rrT α β s₀ s₁).opn σ ρ)
      (plug (α.chan.name ρ) (rrRedex (isSnd α)) (rrParam α β s₀ s₁ σ ρ)) where
  to := fun
    | .inl none => .inr false
    | .inl (some v) => .inl (.inl v)
    | .inr none => .inr true
    | .inr (some v) => .inl (.inr (.inl v))
  fro := fun
    | .inr false => .inl none
    | .inl (.inl v) => .inl (some v)
    | .inr true => .inr none
    | .inl (.inr (.inl v)) => .inr (some v)
    | .inl (.inr (.inr x)) => x.elim
  left := fun
    | .inl none => rfl
    | .inl (some _) => rfl
    | .inr none => rfl
    | .inr (some _) => rfl
  right := fun
    | .inr false => rfl
    | .inl (.inl _) => rfl
    | .inr true => rfl
    | .inl (.inr (.inl _)) => rfl
    | .inl (.inr (.inr x)) => x.elim
  eto := fun e => e.elim
  efro := fun
    | .inl e => e
    | .inr (.inl e) => e
    | .inr (.inr e) => e.elim
  eleft := fun e => e.elim
  eright := fun
    | .inl e => e.elim
    | .inr (.inl e) => e.elim
    | .inr (.inr e) => e.elim
  ctl_eq := fun
    | .inl none => (ctl_rep α).symm
    | .inl (some _) => rfl
    | .inr none => by
        show repCtl (!isSnd α) = (Lab.rep β).ctl
        rw [ctl_rep, hβ]
    | .inr (some _) => rfl
  up_eq := fun
    | .inl none => rfl
    | .inl (some v) => by
        dsimp only [rrT, Shape.opn, Shape.par, Shape.node, plug, rrParam, MShape.cons, rrRedex, rrShape]
        cases s₀.up v <;> rfl
    | .inr none => rfl
    | .inr (some v) => by
        dsimp only [rrT, Shape.opn, Shape.par, Shape.node, plug, rrParam, MShape.cons, rrRedex, rrShape]
        cases s₁.up v <;> rfl
  port_eq := fun
    | .inl none, _, _, _ => (Ref.opn_ofChan_mapE1 _ _ _ _ _).symm
    | .inl (some v), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [rrT, Shape.opn, Shape.par, Shape.node, plug, rrParam, MShape.cons]
        cases s₀.port v i <;> rfl
    | .inr none, _, _, _ =>
        (congrArg (fun c : Chan => (Ref.free (c.name ρ) : Ref _)) hc).symm.trans
          (Ref.opn_ofChan_mapE1 _ _ _ _ _).symm
    | .inr (some v), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [rrT, Shape.opn, Shape.par, Shape.node, plug, rrParam, MShape.cons]
        cases s₁.port v i <;> rfl

/-- The edges of the reduct among the redex's: none, both bodies being
    free of `ν`. -/
def rrEmb : (((s₀.node (Lab.rep α)).par (s₁.node (Lab.rep β))).par (s₀.par s₁)).E → (rrT α β s₀ s₁).E
  | .inl e => e
  | .inr e => e

theorem rrEmb_inj (h₀ : s₀.E → False) (h₁ : s₁.E → False) :
    ∀ e e', rrEmb α β s₀ s₁ e = rrEmb α β s₀ s₁ e' → e = e'
  | .inl (.inl e), _, _ => (h₀ e).elim
  | .inl (.inr e), _, _ => (h₁ e).elim
  | .inr (.inl e), _, _ => (h₀ e).elim
  | .inr (.inr e), _, _ => (h₁ e).elim

def rrReactumIso (hβ : isSnd β = !isSnd α) (hc : β.chan = α.chan)
    (σ : (rrT α β s₀ s₁).E → Nat) (ρ : Nat → Nat) :
    Iso ((((s₀.node (Lab.rep α)).par (s₁.node (Lab.rep β))).par (s₀.par s₁)).opn
        (fun e => σ (rrEmb α β s₀ s₁ e)) ρ)
      (plug (α.chan.name ρ) (rrReactum (isSnd α)) ((rrParam α β s₀ s₁ σ ρ).copy rrInst)) where
  to := fun
    | .inl (.inl none) => .inr false
    | .inl (.inl (some v)) => .inl ⟨0, .inl v, rfl⟩
    | .inl (.inr none) => .inr true
    | .inl (.inr (some v)) => .inl ⟨1, .inr (.inl v), rfl⟩
    | .inr (.inl v) => .inl ⟨2, .inl v, rfl⟩
    | .inr (.inr v) => .inl ⟨3, .inr (.inl v), rfl⟩
  fro := fun
    | .inr false => .inl (.inl none)
    | .inr true => .inl (.inr none)
    | .inl ⟨_, .inr (.inr x), _⟩ => x.elim
    | .inl ⟨⟨n + 4, hn⟩, _, _⟩ => absurd hn (Nat.not_lt_of_le (Nat.le_add_left 4 n))
    | .inl ⟨⟨0, _⟩, .inl v, _⟩ => .inl (.inl (some v))
    | .inl ⟨⟨2, _⟩, .inl v, _⟩ => .inr (.inl v)
    | .inl ⟨⟨1, _⟩, .inr (.inl v), _⟩ => .inl (.inr (some v))
    | .inl ⟨⟨3, _⟩, .inr (.inl v), _⟩ => .inr (.inr v)
    | .inl ⟨⟨1, _⟩, .inl _, h⟩ => by cases h
    | .inl ⟨⟨3, _⟩, .inl _, h⟩ => by cases h
    | .inl ⟨⟨0, _⟩, .inr (.inl _), h⟩ => by cases h
    | .inl ⟨⟨2, _⟩, .inr (.inl _), h⟩ => by cases h
  left := fun
    | .inl (.inl none) => rfl
    | .inl (.inl (some _)) => rfl
    | .inl (.inr none) => rfl
    | .inl (.inr (some _)) => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl
  right := fun
    | .inr false => rfl
    | .inr true => rfl
    | .inl ⟨_, .inr (.inr x), _⟩ => x.elim
    | .inl ⟨⟨n + 4, hn⟩, _, _⟩ => absurd hn (Nat.not_lt_of_le (Nat.le_add_left 4 n))
    | .inl ⟨⟨0, _⟩, .inl _, _⟩ => rfl
    | .inl ⟨⟨2, _⟩, .inl _, _⟩ => rfl
    | .inl ⟨⟨1, _⟩, .inr (.inl _), _⟩ => rfl
    | .inl ⟨⟨3, _⟩, .inr (.inl _), _⟩ => rfl
    | .inl ⟨⟨1, _⟩, .inl _, h⟩ => by cases h
    | .inl ⟨⟨3, _⟩, .inl _, h⟩ => by cases h
    | .inl ⟨⟨0, _⟩, .inr (.inl _), h⟩ => by cases h
    | .inl ⟨⟨2, _⟩, .inr (.inl _), h⟩ => by cases h
  eto := fun e => e.elim
  efro := fun
    | .inl e => e
    | .inr (.inl e) => e
    | .inr (.inr e) => e.elim
  eleft := fun e => e.elim
  eright := fun
    | .inl e => e.elim
    | .inr (.inl e) => e.elim
    | .inr (.inr e) => e.elim
  ctl_eq := fun
    | .inl (.inl none) => (ctl_rep α).symm
    | .inl (.inl (some _)) => rfl
    | .inl (.inr none) => by
        show repCtl (!isSnd α) = (Lab.rep β).ctl
        rw [ctl_rep, hβ]
    | .inl (.inr (some _)) => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl
  up_eq := fun
    | .inl (.inl none) => rfl
    | .inl (.inl (some v)) => by
        cases hu : s₀.up v with
        | none =>
            refine (plug_copy_up_none (α.chan.name ρ) (rrReactum (isSnd α)) (rrParam α β s₀ s₁ σ ρ)
              rrInst 0 (.inl v) rfl (show (s₀.up v).map Sum.inl = none by rw [hu]; rfl)).trans ?_
            show _ = (((some (s₀.up v)).map Sum.inl).map Sum.inl).map _
            simp only [hu] <;> rfl
        | some u =>
            refine (plug_copy_up_some (α.chan.name ρ) (rrReactum (isSnd α)) (rrParam α β s₀ s₁ σ ρ)
              rrInst 0 (.inl v) rfl (show (s₀.up v).map Sum.inl = some (.inl u) by rw [hu]; rfl)).trans ?_
            show _ = (((some (s₀.up v)).map Sum.inl).map Sum.inl).map _
            simp only [hu] <;> rfl
    | .inl (.inr none) => rfl
    | .inl (.inr (some v)) => by
        cases hu : s₁.up v with
        | none =>
            refine (plug_copy_up_none (α.chan.name ρ) (rrReactum (isSnd α)) (rrParam α β s₀ s₁ σ ρ)
              rrInst 1 (.inr (.inl v)) rfl
              (show ((s₁.up v).map Sum.inl).map Sum.inr = none by rw [hu]; rfl)).trans ?_
            show _ = (((some (s₁.up v)).map Sum.inr).map Sum.inl).map _
            simp only [hu] <;> rfl
        | some u =>
            refine (plug_copy_up_some (α.chan.name ρ) (rrReactum (isSnd α)) (rrParam α β s₀ s₁ σ ρ)
              rrInst 1 (.inr (.inl v)) rfl
              (show ((s₁.up v).map Sum.inl).map Sum.inr = some (.inr (.inl u)) by rw [hu]; rfl)).trans ?_
            show _ = (((some (s₁.up v)).map Sum.inr).map Sum.inl).map _
            simp only [hu] <;> rfl
    | .inr (.inl v) => by
        cases hu : s₀.up v with
        | none =>
            refine (plug_copy_up_none (α.chan.name ρ) (rrReactum (isSnd α)) (rrParam α β s₀ s₁ σ ρ)
              rrInst 2 (.inl v) rfl (show (s₀.up v).map Sum.inl = none by rw [hu]; rfl)).trans ?_
            show _ = (((s₀.up v).map Sum.inl).map Sum.inr).map _
            simp only [hu] <;> rfl
        | some u =>
            refine (plug_copy_up_some (α.chan.name ρ) (rrReactum (isSnd α)) (rrParam α β s₀ s₁ σ ρ)
              rrInst 2 (.inl v) rfl (show (s₀.up v).map Sum.inl = some (.inl u) by rw [hu]; rfl)).trans ?_
            show _ = (((s₀.up v).map Sum.inl).map Sum.inr).map _
            simp only [hu] <;> rfl
    | .inr (.inr v) => by
        cases hu : s₁.up v with
        | none =>
            refine (plug_copy_up_none (α.chan.name ρ) (rrReactum (isSnd α)) (rrParam α β s₀ s₁ σ ρ)
              rrInst 3 (.inr (.inl v)) rfl
              (show ((s₁.up v).map Sum.inl).map Sum.inr = none by rw [hu]; rfl)).trans ?_
            show _ = (((s₁.up v).map Sum.inr).map Sum.inr).map _
            simp only [hu] <;> rfl
        | some u =>
            refine (plug_copy_up_some (α.chan.name ρ) (rrReactum (isSnd α)) (rrParam α β s₀ s₁ σ ρ)
              rrInst 3 (.inr (.inl v)) rfl
              (show ((s₁.up v).map Sum.inl).map Sum.inr = some (.inr (.inl u)) by rw [hu]; rfl)).trans ?_
            show _ = (((s₁.up v).map Sum.inr).map Sum.inr).map _
            simp only [hu] <;> rfl
  port_eq := fun
    | .inl (.inl none), _, _, _ => (Ref.opn_ofChan_mapE2 _ _ _ _ _ _).symm
    | .inl (.inl (some v)), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [Shape.opn, Shape.par, Shape.node, plug, rrParam, MShape.cons, MShape.copy, rrEmb]
        cases s₀.port v i <;> rfl
    | .inl (.inr none), _, _, _ =>
        (congrArg (fun c : Chan => (Ref.free (c.name ρ) : Ref _)) hc).symm.trans
          (Ref.opn_ofChan_mapE2 _ _ _ _ _ _).symm
    | .inl (.inr (some v)), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [Shape.opn, Shape.par, Shape.node, plug, rrParam, MShape.cons, MShape.copy, rrEmb]
        cases s₁.port v i <;> rfl
    | .inr (.inl v), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [Shape.opn, Shape.par, Shape.node, plug, rrParam, MShape.cons, MShape.copy, rrEmb]
        cases s₀.port v i <;> rfl
    | .inr (.inr v), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [Shape.opn, Shape.par, Shape.node, plug, rrParam, MShape.cons, MShape.copy, rrEmb]
        cases s₁.port v i <;> rfl

end RR

/-- **Two replicated prefixes communicating is a reaction.** -/
theorem react_rr (X : NameSet Nat) (ρ : Nat → Nat) (α β : Act) (s₀ s₁ : Shape sig)
    (hβ : isSnd β = !isSnd α) (hc : β.chan = α.chan) (h₀ : s₀.E → False) (h₁ : s₁.E → False)
    (h : (rrT α β s₀ s₁).Names X ρ)
    (h' : (((s₀.node (Lab.rep α)).par (s₁.node (Lab.rep β))).par (s₀.par s₁)).Names X ρ) :
    React ccsRules (Abstract.mk ((rrT α β s₀ s₁).bg X ρ h))
      (Abstract.mk ((((s₀.node (Lab.rep α)).par (s₁.node (Lab.rep β))).par (s₀.par s₁)).bg X ρ h')) := by
  let T := rrT α β s₀ s₁
  let M := rrParam α β s₀ s₁ (fresh X T) ρ
  have hM : M.s.Names (paramNames X T) ρ :=
    MShape.cons_names (opn_names_param (Shape.names_node (Shape.names_par_left h)) _)
      (MShape.cons_names (opn_names_param (Shape.names_node (Shape.names_par_right h)) _)
        (MShape.nil_names _ ρ))
  have hE : M.s.E → False := fun
    | .inl e => e.elim
    | .inr (.inl e) => e.elim
    | .inr (.inr e) => e.elim
  exact ⟨(rrRule (isSnd α) (α.chan.name ρ)).ground (M.bg _ ρ hM) (fun e _ => hE e), _, _,
    ⟨_, _, _, _, ⟨isSnd α, α.chan.name ρ, .inr (.inr rfl)⟩, rfl⟩, closeCtx_active _ X,
    redex_eq X ρ T h _ _ M hM (rrRedexIso α β s₀ s₁ hβ hc (fresh X T) ρ),
    reactum_eq X ρ T _ h' _ _ rrInst M hM hE _ (rrEmb_inj α β s₀ s₁ h₀ h₁)
      (rrReactumIso α β s₀ s₁ hβ hc (fresh X T) ρ)⟩

/-! ## Soundness -/

mutual
/-- A body free of `ν` encodes with no edges. -/
theorem edges_resFree : ∀ (p : Proc), p.ResFree → (shapeP p).E → False
  | .nil, _, e => (e : Empty).elim
  | .par p _, h, .inl e => edges_resFree p h.1 e
  | .par _ q, h, .inr e => edges_resFree q h.2 e
  | .res _, h, _ => h.elim
  | .sum m, h, e => edgesS_resFree m h e
  | .rep _ p, h, e => edges_resFree p h e
theorem edgesS_resFree : ∀ (m : Sum), m.ResFree → (shapeS m).E → False
  | .pre _ p, h, e => edges_resFree p h e
  | .plus m _, h, .inl e => edgesS_resFree m h.1 e
  | .plus _ n, h, .inr e => edgesS_resFree n h.2 e
end

theorem Chan.fv_cons (y : Nat) (ρ : Nat → Nat) (k n : Nat) (c : Chan)
    (h : n ∈ c.fv (consEnv y ρ) k) : n = y ∨ n ∈ c.fv ρ (k + 1) := by
  cases c with
  | free m => exact .inr h
  | bound i =>
      show n = y ∨ n ∈ (if i < k + 1 then [] else [ρ (i - (k + 1))])
      have h' : n ∈ (if i < k then [] else [consEnv y ρ (i - k)]) := h
      by_cases hik : i < k
      · rw [if_pos hik] at h'; exact absurd h' List.not_mem_nil
      · rw [if_neg hik] at h'
        have hn := List.mem_singleton.mp h'
        cases hd : i - k with
        | zero => rw [hd] at hn; exact .inl hn
        | succ j =>
            rw [hd] at hn
            have hlt : ¬ i < k + 1 := fun hl =>
              Nat.succ_ne_zero j (hd.symm.trans (Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ hl)))
            rw [if_neg hlt, Nat.sub_succ, hd]
            exact .inr (List.mem_singleton.mpr hn)

mutual
theorem Proc.fn_cons (y : Nat) (ρ : Nat → Nat) : ∀ (p : Proc) (k n : Nat),
    n ∈ p.fn (consEnv y ρ) k → n = y ∨ n ∈ p.fn ρ (k + 1)
  | .nil, _, _, h => absurd h List.not_mem_nil
  | .par p q, k, n, h => by
      rcases List.mem_append.mp h with h | h
      · exact (Proc.fn_cons y ρ p k n h).imp_right (List.mem_append_left _)
      · exact (Proc.fn_cons y ρ q k n h).imp_right (List.mem_append_right _)
  | .res p, k, n, h => Proc.fn_cons y ρ p (k + 1) n h
  | .sum m, k, n, h => Sum.fn_cons y ρ m k n h
  | .rep α p, k, n, h => by
      rcases List.mem_append.mp h with h | h
      · exact (Chan.fv_cons y ρ k n α.chan h).imp_right (List.mem_append_left _)
      · exact (Proc.fn_cons y ρ p k n h).imp_right (List.mem_append_right _)
theorem Sum.fn_cons (y : Nat) (ρ : Nat → Nat) : ∀ (m : Sum) (k n : Nat),
    n ∈ m.fn (consEnv y ρ) k → n = y ∨ n ∈ m.fn ρ (k + 1)
  | .pre α p, k, n, h => by
      rcases List.mem_append.mp h with h | h
      · exact (Chan.fv_cons y ρ k n α.chan h).imp_right (List.mem_append_left _)
      · exact (Proc.fn_cons y ρ p k n h).imp_right (List.mem_append_right _)
  | .plus m m', k, n, h => by
      rcases List.mem_append.mp h with h | h
      · exact (Sum.fn_cons y ρ m k n h).imp_right (List.mem_append_left _)
      · exact (Sum.fn_cons y ρ m' k n h).imp_right (List.mem_append_right _)
end

/-- Under a `ν`, with the binder named `y`. -/
theorem NamesIn.res_cons {X : NameSet Nat} {ρ : Nat → Nat} {p : Proc} (y : Nat)
    (h : NamesIn X.names ρ (.res p)) :
    NamesIn (NameSet.union X (NameSet.singleton y)).names (consEnv y ρ) p := by
  intro n hn
  rcases Proc.fn_cons y ρ p 0 n hn with rfl | hn
  · exact NameSet.mem_union_right (List.mem_singleton_self _)
  · exact NameSet.mem_union_left (h n hn)

theorem NamesIn.par_left {X : List Nat} {ρ : Nat → Nat} {p q : Proc} (h : NamesIn X ρ (.par p q)) :
    NamesIn X ρ p := fun n hn => h n (List.mem_append_left _ hn)

theorem NamesIn.par_right {X : List Nat} {ρ : Nat → Nat} {p q : Proc} (h : NamesIn X ρ (.par p q)) :
    NamesIn X ρ q := fun n hn => h n (List.mem_append_right _ hn)

/-- **Soundness: every reduction of the fragment is a reaction of the
    encodings**, for every name set and environment. -/
theorem red_sound {p q : Proc} (h : Red p q) : ∀ (X : NameSet Nat) (ρ : Nat → Nat), p.WF →
    (hp : NamesIn X.names ρ p) → React ccsRules (agent X ρ p hp) (agent X ρ q (NamesIn.of_red h hp)) := by
  induction h with
  | @comm α p m β q n h₁ h₂ hβ =>
      intro X ρ _ hp
      subst hβ
      obtain ⟨R₁, ⟨e₁⟩⟩ := inSum_iso h₁
      obtain ⟨R₂, ⟨e₂⟩⟩ := inSum_iso h₂
      have e := Iso.par (Iso.node' Lab.alt.lab e₁) (Iso.node' Lab.alt.lab e₂)
      have hT := e.names (names_of X ρ _ hp)
      rw [show agent X ρ _ hp = _ from Abstract.sound (e.equiv (names_of X ρ _ hp) hT)]
      exact react_ss X ρ α (co α) _ _ _ _ (isSnd_co α) (Locus.CCSFull.chan_co α) hT _
  | @repSum α p β q n h₂ hβ =>
      intro X ρ hw hp
      subst hβ
      obtain ⟨R₂, ⟨e₂⟩⟩ := inSum_iso h₂
      have e := Iso.par (Iso.refl ((shapeP p).node (Lab.rep α))) (Iso.node' Lab.alt.lab e₂)
      have hT := e.names (names_of X ρ _ hp)
      rw [show agent X ρ _ hp = _ from Abstract.sound (e.equiv (names_of X ρ _ hp) hT)]
      exact react_rs X ρ α (co α) _ _ _ (isSnd_co α) (Locus.CCSFull.chan_co α) (edges_resFree _ hw.1) hT _
  | @repRep α p β q hβ =>
      intro X ρ hw hp
      subst hβ
      exact react_rr X ρ α (co α) _ _ (isSnd_co α) (Locus.CCSFull.chan_co α) (edges_resFree _ hw.1)
        (edges_resFree _ hw.2) _ _
  | @parL p p' q h ih =>
      intro X ρ hw hp
      have hp₁ := NamesIn.par_left hp
      have hq := NamesIn.par_right hp
      have hp₁' := NamesIn.of_red h hp₁
      rw [show agent X ρ _ hp = _ from par_mk X ρ (shapeP p) (shapeP q) (names_of X ρ p hp₁)
          (names_of X ρ q hq),
        show agent X ρ (.par p' q) (NamesIn.of_red (.parL q h) hp) = _ from
          par_mk X ρ (shapeP p') (shapeP q) (names_of X ρ p' hp₁')
          (names_of X ρ q hq)]
      exact React.comp_mk (ih X ρ hw.1 hp₁) _ (Shape.ctx_active _ _ _ _)
  | @res p p' h ih =>
      intro X ρ hw hp
      let y := above X.names
      have hp₁ := NamesIn.res_cons y hp
      have hp₁' := NamesIn.of_red h hp₁
      rw [show agent X ρ _ hp = _ from res_mk X ρ (shapeP p) y (above_not_mem X)
          (names_of X ρ _ hp) (names_of _ _ p hp₁),
        show agent X ρ (.res p') (NamesIn.of_red (.res h) hp) = _ from
          res_mk X ρ (shapeP p') y (above_not_mem X)
          (names_of X ρ _ (NamesIn.of_red (.res h) hp)) (names_of _ _ p' hp₁')]
      exact React.comp_mk (ih _ _ hw hp₁) _ (closeCtx_active _ X)
  | @struct p p' q' q h₁ h₂ h₃ ih =>
      intro X ρ hw hp
      have hp' := NamesIn.of_sc h₁ hp
      rw [sc_sound h₁ hp, ← sc_sound h₃ (NamesIn.of_red h₂ hp')]
      exact ih X ρ ((Locus.CCSFull.SC.wf_iff h₁).mp hw) hp'

end Bigraph.CCSFull

/-! ## Axiom bounds -/

