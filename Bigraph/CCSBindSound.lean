/-
  **The CCS check, stage 2, soundness**: every reduction of every process
  (no `WF`) is a reaction of the second encoding, under the ground rules
  that copy bound edges (`PRule.rulesB`, `Bigraph/Binding.lean`).

  A parameter now keeps its edges: each is bound by a `nu` node in its
  region, and the instance copies it with the region.  So nothing is
  opened into fresh names, and the context of a rule instance is the
  identity, up to a face that is the same set of names.  Only the dangling
  indices of a component, named by the environment, are closed into names
  first (`Shape.cls`).
-/
import Bigraph.CCSBind
import Bigraph.CCSFullSound

set_option autoImplicit false

namespace Bigraph.CCSFull

open Bigraph Bg
open Bigraph.Shapes hiding Chan
open Locus.CCSFull (Chan Act Proc Sum SC SCS Red InSum co NamesIn)

/-! ## Bound edges -/

mutual
/-- **The encoding binds every edge.** -/
theorem bound_shapeB : ∀ p : Proc, (shapeB p).Bound
  | .nil => Shape.Bound.empty
  | .par p q => (bound_shapeB p).par (bound_shapeB q)
  | .res p => (bound_shapeB p).nu
  | .sum m => (bound_shapeBS m).node Lab.alt.lab (fun i => i.elim0)
  | .rep α p => (bound_shapeB p).node (Lab.rep α).lab (fun _ => by cases α <;> rfl)
theorem bound_shapeBS : ∀ m : Sum, (shapeBS m).Bound
  | .pre α p => (bound_shapeB p).node (Lab.pre α).lab (fun _ => by cases α <;> rfl)
  | .plus m n => (bound_shapeBS m).par (bound_shapeBS n)
end

/-- Whether a port binds depends on its control only: CCS's `ob` reads no
    port index. -/
theorem ob_congr {c c' : Ctl} (h : c = c') (i : Fin (sig.ar c)) (j : Fin (sig.ar c')) :
    ob c i = ob c' j := by
  subst h; cases c <;> rfl

/-! ## A rule instance from two isomorphisms -/

/-- The bigraph-side rule channel's names: `a` among the names. -/
theorem ruleFace_mem {a : Nat} {X : NameSet Nat} (ha : a ∈ X.names) :
    ∀ x, x ∈ (ruleFace a X).names.names ↔ x ∈ X.names := by
  intro x
  constructor
  · intro hx
    rcases NameSet.mem_union.mp hx with hx | hx
    · rw [List.mem_singleton.mp hx]; exact ha
    · exact hx
  · exact fun hx => NameSet.mem_union_right hx

theorem copyB_up_none {m m' : Nat} (a : Nat) (R : SShape sig m') (M : MShape sig m) (ϱ : Fin m' → Fin m)
    (hL : M.Loc) (j : Fin m') (x : M.s.V) (h : M.reg x = ϱ j) (hu : M.s.up x = none) :
    (plug a R (M.copyB ϱ hL)).up (.inl ⟨j, x, h⟩) = (R.site j).map .inr := by
  dsimp only [plug]
  rw [show (M.copyB ϱ hL).s.up ⟨j, x, h⟩ = none from M.liftUp_none ϱ j h hu]
  rfl

theorem copyB_up_some {m m' : Nat} (a : Nat) (R : SShape sig m') (M : MShape sig m) (ϱ : Fin m' → Fin m)
    (hL : M.Loc) (j : Fin m') (x : M.s.V) (h : M.reg x = ϱ j) {u : M.s.V}
    (hu : M.s.up x = some u) :
    (plug a R (M.copyB ϱ hL)).up (.inl ⟨j, x, h⟩) = some (.inl ⟨j, u, (M.reg_up hu).trans h⟩) := by
  dsimp only [plug]
  rw [show (M.copyB ϱ hL).s.up ⟨j, x, h⟩ = some ⟨j, u, (M.reg_up hu).trans h⟩ from
    M.liftUp_some ϱ j h hu]

/-- **The ground rules of the second encoding**: the three rules, for
    every binding-discrete parameter. -/
def ccsRulesB : Rules sig Nat :=
  PRule.rulesB ob (fun P => ∃ b a, P = ssRule b a ∨ P = rsRule b a ∨ P = rrRule b a)

/-- **A reaction from two isomorphisms**: a component that, its dangling
    indices named, is a rule plugged with a parameter, reacts to a
    component that is the reactum plugged with the parameter copied. -/
theorem react_of_iso {m m' : Nat} (X : NameSet Nat) (ρ : Nat → Nat) (a : Nat) (ha : a ∈ X.names)
    (R : SShape sig m) (R' : SShape sig m') (ϱ : Fin m' → Fin m)
    (hfam : ∃ b a', ({ redex := R.bg a, reactum := R'.bg a, ϱ := ϱ } : PRule sig Nat) = ssRule b a' ∨
      ({ redex := R.bg a, reactum := R'.bg a, ϱ := ϱ } : PRule sig Nat) = rsRule b a' ∨
      ({ redex := R.bg a, reactum := R'.bg a, ϱ := ϱ } : PRule sig Nat) = rrRule b a')
    (M : MShape sig m) (hL : M.Loc) (hB : M.s.Bound) (hM : M.s.Names X ρ)
    (T T' : Shape sig) (h : T.Names X ρ) (h' : T'.Names X ρ)
    (e : Iso (T.cls ρ) (plug a R M)) (e' : Iso (T'.cls ρ) (plug a R' (M.copyB ϱ hL))) :
    React ccsRulesB (Abstract.mk (T.bg X ρ h)) (Abstract.mk (T'.bg X ρ h')) := by
  let P : PRule sig Nat := { redex := R.bg a, reactum := R'.bg a, ϱ := ϱ }
  let d := M.bg X ρ hM
  let hb := M.bdiscrete hL hB X ρ hM
  have hmem := ruleFace_mem ha
  have hT : (T.cls ρ).Names (ruleFace a X).names ρ :=
    Shape.names_mono (Shape.cls_names h ρ) (fun x hx => (hmem x).mpr hx)
  have hT' : (T'.cls ρ).Names (ruleFace a X).names ρ :=
    Shape.names_mono (Shape.cls_names h' ρ) (fun x hx => (hmem x).mpr hx)
  have hP := e.names hT
  have hP' := e'.names hT'
  refine ⟨P.groundB d hb, ruleFace a X, id' sig (ruleFace a X), ⟨P, X, d, hb, hfam, rfl⟩,
    active_id _, ?_, ?_⟩
  · refine (Shape.cls_mk T ⟨1, X⟩ ρ ρ (fun _ => 0) h (Shape.cls_names h ρ)).trans ?_
    refine (Shape.face_mk (T.cls ρ) (J := ruleFace a X) (J' := ⟨1, X⟩) rfl hmem ρ
      (fun _ => ⟨0, Nat.one_pos⟩) hT (Shape.cls_names h ρ)).symm.trans ?_
    refine (Abstract.sound (e.equivR (stop := fun _ => ⟨0, Nat.one_pos⟩)
      (ttop := fun _ => ⟨0, Nat.one_pos⟩) (fun _ => rfl) hT hP)).trans ?_
    refine (plug_mk a R M X ρ hM hP).symm.trans ?_
    exact (Abstract.id_comp _).symm
  · refine (Shape.cls_mk T' ⟨1, X⟩ ρ ρ (fun _ => 0) h' (Shape.cls_names h' ρ)).trans ?_
    refine (Shape.face_mk (T'.cls ρ) (J := ruleFace a X) (J' := ⟨1, X⟩) rfl hmem ρ
      (fun _ => ⟨0, Nat.one_pos⟩) hT' (Shape.cls_names h' ρ)).symm.trans ?_
    refine (Abstract.sound (e'.equivR (stop := fun _ => ⟨0, Nat.one_pos⟩)
      (ttop := fun _ => ⟨0, Nat.one_pos⟩) (fun _ => rfl) hT' hP')).trans ?_
    refine (plug_mk a R' (M.copyB ϱ hL) X ρ (MShape.copyB_names ϱ M hL hM) hP').symm.trans ?_
    refine (Abstract.mk_comp_right _ (MShape.instB_mk ϱ M hL hB X ρ hM)).symm.trans ?_
    exact (Abstract.id_comp _).symm

/-! ## Two sums -/

theorem Ref.cls_ofChan_mapE1 {E F H : Type} (ρ : Nat → Nat) (c : Chan) (f : E → F) (h : F → H) :
    (((Ref.ofChan c.toS : Ref E).mapE f).cls ρ).mapE h = .free (c.name ρ) := by
  cases c <;> rfl

theorem Ref.cls_ofChan_mapE2 {E F G H : Type} (ρ : Nat → Nat) (c : Chan) (f : E → F) (g : F → G)
    (h : G → H) : ((((Ref.ofChan c.toS : Ref E).mapE f).mapE g).cls ρ).mapE h = .free (c.name ρ) := by
  cases c <;> rfl

section SSB

variable (α β : Act) (s₀ s₁ s₂ s₃ : Shape sig)

/-- **The redex instance is the process**, its dangling indices named. -/
def ssRedexIsoB (hβ : isSnd β = !isSnd α) (hc : β.chan = α.chan) (ρ : Nat → Nat) :
    Iso ((ssT α β s₀ s₁ s₂ s₃).cls ρ)
      (plug (α.chan.name ρ) (ssRedex (isSnd α)) (ssParamB (s₀.cls ρ) (s₁.cls ρ) (s₂.cls ρ) (s₃.cls ρ))) where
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
  eto := fun
    | .inl (.inl e) => .inl e
    | .inl (.inr e) => .inr (.inl e)
    | .inr (.inl e) => .inr (.inr (.inl e))
    | .inr (.inr e) => .inr (.inr (.inr (.inl e)))
  efro := fun
    | .inl e => .inl (.inl e)
    | .inr (.inl e) => .inl (.inr e)
    | .inr (.inr (.inl e)) => .inr (.inl e)
    | .inr (.inr (.inr (.inl e))) => .inr (.inr e)
    | .inr (.inr (.inr (.inr e))) => e.elim
  eleft := fun
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl
  eright := fun
    | .inl _ => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr (.inl _)) => rfl
    | .inr (.inr (.inr (.inl _))) => rfl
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
        dsimp only [ssT, Shape.cls, Shape.par, Shape.node, plug, ssParamB, MShape.cons, ssRedex]
        cases s₀.up v <;> rfl
    | .inl (some (.inr v)) => by
        dsimp only [ssT, Shape.cls, Shape.par, Shape.node, plug, ssParamB, MShape.cons, ssRedex]
        cases s₁.up v <;> rfl
    | .inr none => rfl
    | .inr (some (.inl none)) => rfl
    | .inr (some (.inl (some v))) => by
        dsimp only [ssT, Shape.cls, Shape.par, Shape.node, plug, ssParamB, MShape.cons, ssRedex]
        cases s₂.up v <;> rfl
    | .inr (some (.inr v)) => by
        dsimp only [ssT, Shape.cls, Shape.par, Shape.node, plug, ssParamB, MShape.cons, ssRedex]
        cases s₃.up v <;> rfl
  port_eq := fun
    | .inl none, i, _, _ => i.elim0
    | .inl (some (.inl none)), _, _, _ => (Ref.cls_ofChan_mapE2 _ _ _ _ _).symm
    | .inl (some (.inl (some v))), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [ssT, Shape.cls, Shape.par, Shape.node, plug, ssParamB, MShape.cons]
        cases s₀.port v i <;> rfl
    | .inl (some (.inr v)), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [ssT, Shape.cls, Shape.par, Shape.node, plug, ssParamB, MShape.cons]
        cases s₁.port v i <;> rfl
    | .inr none, i, _, _ => i.elim0
    | .inr (some (.inl none)), _, _, _ =>
        (congrArg (fun c : Chan => (Ref.free (c.name ρ) : Ref _)) hc).symm.trans
          (Ref.cls_ofChan_mapE2 _ _ _ _ _).symm
    | .inr (some (.inl (some v))), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [ssT, Shape.cls, Shape.par, Shape.node, plug, ssParamB, MShape.cons]
        cases s₂.port v i <;> rfl
    | .inr (some (.inr v)), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [ssT, Shape.cls, Shape.par, Shape.node, plug, ssParamB, MShape.cons]
        cases s₃.port v i <;> rfl

/-- **The reactum instance is the reduct**, edges copied. -/
def ssReactumIsoB (a : Nat) (ρ : Nat → Nat) :
    Iso ((s₀.par s₂).cls ρ)
      (plug a ssReactum ((ssParamB (s₀.cls ρ) (s₁.cls ρ) (s₂.cls ρ) (s₃.cls ρ)).copyB ssInst
        (ssLoc (s₀.cls ρ) (s₁.cls ρ) (s₂.cls ρ) (s₃.cls ρ)))) where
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
  eto := fun
    | .inl e => ⟨0, .inl e, rfl⟩
    | .inr e => ⟨1, .inr (.inr (.inl e)), rfl⟩
  efro := fun
    | ⟨_, .inl e, _⟩ => .inl e
    | ⟨_, .inr (.inl _), h⟩ => (ssInst_ne_one h).elim
    | ⟨_, .inr (.inr (.inl e)), _⟩ => .inr e
    | ⟨_, .inr (.inr (.inr (.inl _))), h⟩ => (ssInst_ne_three h).elim
    | ⟨_, .inr (.inr (.inr (.inr x))), _⟩ => x.elim
  eleft := fun
    | .inl _ => rfl
    | .inr _ => rfl
  eright := fun
    | ⟨_, .inl _, h⟩ => by obtain rfl := ssInst_eq_zero h; rfl
    | ⟨_, .inr (.inl _), h⟩ => (ssInst_ne_one h).elim
    | ⟨_, .inr (.inr (.inl _)), h⟩ => by obtain rfl := ssInst_eq_two h; rfl
    | ⟨_, .inr (.inr (.inr (.inl _))), h⟩ => (ssInst_ne_three h).elim
    | ⟨_, .inr (.inr (.inr (.inr x))), _⟩ => x.elim
  ctl_eq := fun
    | .inl _ => rfl
    | .inr _ => rfl
  up_eq := fun
    | .inl v => by
        cases hu : s₀.up v with
        | none =>
            refine (copyB_up_none a ssReactum (ssParamB (s₀.cls ρ) (s₁.cls ρ) (s₂.cls ρ) (s₃.cls ρ)) ssInst
              _ 0 (.inl v) rfl (show (s₀.up v).map Sum.inl = none by rw [hu]; rfl)).trans ?_
            show none = ((s₀.up v).map Sum.inl).map _
            rw [hu]; rfl
        | some u =>
            refine (copyB_up_some a ssReactum (ssParamB (s₀.cls ρ) (s₁.cls ρ) (s₂.cls ρ) (s₃.cls ρ)) ssInst
              _ 0 (.inl v) rfl (show (s₀.up v).map Sum.inl = some (.inl u) by rw [hu]; rfl)).trans ?_
            show _ = ((s₀.up v).map Sum.inl).map _
            simp only [hu] <;> rfl
    | .inr v => by
        cases hu : s₂.up v with
        | none =>
            refine (copyB_up_none a ssReactum (ssParamB (s₀.cls ρ) (s₁.cls ρ) (s₂.cls ρ) (s₃.cls ρ)) ssInst
              _ 1 (.inr (.inr (.inl v))) rfl
              (show (((s₂.up v).map Sum.inl).map Sum.inr).map Sum.inr = none by rw [hu]; rfl)).trans ?_
            show none = ((s₂.up v).map Sum.inr).map _
            rw [hu]; rfl
        | some u =>
            refine (copyB_up_some a ssReactum (ssParamB (s₀.cls ρ) (s₁.cls ρ) (s₂.cls ρ) (s₃.cls ρ)) ssInst
              _ 1 (.inr (.inr (.inl v))) rfl
              (show (((s₂.up v).map Sum.inl).map Sum.inr).map Sum.inr = some (.inr (.inr (.inl u)))
                by rw [hu]; rfl)).trans ?_
            show _ = ((s₂.up v).map Sum.inr).map _
            simp only [hu] <;> rfl
  port_eq := fun
    | .inl v, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        refine Ref.mapE_inj (MShape.copyProj_inj _ _ _) _ _ ?_
        refine (Ref.mapE_bind (MShape.copyProj _ _ _) (fun e => ((0 : Fin 2), e)) _ _ ?_).trans ?_
        · intro _ _; rfl
        dsimp only [Shape.cls, Shape.par, ssParamB, MShape.cons]
        cases s₀.port v i <;> rfl
    | .inr v, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        refine Ref.mapE_inj (MShape.copyProj_inj _ _ _) _ _ ?_
        refine (Ref.mapE_bind (MShape.copyProj _ _ _) (fun e => ((1 : Fin 2), e)) _ _ ?_).trans ?_
        · intro _ _; rfl
        dsimp only [Shape.cls, Shape.par, ssParamB, MShape.cons]
        cases s₂.port v i <;> rfl

end SSB

/-! ## A replicated prefix and a sum -/

section RSB

variable (α β : Act) (s₀ s₁ s₂ : Shape sig)

def rsRedexIsoB (hβ : isSnd β = !isSnd α) (hc : β.chan = α.chan) (ρ : Nat → Nat) :
    Iso ((rsT α β s₀ s₁ s₂).cls ρ)
      (plug (α.chan.name ρ) (rsRedex (isSnd α)) (rsParamB (s₀.cls ρ) (s₁.cls ρ) (s₂.cls ρ))) where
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
  eto := fun
    | .inl e => .inl e
    | .inr (.inl e) => .inr (.inl e)
    | .inr (.inr e) => .inr (.inr (.inl e))
  efro := fun
    | .inl e => .inl e
    | .inr (.inl e) => .inr (.inl e)
    | .inr (.inr (.inl e)) => .inr (.inr e)
    | .inr (.inr (.inr e)) => e.elim
  eleft := fun
    | .inl _ => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl
  eright := fun
    | .inl _ => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr (.inl _)) => rfl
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
        dsimp only [rsT, Shape.cls, Shape.par, Shape.node, plug, rsParamB, MShape.cons, rsRedex]
        cases s₀.up v <;> rfl
    | .inr none => rfl
    | .inr (some (.inl none)) => rfl
    | .inr (some (.inl (some v))) => by
        dsimp only [rsT, Shape.cls, Shape.par, Shape.node, plug, rsParamB, MShape.cons, rsRedex]
        cases s₁.up v <;> rfl
    | .inr (some (.inr v)) => by
        dsimp only [rsT, Shape.cls, Shape.par, Shape.node, plug, rsParamB, MShape.cons, rsRedex]
        cases s₂.up v <;> rfl
  port_eq := fun
    | .inl none, _, _, _ => (Ref.cls_ofChan_mapE1 _ _ _ _).symm
    | .inl (some v), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [rsT, Shape.cls, Shape.par, Shape.node, plug, rsParamB, MShape.cons]
        cases s₀.port v i <;> rfl
    | .inr none, i, _, _ => i.elim0
    | .inr (some (.inl none)), _, _, _ =>
        (congrArg (fun c : Chan => (Ref.free (c.name ρ) : Ref _)) hc).symm.trans
          (Ref.cls_ofChan_mapE2 _ _ _ _ _).symm
    | .inr (some (.inl (some v))), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [rsT, Shape.cls, Shape.par, Shape.node, plug, rsParamB, MShape.cons]
        cases s₁.port v i <;> rfl
    | .inr (some (.inr v)), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [rsT, Shape.cls, Shape.par, Shape.node, plug, rsParamB, MShape.cons]
        cases s₂.port v i <;> rfl

/-- **The reactum is the reduct**: the body copied out, with its own
    edges. -/
def rsReactumIsoB (ρ : Nat → Nat) :
    Iso ((((s₀.node (Lab.rep α)).par s₀).par s₁).cls ρ)
      (plug (α.chan.name ρ) (rsReactum (isSnd α))
        ((rsParamB (s₀.cls ρ) (s₁.cls ρ) (s₂.cls ρ)).copyB rsInst (rsLoc (s₀.cls ρ) (s₁.cls ρ) (s₂.cls ρ)))) where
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
  eto := fun
    | .inl (.inl e) => ⟨0, .inl e, rfl⟩
    | .inl (.inr e) => ⟨1, .inl e, rfl⟩
    | .inr e => ⟨2, .inr (.inl e), rfl⟩
  efro := fun
    | ⟨⟨0, _⟩, .inl e, _⟩ => .inl (.inl e)
    | ⟨⟨1, _⟩, .inl e, _⟩ => .inl (.inr e)
    | ⟨⟨2, _⟩, .inl _, h⟩ => (rsInst_ne_two' h rfl).elim
    | ⟨⟨n + 3, hn⟩, _, _⟩ => absurd hn (Nat.not_lt_of_le (Nat.le_add_left 3 n))
    | ⟨_, .inr (.inl e), _⟩ => .inr e
    | ⟨_, .inr (.inr (.inl _)), h⟩ => (rsInst_ne_two h).elim
    | ⟨_, .inr (.inr (.inr x)), _⟩ => x.elim
  eleft := fun
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr _ => rfl
  eright := fun
    | ⟨⟨0, _⟩, .inl _, _⟩ => rfl
    | ⟨⟨1, _⟩, .inl _, _⟩ => rfl
    | ⟨⟨2, _⟩, .inl _, h⟩ => (rsInst_ne_two' h rfl).elim
    | ⟨⟨n + 3, hn⟩, _, _⟩ => absurd hn (Nat.not_lt_of_le (Nat.le_add_left 3 n))
    | ⟨_, .inr (.inl _), h⟩ => by obtain rfl := rsInst_eq_one h; rfl
    | ⟨_, .inr (.inr (.inl _)), h⟩ => (rsInst_ne_two h).elim
    | ⟨_, .inr (.inr (.inr x)), _⟩ => x.elim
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
            refine (copyB_up_none (α.chan.name ρ) (rsReactum (isSnd α)) (rsParamB (s₀.cls ρ) (s₁.cls ρ) (s₂.cls ρ))
              rsInst _ 0 (.inl v) rfl (show (s₀.up v).map Sum.inl = none by rw [hu]; rfl)).trans ?_
            show _ = (((some (s₀.up v)).map Sum.inl).map Sum.inl).map _
            simp only [hu] <;> rfl
        | some u =>
            refine (copyB_up_some (α.chan.name ρ) (rsReactum (isSnd α)) (rsParamB (s₀.cls ρ) (s₁.cls ρ) (s₂.cls ρ))
              rsInst _ 0 (.inl v) rfl (show (s₀.up v).map Sum.inl = some (.inl u) by rw [hu]; rfl)).trans ?_
            show _ = (((some (s₀.up v)).map Sum.inl).map Sum.inl).map _
            simp only [hu] <;> rfl
    | .inl (.inr v) => by
        cases hu : s₀.up v with
        | none =>
            refine (copyB_up_none (α.chan.name ρ) (rsReactum (isSnd α)) (rsParamB (s₀.cls ρ) (s₁.cls ρ) (s₂.cls ρ))
              rsInst _ 1 (.inl v) rfl (show (s₀.up v).map Sum.inl = none by rw [hu]; rfl)).trans ?_
            show _ = (((s₀.up v).map Sum.inr).map Sum.inl).map _
            simp only [hu] <;> rfl
        | some u =>
            refine (copyB_up_some (α.chan.name ρ) (rsReactum (isSnd α)) (rsParamB (s₀.cls ρ) (s₁.cls ρ) (s₂.cls ρ))
              rsInst _ 1 (.inl v) rfl (show (s₀.up v).map Sum.inl = some (.inl u) by rw [hu]; rfl)).trans ?_
            show _ = (((s₀.up v).map Sum.inr).map Sum.inl).map _
            simp only [hu] <;> rfl
    | .inr v => by
        cases hu : s₁.up v with
        | none =>
            refine (copyB_up_none (α.chan.name ρ) (rsReactum (isSnd α)) (rsParamB (s₀.cls ρ) (s₁.cls ρ) (s₂.cls ρ))
              rsInst _ 2 (.inr (.inl v)) rfl (show ((s₁.up v).map Sum.inl).map Sum.inr = none by rw [hu]; rfl)).trans ?_
            show _ = ((s₁.up v).map Sum.inr).map _
            simp only [hu] <;> rfl
        | some u =>
            refine (copyB_up_some (α.chan.name ρ) (rsReactum (isSnd α)) (rsParamB (s₀.cls ρ) (s₁.cls ρ) (s₂.cls ρ))
              rsInst _ 2 (.inr (.inl v)) rfl (show ((s₁.up v).map Sum.inl).map Sum.inr = some (.inr (.inl u))
                by rw [hu]; rfl)).trans ?_
            show _ = ((s₁.up v).map Sum.inr).map _
            simp only [hu] <;> rfl
  port_eq := fun
    | .inl (.inl none), _, _, _ => (Ref.cls_ofChan_mapE2 _ _ _ _ _).symm
    | .inl (.inl (some v)), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        refine Ref.mapE_inj (MShape.copyProj_inj _ _ _) _ _ ?_
        refine (Ref.mapE_bind (MShape.copyProj _ _ _) (fun e => ((0 : Fin 3), e)) _ _ ?_).trans ?_
        · intro _ _; rfl
        dsimp only [Shape.cls, Shape.par, Shape.node, rsParamB, MShape.cons]
        cases s₀.port v i <;> rfl
    | .inl (.inr v), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        refine Ref.mapE_inj (MShape.copyProj_inj _ _ _) _ _ ?_
        refine (Ref.mapE_bind (MShape.copyProj _ _ _) (fun e => ((1 : Fin 3), e)) _ _ ?_).trans ?_
        · intro _ _; rfl
        dsimp only [Shape.cls, Shape.par, Shape.node, rsParamB, MShape.cons]
        cases s₀.port v i <;> rfl
    | .inr v, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        refine Ref.mapE_inj (MShape.copyProj_inj _ _ _) _ _ ?_
        refine (Ref.mapE_bind (MShape.copyProj _ _ _) (fun e => ((2 : Fin 3), e)) _ _ ?_).trans ?_
        · intro _ _; rfl
        dsimp only [Shape.cls, Shape.par, Shape.node, rsParamB, MShape.cons]
        cases s₁.port v i <;> rfl

end RSB

/-! ## Two replicated prefixes -/

section RRB

variable (α β : Act) (s₀ s₁ : Shape sig)

def rrParamB : MShape sig 2 := .cons s₀ (.cons s₁ .nil)

def rrLoc : (rrParamB s₀ s₁).Loc := .cons s₀ (.cons s₁ .nil)

def rrRedexIsoB (hβ : isSnd β = !isSnd α) (hc : β.chan = α.chan) (ρ : Nat → Nat) :
    Iso ((rrT α β s₀ s₁).cls ρ)
      (plug (α.chan.name ρ) (rrRedex (isSnd α)) (rrParamB (s₀.cls ρ) (s₁.cls ρ))) where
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
  eto := fun
    | .inl e => .inl e
    | .inr e => .inr (.inl e)
  efro := fun
    | .inl e => .inl e
    | .inr (.inl e) => .inr e
    | .inr (.inr e) => e.elim
  eleft := fun
    | .inl _ => rfl
    | .inr _ => rfl
  eright := fun
    | .inl _ => rfl
    | .inr (.inl _) => rfl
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
        dsimp only [rrT, Shape.cls, Shape.par, Shape.node, plug, rrParamB, MShape.cons, rrRedex, rrShape]
        cases s₀.up v <;> rfl
    | .inr none => rfl
    | .inr (some v) => by
        dsimp only [rrT, Shape.cls, Shape.par, Shape.node, plug, rrParamB, MShape.cons, rrRedex, rrShape]
        cases s₁.up v <;> rfl
  port_eq := fun
    | .inl none, _, _, _ => (Ref.cls_ofChan_mapE1 _ _ _ _).symm
    | .inl (some v), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [rrT, Shape.cls, Shape.par, Shape.node, plug, rrParamB, MShape.cons]
        cases s₀.port v i <;> rfl
    | .inr none, _, _, _ =>
        (congrArg (fun c : Chan => (Ref.free (c.name ρ) : Ref _)) hc).symm.trans
          (Ref.cls_ofChan_mapE1 _ _ _ _).symm
    | .inr (some v), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        dsimp only [rrT, Shape.cls, Shape.par, Shape.node, plug, rrParamB, MShape.cons]
        cases s₁.port v i <;> rfl

def rrReactumIsoB (hβ : isSnd β = !isSnd α) (hc : β.chan = α.chan) (ρ : Nat → Nat) :
    Iso ((((s₀.node (Lab.rep α)).par (s₁.node (Lab.rep β))).par (s₀.par s₁)).cls ρ)
      (plug (α.chan.name ρ) (rrReactum (isSnd α))
        ((rrParamB (s₀.cls ρ) (s₁.cls ρ)).copyB rrInst (rrLoc (s₀.cls ρ) (s₁.cls ρ)))) where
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
  eto := fun
    | .inl (.inl e) => ⟨0, .inl e, rfl⟩
    | .inl (.inr e) => ⟨1, .inr (.inl e), rfl⟩
    | .inr (.inl e) => ⟨2, .inl e, rfl⟩
    | .inr (.inr e) => ⟨3, .inr (.inl e), rfl⟩
  efro := fun
    | ⟨_, .inr (.inr x), _⟩ => x.elim
    | ⟨⟨n + 4, hn⟩, _, _⟩ => absurd hn (Nat.not_lt_of_le (Nat.le_add_left 4 n))
    | ⟨⟨0, _⟩, .inl e, _⟩ => .inl (.inl e)
    | ⟨⟨2, _⟩, .inl e, _⟩ => .inr (.inl e)
    | ⟨⟨1, _⟩, .inr (.inl e), _⟩ => .inl (.inr e)
    | ⟨⟨3, _⟩, .inr (.inl e), _⟩ => .inr (.inr e)
    | ⟨⟨1, _⟩, .inl _, h⟩ => by cases h
    | ⟨⟨3, _⟩, .inl _, h⟩ => by cases h
    | ⟨⟨0, _⟩, .inr (.inl _), h⟩ => by cases h
    | ⟨⟨2, _⟩, .inr (.inl _), h⟩ => by cases h
  eleft := fun
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl
  eright := fun
    | ⟨_, .inr (.inr x), _⟩ => x.elim
    | ⟨⟨n + 4, hn⟩, _, _⟩ => absurd hn (Nat.not_lt_of_le (Nat.le_add_left 4 n))
    | ⟨⟨0, _⟩, .inl _, _⟩ => rfl
    | ⟨⟨2, _⟩, .inl _, _⟩ => rfl
    | ⟨⟨1, _⟩, .inr (.inl _), _⟩ => rfl
    | ⟨⟨3, _⟩, .inr (.inl _), _⟩ => rfl
    | ⟨⟨1, _⟩, .inl _, h⟩ => by cases h
    | ⟨⟨3, _⟩, .inl _, h⟩ => by cases h
    | ⟨⟨0, _⟩, .inr (.inl _), h⟩ => by cases h
    | ⟨⟨2, _⟩, .inr (.inl _), h⟩ => by cases h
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
            refine (copyB_up_none (α.chan.name ρ) (rrReactum (isSnd α)) (rrParamB (s₀.cls ρ) (s₁.cls ρ))
              rrInst _ 0 (.inl v) rfl (show (s₀.up v).map Sum.inl = none by rw [hu]; rfl)).trans ?_
            show _ = (((some (s₀.up v)).map Sum.inl).map Sum.inl).map _
            simp only [hu] <;> rfl
        | some u =>
            refine (copyB_up_some (α.chan.name ρ) (rrReactum (isSnd α)) (rrParamB (s₀.cls ρ) (s₁.cls ρ))
              rrInst _ 0 (.inl v) rfl (show (s₀.up v).map Sum.inl = some (.inl u) by rw [hu]; rfl)).trans ?_
            show _ = (((some (s₀.up v)).map Sum.inl).map Sum.inl).map _
            simp only [hu] <;> rfl
    | .inl (.inr none) => rfl
    | .inl (.inr (some v)) => by
        cases hu : s₁.up v with
        | none =>
            refine (copyB_up_none (α.chan.name ρ) (rrReactum (isSnd α)) (rrParamB (s₀.cls ρ) (s₁.cls ρ))
              rrInst _ 1 (.inr (.inl v)) rfl
              (show ((s₁.up v).map Sum.inl).map Sum.inr = none by rw [hu]; rfl)).trans ?_
            show _ = (((some (s₁.up v)).map Sum.inr).map Sum.inl).map _
            simp only [hu] <;> rfl
        | some u =>
            refine (copyB_up_some (α.chan.name ρ) (rrReactum (isSnd α)) (rrParamB (s₀.cls ρ) (s₁.cls ρ))
              rrInst _ 1 (.inr (.inl v)) rfl
              (show ((s₁.up v).map Sum.inl).map Sum.inr = some (.inr (.inl u)) by rw [hu]; rfl)).trans ?_
            show _ = (((some (s₁.up v)).map Sum.inr).map Sum.inl).map _
            simp only [hu] <;> rfl
    | .inr (.inl v) => by
        cases hu : s₀.up v with
        | none =>
            refine (copyB_up_none (α.chan.name ρ) (rrReactum (isSnd α)) (rrParamB (s₀.cls ρ) (s₁.cls ρ))
              rrInst _ 2 (.inl v) rfl (show (s₀.up v).map Sum.inl = none by rw [hu]; rfl)).trans ?_
            show _ = (((s₀.up v).map Sum.inl).map Sum.inr).map _
            simp only [hu] <;> rfl
        | some u =>
            refine (copyB_up_some (α.chan.name ρ) (rrReactum (isSnd α)) (rrParamB (s₀.cls ρ) (s₁.cls ρ))
              rrInst _ 2 (.inl v) rfl (show (s₀.up v).map Sum.inl = some (.inl u) by rw [hu]; rfl)).trans ?_
            show _ = (((s₀.up v).map Sum.inl).map Sum.inr).map _
            simp only [hu] <;> rfl
    | .inr (.inr v) => by
        cases hu : s₁.up v with
        | none =>
            refine (copyB_up_none (α.chan.name ρ) (rrReactum (isSnd α)) (rrParamB (s₀.cls ρ) (s₁.cls ρ))
              rrInst _ 3 (.inr (.inl v)) rfl
              (show ((s₁.up v).map Sum.inl).map Sum.inr = none by rw [hu]; rfl)).trans ?_
            show _ = (((s₁.up v).map Sum.inr).map Sum.inr).map _
            simp only [hu] <;> rfl
        | some u =>
            refine (copyB_up_some (α.chan.name ρ) (rrReactum (isSnd α)) (rrParamB (s₀.cls ρ) (s₁.cls ρ))
              rrInst _ 3 (.inr (.inl v)) rfl
              (show ((s₁.up v).map Sum.inl).map Sum.inr = some (.inr (.inl u)) by rw [hu]; rfl)).trans ?_
            show _ = (((s₁.up v).map Sum.inr).map Sum.inr).map _
            simp only [hu] <;> rfl
  port_eq := fun
    | .inl (.inl none), _, _, _ => (Ref.cls_ofChan_mapE2 _ _ _ _ _).symm
    | .inl (.inl (some v)), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        refine Ref.mapE_inj (MShape.copyProj_inj _ _ _) _ _ ?_
        refine (Ref.mapE_bind (MShape.copyProj _ _ _) (fun e => ((0 : Fin 4), e)) _ _ ?_).trans ?_
        · intro _ _; rfl
        dsimp only [Shape.cls, Shape.par, Shape.node, rrParamB, MShape.cons]
        cases s₀.port v i <;> rfl
    | .inl (.inr none), _, _, _ =>
        (congrArg (fun c : Chan => (Ref.free (c.name ρ) : Ref _)) hc).symm.trans
          (Ref.cls_ofChan_mapE2 _ _ _ _ _).symm
    | .inl (.inr (some v)), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        refine Ref.mapE_inj (MShape.copyProj_inj _ _ _) _ _ ?_
        refine (Ref.mapE_bind (MShape.copyProj _ _ _) (fun e => ((1 : Fin 4), e)) _ _ ?_).trans ?_
        · intro _ _; rfl
        dsimp only [Shape.cls, Shape.par, Shape.node, rrParamB, MShape.cons]
        cases s₁.port v i <;> rfl
    | .inr (.inl v), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        refine Ref.mapE_inj (MShape.copyProj_inj _ _ _) _ _ ?_
        refine (Ref.mapE_bind (MShape.copyProj _ _ _) (fun e => ((2 : Fin 4), e)) _ _ ?_).trans ?_
        · intro _ _; rfl
        dsimp only [Shape.cls, Shape.par, Shape.node, rrParamB, MShape.cons]
        cases s₀.port v i <;> rfl
    | .inr (.inr v), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        refine Ref.mapE_inj (MShape.copyProj_inj _ _ _) _ _ ?_
        refine (Ref.mapE_bind (MShape.copyProj _ _ _) (fun e => ((3 : Fin 4), e)) _ _ ?_).trans ?_
        · intro _ _; rfl
        dsimp only [Shape.cls, Shape.par, Shape.node, rrParamB, MShape.cons]
        cases s₁.port v i <;> rfl

end RRB

/-! ## The three reactions -/

/-- **A communication between two sums is a reaction**, whatever the
    continuations hold. -/
theorem react_ssB (X : NameSet Nat) (ρ : Nat → Nat) (α β : Act) (s₀ s₁ s₂ s₃ : Shape sig)
    (hβ : isSnd β = !isSnd α) (hc : β.chan = α.chan)
    (hB₀ : s₀.Bound) (hB₁ : s₁.Bound) (hB₂ : s₂.Bound) (hB₃ : s₃.Bound)
    (h : (ssT α β s₀ s₁ s₂ s₃).Names X ρ) (h' : (s₀.par s₂).Names X ρ) :
    React ccsRulesB (Abstract.mk ((ssT α β s₀ s₁ s₂ s₃).bg X ρ h))
      (Abstract.mk ((s₀.par s₂).bg X ρ h')) := by
  have hA' := Shape.names_node (Shape.names_par_left h)
  have hB' := Shape.names_node (Shape.names_par_right h)
  have ha : α.chan.name ρ ∈ X.names := Chan.toS_name ρ α.chan ▸ Shape.names_top (Shape.names_par_left hA') ⟨0, pre_ar α⟩
  have hM : (ssParamB (s₀.cls ρ) (s₁.cls ρ) (s₂.cls ρ) (s₃.cls ρ)).s.Names X ρ :=
    MShape.cons_names (Shape.cls_names (Shape.names_node (Shape.names_par_left hA')) ρ)
      (MShape.cons_names (Shape.cls_names (Shape.names_par_right hA') ρ)
        (MShape.cons_names (Shape.cls_names (Shape.names_node (Shape.names_par_left hB')) ρ)
          (MShape.cons_names (Shape.cls_names (Shape.names_par_right hB') ρ)
            (MShape.nil_names _ ρ))))
  exact react_of_iso X ρ (α.chan.name ρ) ha (ssRedex (isSnd α)) ssReactum ssInst
    ⟨isSnd α, α.chan.name ρ, .inl rfl⟩ _ (ssLoc _ _ _ _)
    (MShape.bound_cons (hB₀.cls ρ) (MShape.bound_cons (hB₁.cls ρ) (MShape.bound_cons (hB₂.cls ρ)
      (MShape.bound_cons (hB₃.cls ρ) MShape.bound_nil))))
    hM _ _ h h' (ssRedexIsoB α β s₀ s₁ s₂ s₃ hβ hc ρ) (ssReactumIsoB s₀ s₁ s₂ s₃ _ ρ)

/-- **A replicated prefix communicating with a sum is a reaction**: the
    body is copied out with its own private names. -/
theorem react_rsB (X : NameSet Nat) (ρ : Nat → Nat) (α β : Act) (s₀ s₁ s₂ : Shape sig)
    (hβ : isSnd β = !isSnd α) (hc : β.chan = α.chan)
    (hB₀ : s₀.Bound) (hB₁ : s₁.Bound) (hB₂ : s₂.Bound)
    (h : (rsT α β s₀ s₁ s₂).Names X ρ) (h' : (((s₀.node (Lab.rep α)).par s₀).par s₁).Names X ρ) :
    React ccsRulesB (Abstract.mk ((rsT α β s₀ s₁ s₂).bg X ρ h))
      (Abstract.mk ((((s₀.node (Lab.rep α)).par s₀).par s₁).bg X ρ h')) := by
  have hA := Shape.names_par_left h
  have hB' := Shape.names_node (Shape.names_par_right h)
  have ha : α.chan.name ρ ∈ X.names := Chan.toS_name ρ α.chan ▸ Shape.names_top hA ⟨0, rep_ar α⟩
  have hM : (rsParamB (s₀.cls ρ) (s₁.cls ρ) (s₂.cls ρ)).s.Names X ρ :=
    MShape.cons_names (Shape.cls_names (Shape.names_node hA) ρ)
      (MShape.cons_names (Shape.cls_names (Shape.names_node (Shape.names_par_left hB')) ρ)
        (MShape.cons_names (Shape.cls_names (Shape.names_par_right hB') ρ)
          (MShape.nil_names _ ρ)))
  exact react_of_iso X ρ (α.chan.name ρ) ha (rsRedex (isSnd α)) (rsReactum (isSnd α)) rsInst
    ⟨isSnd α, α.chan.name ρ, .inr (.inl rfl)⟩ _ (rsLoc _ _ _)
    (MShape.bound_cons (hB₀.cls ρ) (MShape.bound_cons (hB₁.cls ρ) (MShape.bound_cons (hB₂.cls ρ)
      MShape.bound_nil)))
    hM _ _ h h' (rsRedexIsoB α β s₀ s₁ s₂ hβ hc ρ) (rsReactumIsoB α s₀ s₁ s₂ ρ)

/-- **Two replicated prefixes communicating is a reaction.** -/
theorem react_rrB (X : NameSet Nat) (ρ : Nat → Nat) (α β : Act) (s₀ s₁ : Shape sig)
    (hβ : isSnd β = !isSnd α) (hc : β.chan = α.chan) (hB₀ : s₀.Bound) (hB₁ : s₁.Bound)
    (h : (rrT α β s₀ s₁).Names X ρ)
    (h' : (((s₀.node (Lab.rep α)).par (s₁.node (Lab.rep β))).par (s₀.par s₁)).Names X ρ) :
    React ccsRulesB (Abstract.mk ((rrT α β s₀ s₁).bg X ρ h))
      (Abstract.mk ((((s₀.node (Lab.rep α)).par (s₁.node (Lab.rep β))).par (s₀.par s₁)).bg X ρ h')) := by
  have ha : α.chan.name ρ ∈ X.names := Chan.toS_name ρ α.chan ▸ Shape.names_top (Shape.names_par_left h) ⟨0, rep_ar α⟩
  have hM : (rrParamB (s₀.cls ρ) (s₁.cls ρ)).s.Names X ρ :=
    MShape.cons_names (Shape.cls_names (Shape.names_node (Shape.names_par_left h)) ρ)
      (MShape.cons_names (Shape.cls_names (Shape.names_node (Shape.names_par_right h)) ρ)
        (MShape.nil_names _ ρ))
  exact react_of_iso X ρ (α.chan.name ρ) ha (rrRedex (isSnd α)) (rrReactum (isSnd α)) rrInst
    ⟨isSnd α, α.chan.name ρ, .inr (.inr rfl)⟩ _ (rrLoc _ _)
    (MShape.bound_cons (hB₀.cls ρ) (MShape.bound_cons (hB₁.cls ρ) MShape.bound_nil))
    hM _ _ h h' (rrRedexIsoB α β s₀ s₁ hβ hc ρ) (rrReactumIsoB α β s₀ s₁ hβ hc ρ)

/-! ## Soundness -/

theorem inSum_isoB {α : Act} {p : Proc} {m : Sum} (h : InSum α p m) :
    ∃ R : Shape sig, Nonempty (Iso (shapeBS m) (((shapeB p).node (Lab.pre α)).par R)) := by
  induction h with
  | here => exact ⟨Shape.empty, ⟨(Iso.parNil _).symm⟩⟩
  | left _ ih =>
      obtain ⟨R, ⟨e⟩⟩ := ih
      exact ⟨R.par (shapeBS _), ⟨(Iso.par e (Iso.refl _)).trans (Iso.parAssoc _ _ _)⟩⟩
  | right _ ih =>
      obtain ⟨R, ⟨e⟩⟩ := ih
      exact ⟨(shapeBS _).par R, ⟨(Iso.par (Iso.refl _) e).trans
        (((Iso.parAssoc _ _ _).symm.trans (Iso.par (Iso.parComm _ _) (Iso.refl _))).trans
          (Iso.parAssoc _ _ _))⟩⟩

/-- **`ν p` is `p` beside its binder, in the closing context.** -/
theorem resB_mk (X : NameSet Nat) (ρ : Nat → Nat) (p : Proc) (hp : NamesIn X.names ρ (.res p)) :
    agentB X ρ (.res p) hp =
      Abstract.mk (comp (closeCtx ⟨1, NameSet.union X (NameSet.singleton (above X.names))⟩ X)
        (comp (nuS.ctx _ (consEnv (above X.names) ρ) (nuS_names X ρ (above X.names)))
          ((shapeB p).bg _ (consEnv (above X.names) ρ)
            (namesB_of _ _ p (NamesIn.res_cons (above X.names) hp))))) :=
  (res_mk X ρ ((shapeB p).par nuS) (above X.names) (above_not_mem X) _
    (par_names (namesB_of _ _ p (NamesIn.res_cons (above X.names) hp))
      (nuS_names X ρ (above X.names)))).trans
    (Abstract.mk_comp_right _ (par_mk _ _ (shapeB p) nuS _ _))

/-- **Soundness, stage 2: every reduction of every process is a reaction
    of the encodings**, for every name set and environment.  No fragment:
    restriction may occur anywhere, replicated bodies included. -/
theorem red_soundB {p q : Proc} (h : Red p q) : ∀ (X : NameSet Nat) (ρ : Nat → Nat),
    (hp : NamesIn X.names ρ p) →
      React ccsRulesB (agentB X ρ p hp) (agentB X ρ q (NamesIn.of_red h hp)) := by
  induction h with
  | @comm α p m β q n h₁ h₂ hβ =>
      intro X ρ hp
      subst hβ
      obtain ⟨R₁, ⟨e₁⟩⟩ := inSum_isoB h₁
      obtain ⟨R₂, ⟨e₂⟩⟩ := inSum_isoB h₂
      have e := Iso.par (Iso.node' Lab.alt.lab e₁) (Iso.node' Lab.alt.lab e₂)
      have hT := e.names (namesB_of X ρ _ hp)
      rw [show agentB X ρ _ hp = _ from Abstract.sound (e.equiv (namesB_of X ρ _ hp) hT)]
      exact react_ssB X ρ α (co α) _ _ _ _ (isSnd_co α) (Locus.CCSFull.chan_co α)
        (bound_shapeB p) ((Shape.Bound.iso e₁ (bound_shapeBS m)).par_right)
        (bound_shapeB q) ((Shape.Bound.iso e₂ (bound_shapeBS n)).par_right) hT _
  | @repSum α p β q n h₂ hβ =>
      intro X ρ hp
      subst hβ
      obtain ⟨R₂, ⟨e₂⟩⟩ := inSum_isoB h₂
      have e := Iso.par (Iso.refl ((shapeB p).node (Lab.rep α))) (Iso.node' Lab.alt.lab e₂)
      have hT := e.names (namesB_of X ρ _ hp)
      rw [show agentB X ρ _ hp = _ from Abstract.sound (e.equiv (namesB_of X ρ _ hp) hT)]
      exact react_rsB X ρ α (co α) _ _ _ (isSnd_co α) (Locus.CCSFull.chan_co α)
        (bound_shapeB p) (bound_shapeB q) ((Shape.Bound.iso e₂ (bound_shapeBS n)).par_right) hT _
  | @repRep α p β q hβ =>
      intro X ρ hp
      subst hβ
      exact react_rrB X ρ α (co α) _ _ (isSnd_co α) (Locus.CCSFull.chan_co α)
        (bound_shapeB p) (bound_shapeB q) _ _
  | @parL p p' q h ih =>
      intro X ρ hp
      have hp₁ := NamesIn.par_left hp
      have hq := NamesIn.par_right hp
      have hp₁' := NamesIn.of_red h hp₁
      rw [show agentB X ρ _ hp = _ from par_mk X ρ (shapeB p) (shapeB q) (namesB_of X ρ p hp₁)
          (namesB_of X ρ q hq),
        show agentB X ρ (.par p' q) (NamesIn.of_red (.parL q h) hp) = _ from
          par_mk X ρ (shapeB p') (shapeB q) (namesB_of X ρ p' hp₁') (namesB_of X ρ q hq)]
      exact React.comp_mk (ih X ρ hp₁) _ (Shape.ctx_active _ _ _ _)
  | @res p p' h ih =>
      intro X ρ hp
      rw [resB_mk X ρ p hp, resB_mk X ρ p' (NamesIn.of_red (.res h) hp)]
      exact React.comp_mk (React.comp_mk (ih _ _ (NamesIn.res_cons (above X.names) hp)) _
        (Shape.ctx_active _ _ _ _)) _ (closeCtx_active _ X)
  | @struct p p' q' q h₁ h₂ h₃ ih =>
      intro X ρ hp
      have hp' := NamesIn.of_sc h₁ hp
      rw [sc_soundB h₁ hp, ← sc_soundB h₃ (NamesIn.of_red h₂ hp')]
      exact ih X ρ hp'

/-! ## The second encoding places restriction -/

/-- **The second encoding tells `ν !α.P` from `!α.νP`**: in the first the
    binder is at the top, in the second it is inside the replicated
    prefix. -/
theorem res_rep_agentB_ne (X : NameSet Nat) (ρ : Nat → Nat) (α : Act) (P : Proc)
    (h₁ : NamesIn X.names ρ (.res (.rep α P))) (h₂ : NamesIn X.names ρ (.rep α (.res P))) :
    agentB X ρ (.res (.rep α P)) h₁ ≠ agentB X ρ (.rep α (.res P)) h₂ := by
  intro h
  obtain ⟨v, hc, r, hr⟩ := TopNu.of_mk_eq h.symm ⟨.inr none, rfl, 0, rfl⟩
  rcases v with none | (w | (_ | x))
  · cases α <;> cases hc
  · have hc' : (shapeB P).ctl w = .nu := hc
    cases hr
  · cases hr
  · exact (x : Empty).elim

end Bigraph.CCSFull

/-! ## Axiom bounds -/

