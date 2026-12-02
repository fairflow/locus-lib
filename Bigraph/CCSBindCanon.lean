/-
  **The CCS check, stage 2, completeness: the process side.**  As in
  `Bigraph/CCSFullCanon.lean`, a process is rearranged around the rule's
  positions, and the rearranged process is a rule instance in an explicit
  context.  Two things change.

  The `K` restrictions at the top are `K` edges and `K` binder nodes
  (`nus K`) beside the body (`resNB`); the prenex form itself is stage 1's
  (`pnf`), carried across by `sc_isoB`.

  The canonical instance opens only the edges OUTSIDE the matched
  components (the `K` binders' and those of the rest), and names the
  matched components' dangling indices (`Shape.cls`).  Their own edges are
  kept: each is bound by a `nu` node inside them, so the canonical
  parameter is binding-discrete and the canonical reactum copies them.
  The fresh names depend only on the rest, so the redex and the reduct
  are opened alike and no embedding of edges is needed.
-/
import Bigraph.CCSBindComplete
import Bigraph.CCSFullIff

set_option autoImplicit false

namespace Bigraph.CCSFull

open Bigraph Bg
open Bigraph.Shapes hiding Chan
open Locus.CCSFull (Chan Act Proc Sum SC SCS Red InSum co NamesIn)

/-! ## The binders of the prenex form -/

/-- **The shape of `k` restrictions**: `k` edges, and their `k` binder
    nodes beside the body. -/
def resNB : (k : Nat) → (p : Proc) → Iso (shapeB (Proc.resN k p)) (((shapeB p).par (nus k)).resN k)
  | 0, p => (Iso.parNil (shapeB p)).symm
  | k + 1, p => (Iso.res (Iso.par (resNB k p) (Iso.refl nuS))).trans
      ((Iso.stepNu k _).trans (Iso.resN (k + 1) (Iso.parAssoc _ _ _)))

/-! ## Splitting out the components the rule matched -/

/-- The top node of a component. -/
def compTopB : (c : Comp) → (shapeB (compProc c)).V
  | .inl _ => none
  | .inr _ => none

theorem compTopB_only : ∀ (c : Comp) (x : (shapeB (compProc c)).V),
    (shapeB (compProc c)).up x = none → x = compTopB c
  | .inl _, none, _ => rfl
  | .inl _, some _, h => nomatch h
  | .inr _, none, _ => rfl
  | .inr _, some _, h => nomatch h

/-- A component split out of a body with no restriction at the top. -/
structure STopB (b : Proc) (u : (shapeB b).V) where
  c : Comp
  rest : Proc
  restNT : rest.NoTopRes
  sc : SC b (.par (compProc c) rest)
  iso : Iso (shapeB b) ((shapeB (compProc c)).par (shapeB rest))
  iso_u : iso.to u = .inl (compTopB c)

def splitTopB : (b : Proc) → b.NoTopRes → (u : (shapeB b).V) → (shapeB b).up u = none → STopB b u
  | .nil, _, u, _ => (u : Empty).elim
  | .res _, h, _, _ => h.elim
  | .sum m, _, none, _ =>
      { c := .inl m, rest := .nil, restNT := trivial, sc := (SC.parNil _).symm,
        iso := (Iso.parNil _).symm, iso_u := rfl }
  | .sum _, _, some _, h => nomatch h
  | .rep α q, _, none, _ =>
      { c := .inr (α, q), rest := .nil, restNT := trivial, sc := (SC.parNil _).symm,
        iso := (Iso.parNil _).symm, iso_u := rfl }
  | .rep _ _, _, some _, h => nomatch h
  | .par b₁ b₂, h, .inl u, hu =>
      let s := splitTopB b₁ h.1 u (up_par_inl_none hu)
      { c := s.c, rest := .par s.rest b₂, restNT := ⟨s.restNT, h.2⟩,
        sc := .trans (.parCong s.sc (.refl _)) (.parAssoc _ _ _),
        iso := (Iso.par s.iso (Iso.refl _)).trans (Iso.parAssoc _ _ _),
        iso_u := by
          show Iso.assocTo (Sum.inl (s.iso.to u)) = _
          rw [s.iso_u]; rfl }
  | .par b₁ b₂, h, .inr u, hu =>
      let s := splitTopB b₂ h.2 u (up_par_inr_none hu)
      { c := s.c, rest := .par b₁ s.rest, restNT := ⟨h.1, s.restNT⟩,
        sc := .trans (.parCong (.refl _) s.sc) (.trans (.symm (.parAssoc _ _ _))
          (.trans (.parCong (.parComm _ _) (.refl _)) (.parAssoc _ _ _))),
        iso := (Iso.par (Iso.refl _) s.iso).trans (((Iso.parAssoc _ _ _).symm.trans
          (Iso.par (Iso.parComm _ _) (Iso.refl _))).trans (Iso.parAssoc _ _ _)),
        iso_u := by
          show Iso.assocTo (Sum.map Sum.swap id (Iso.assocFro (Sum.inr (s.iso.to u)))) = _
          rw [s.iso_u]; rfl }

/-- Two components split out, in order. -/
structure STop2B (b : Proc) (u v : (shapeB b).V) where
  c₁ : Comp
  c₂ : Comp
  rest : Proc
  sc : SC b (.par (.par (compProc c₁) (compProc c₂)) rest)
  iso : Iso (shapeB b) (((shapeB (compProc c₁)).par (shapeB (compProc c₂))).par (shapeB rest))
  iso_u : iso.to u = .inl (.inl (compTopB c₁))
  iso_v : iso.to v = .inl (.inr (compTopB c₂))

theorem split2B_notInl {b : Proc} {u v : (shapeB b).V} (s : STopB b u) (hv : (shapeB b).up v = none)
    (hne : u ≠ v) : ∀ a, s.iso.to v ≠ .inl a := by
  intro a ha
  have h1 := s.iso.up_none hv
  rw [ha] at h1
  have h2 := compTopB_only s.c a (up_par_inl_none h1)
  rw [h2, ← s.iso_u] at ha
  exact hne (s.iso.to_inj ha).symm

def split2TopB (b : Proc) (h : b.NoTopRes) (u v : (shapeB b).V) (hu : (shapeB b).up u = none)
    (hv : (shapeB b).up v = none) (hne : u ≠ v) : STop2B b u v :=
  let s₁ := splitTopB b h u hu
  let y := fromInr (s₁.iso.to v) (split2B_notInl s₁ hv hne)
  have hy : s₁.iso.to v = .inr y := (fromInr_spec _ _).symm
  have hyu : (shapeB s₁.rest).up y = none := by
    have h1 := s₁.iso.up_none hv
    rw [hy] at h1
    exact up_par_inr_none h1
  let s₂ := splitTopB s₁.rest s₁.restNT y hyu
  { c₁ := s₁.c, c₂ := s₂.c, rest := s₂.rest,
    sc := .trans s₁.sc (.trans (.parCong (.refl _) s₂.sc) (.symm (.parAssoc _ _ _))),
    iso := s₁.iso.trans ((Iso.par (Iso.refl _) s₂.iso).trans (Iso.parAssoc _ _ _).symm),
    iso_u := by
      show Iso.assocFro (Sum.map id s₂.iso.to (s₁.iso.to u)) = _
      rw [s₁.iso_u]; rfl
    iso_v := by
      show Iso.assocFro (Sum.map id s₂.iso.to (s₁.iso.to v)) = _
      rw [hy]
      show Iso.assocFro (Sum.inr (s₂.iso.to y)) = _
      rw [s₂.iso_u]; rfl }

/-- A summand split out of a sum. -/
structure SSumB (m : Sum) (s : (shapeBS m).V) where
  α : Act
  cont : Proc
  R : Shape sig
  ins : InSum α cont m
  iso : Iso (shapeBS m) (((shapeB cont).node (Lab.pre α)).par R)
  iso_s : iso.to s = .inl none

def splitSumB : (m : Sum) → (s : (shapeBS m).V) → (shapeBS m).up s = none → SSumB m s
  | .pre α p, none, _ => ⟨α, p, Shape.empty, .here, (Iso.parNil _).symm, rfl⟩
  | .pre _ _, some _, h => nomatch h
  | .plus m n, .inl s, h =>
      let r := splitSumB m s (up_par_inl_none h)
      ⟨r.α, r.cont, r.R.par (shapeBS n), .left r.ins,
        (Iso.par r.iso (Iso.refl _)).trans (Iso.parAssoc _ _ _), by
          show Iso.assocTo (Sum.inl (r.iso.to s)) = _
          rw [r.iso_s]; rfl⟩
  | .plus m n, .inr s, h =>
      let r := splitSumB n s (up_par_inr_none h)
      ⟨r.α, r.cont, (shapeBS m).par r.R, .right r.ins,
        (Iso.par (Iso.refl _) r.iso).trans (((Iso.parAssoc _ _ _).symm.trans
          (Iso.par (Iso.parComm _ _) (Iso.refl _))).trans (Iso.parAssoc _ _ _)), by
          show Iso.assocTo (Sum.map Sum.swap id (Iso.assocFro (Sum.inr (r.iso.to s)))) = _
          rw [r.iso_s]; rfl⟩

/-! ## The canonical rule instance -/

section CanonB

variable (X : NameSet Nat) (ρ : Nat → Nat) (Sr : Shape sig) (K : Nat)

theorem to_face {Y : NameSet Nat} (a : Nat) {x : Nat} (hx : x ∈ Y.names) :
    x ∈ (ruleFace a Y).names.names :=
  NameSet.mem_union_right hx

/-- **The canonical context**: the rest, binders included, beside the site,
    every opened name closed. -/
abbrev DcB (hS : (Sr.opn (σSo X Sr K) (ρo X ρ Sr K)).Names (Xo X Sr K) ρ) (a : Nat) :
    Bg sig (ruleFace a (Xo X Sr K)) ⟨1, X⟩ :=
  comp (closeCtx (ruleFace a (Xo X Sr K)) X)
    ((Sr.opn (σSo X Sr K) (ρo X ρ Sr K)).ctxJ (ruleFace a (Xo X Sr K)) (r₁ a (Xo X Sr K)) ρ
      (Shape.names_mono hS (fun _ => to_face a)))

variable (T : Shape sig) (h : (Tc T Sr K).Names X ρ) {m : Nat} (a : Nat) (R : SShape sig m) (M : MShape sig m)
  (hM : M.s.Names (Xo X Sr K) ρ) (e : Iso (T.cls (ρo X ρ Sr K)) (plug a R M))

/-- **The canonical instance**: `ν^K (T | rest)` is the rule `R`, plugged
    with `M`, in the canonical context, by an explicit equivalence. -/
noncomputable def canonEquivB :=
  let J := ruleFace a (Xo X Sr K)
  let hT := Shape.names_mono (names_cutT X ρ Sr K T h ρ) (fun _ => to_face a)
  let hS := Shape.names_mono (names_cutS X ρ Sr K T h ρ) (fun _ => to_face a)
  let hJ1 : (cutShape ρ T Sr K (σo X Sr K)).Names J.names ρ := par_names hT hS
  let i1 := Iso.par e (Iso.refl (Sr.opn (σSo X Sr K) (ρo X ρ Sr K)))
  let hPS := i1.names hJ1
  let hP := Shape.names_par_left hPS
  let inner :=
    (i1.equivR (J := J) (stop := fun _ => r₁ a _) (ttop := fun _ => r₁ a _) (fun _ => rfl) hJ1 hPS).trans
      ((parEquivJ J (r₁ a _) ρ (plug a R M) _ hP hS).trans
        (compCongr (SupportEquiv.refl _) (plugEquiv a R M (Xo X Sr K) ρ hM hP).symm))
  (closeResEquiv X ρ T Sr K (σo X Sr K) J (fresh_mem_face a X (Sr.resN K)) (fresh_not_mem X (Sr.resN K)) h (r₁ a _)
      (fresh_inj X (Sr.resN K)) hJ1).trans
    ((leanCongrI (compCongr (SupportEquiv.refl (closeCtx J X)) inner).toSelfI).trans
      (leanCongrI (assoc (closeCtx J X) _ _).toSelfI))

/-- **It sends the rule's positions to the rule's nodes.** -/
theorem canonEquivB_rN {t : T.V} {r : R.V} (he : e.to t = .inr r) :
    (canonEquivB X ρ Sr K T h a R M hM e).nodeTo (.inl t) =
      rN R a (M.bg (Xo X Sr K) ρ hM) (DcB X ρ Sr K (names_cutS X ρ Sr K T h ρ) a) r := by
  show PlaceGraph.sumAssoc (Sum.inl (Sum.inl ((plugEquiv a R M (Xo X Sr K) ρ hM _).nodeFrom
    (e.to t)))) = _
  rw [he]
  rfl

end CanonB

/-! ## The canonical reactum is the reduct -/

section CanonReactumB

variable {m m' : Nat} (X : NameSet Nat) (ρ : Nat → Nat) (Sr : Shape sig) (K : Nat) (T' : Shape sig)
  (h' : (Tc T' Sr K).Names X ρ) (hS : (Sr.opn (σSo X Sr K) (ρo X ρ Sr K)).Names (Xo X Sr K) ρ)
  (a : Nat) (R' : SShape sig m') (ϱ : Fin m' → Fin m) (M : MShape sig m) (hL : M.Loc) (hB : M.s.Bound)
  (hM : M.s.Names (Xo X Sr K) ρ) (e' : Iso (T'.cls (ρo X ρ Sr K)) (plug a R' (M.copyB ϱ hL)))

include e' in
/-- **The canonical reactum is the reduct**: the parameter copied, bound
    edges and all, in the canonical context. -/
theorem canon_reactumB :
    Abstract.mk ((Tc T' Sr K).bg X ρ h') =
      Abstract.mk (GyB R' ϱ a (M.bg (Xo X Sr K) ρ hM) (M.bdiscrete hL hB (Xo X Sr K) ρ hM)
        (DcB X ρ Sr K hS a)) := by
  let J := ruleFace a (Xo X Sr K)
  have hT := Shape.names_mono (names_cutT X ρ Sr K T' h' ρ) (fun _ => to_face a)
  have hS' := Shape.names_mono hS (fun _ => to_face a)
  have hJ1 : (cutShape ρ T' Sr K (σo X Sr K)).Names J.names ρ := par_names hT hS'
  let i1 := Iso.par e' (Iso.refl (Sr.opn (σSo X Sr K) (ρo X ρ Sr K)))
  have hPS := i1.names hJ1
  have hP := Shape.names_par_left hPS
  refine (close_res X ρ T' Sr K (σo X Sr K) J (fresh_mem_face a X (Sr.resN K)) (fresh_not_mem X (Sr.resN K)) h'
    (r₁ a _) (fresh_inj X (Sr.resN K)) hJ1).trans ?_
  refine (Abstract.mk_comp_right _ (Abstract.sound (i1.equivR (J := J)
    (stop := fun _ => r₁ a _) (ttop := fun _ => r₁ a _) (fun _ => rfl) hJ1 hPS))).trans ?_
  refine (Abstract.mk_comp_right _ (Abstract.sound
    (parEquivJ J (r₁ a _) ρ (plug a R' (M.copyB ϱ hL)) _ hP hS'))).trans ?_
  refine (Abstract.comp_assoc _ _ _).trans ?_
  refine Abstract.mk_comp_right _ ?_
  refine (plug_mk a R' (M.copyB ϱ hL) (Xo X Sr K) ρ (MShape.copyB_names ϱ M hL hM) hP).symm.trans ?_
  exact Abstract.mk_comp_right _ (MShape.instB_mk ϱ M hL hB (Xo X Sr K) ρ hM).symm

end CanonReactumB

end Bigraph.CCSFull

/-! ## Axiom bounds -/

