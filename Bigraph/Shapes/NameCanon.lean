/-
  **The canonical instance of a name-passing rule** (the π-calculus plan,
  round 5), as `Bigraph/CCSBindCanon.lean` builds it for the CCS rules:
  a shape `ν^K (T | rest)` whose matched part `T`, named, is a rule plugged
  with a parameter, is that rule instance in an explicit context (the rest,
  every edge outside `T` opened and closed again), by an equivalence that
  sends the rule's positions to the rule's nodes; and its reactum, the
  parameter copied and renamed, is `ν^K (T′ | rest)`.

  Nothing here is about π: the rule is any `RShape`, the parameter any
  shape parameter with no dangling index, the renaming the rule's own.
-/
import Bigraph.Shapes.NameComplete

set_option autoImplicit false

namespace Bigraph.Shapes

open Bigraph Bg

variable {C : Type} {S : Sig C} [NoAtomic S] [Binder S]

/-! ## The canonical context over a face of slots -/

section CanonN

variable (X : NameSet Nat) (ρ : Nat → Nat) (Sr : Shape S) (K : Nat)

theorem to_faceN {k : Nat} (nm : Fin k → Nat) {Y : NameSet Nat} {x : Nat} (hx : x ∈ Y.names) :
    x ∈ (nFace nm Y).names.names :=
  NameSet.mem_union_right hx

omit [NoAtomic S] [Binder S] in
theorem fresh_mem_faceN {k : Nat} (nm : Fin k → Nat) (X : NameSet Nat) (T : Shape S) (e : T.E) :
    fresh X T e ∈ (nFace nm (paramNames X T)).names.names :=
  NameSet.mem_union_right (fresh_mem_param X T e)

abbrev rN₁ {k : Nat} (nm : Fin k → Nat) (Y : NameSet Nat) : Fin (nFace nm Y).width :=
  ⟨0, Nat.one_pos⟩

/-- **The canonical context**: the rest, binders included, beside the site,
    every opened name closed, over the face of the rule's slots. -/
abbrev DcN (hS : (Sr.opn (σSo X Sr K) (ρo X ρ Sr K)).Names (Xo X Sr K) ρ) {k : Nat}
    (nm : Fin k → Nat) : Bg S (nFace nm (Xo X Sr K)) ⟨1, X⟩ :=
  comp (closeCtx (nFace nm (Xo X Sr K)) X)
    ((Sr.opn (σSo X Sr K) (ρo X ρ Sr K)).ctxJ (nFace nm (Xo X Sr K)) (rN₁ nm _) ρ
      (Shape.names_mono hS (fun _ => to_faceN nm)))

/-- **The canonical occurrence**: the rule's names, the parameter of `M`,
    the canonical context. -/
noncomputable def canonOcc (hS : (Sr.opn (σSo X Sr K) (ρo X ρ Sr K)).Names (Xo X Sr K) ρ)
    {m k l : Nat} (R : RShape S m k l) (l' : Nat) (nm : Fin k → Nat) (zn : Fin l → Nat)
    (hz : ∀ s t, zn s = zn t → s = t) (zn' : Fin l' → Nat) (hz' : ∀ s t, zn' s = zn' t → s = t)
    (hX : ∀ s, zn s ∉ (Xo X Sr K).names) (hX' : ∀ s, zn' s ∉ (Xo X Sr K).names)
    (M : MShape S m) (hL : M.Loc) (hB : M.s.Bound)
    (hM : M.s.Names (NameSet.union (innN zn hz) (Xo X Sr K)) ρ) : OccN R l' where
  nm := nm
  zn := zn
  hz := hz
  zn' := zn'
  hz' := hz'
  X := Xo X Sr K
  hX := hX
  hX' := hX'
  d := M.bg _ ρ hM
  hb := M.bdiscrete hL hB _ ρ hM
  K := ⟨1, X⟩
  D := DcN X ρ Sr K hS nm

variable (T : Shape S) (h : (Tc T Sr K).Names X ρ) {m k l : Nat} (R : RShape S m k l)
  (nm : Fin k → Nat) (zn : Fin l → Nat) (hz : ∀ s t, zn s = zn t → s = t)
  (hX : ∀ s, zn s ∉ (Xo X Sr K).names) (M : MShape S m)
  (hM : M.s.Names (NameSet.union (innN zn hz) (Xo X Sr K)) ρ) (hnd : M.NoDang)
  (e : Iso (T.cls (ρo X ρ Sr K)) (plugN R nm zn M))

/-- **The canonical instance**: `ν^K (T | rest)` is the rule `R`, plugged
    with `M`, in the canonical context, by an explicit equivalence. -/
noncomputable def canonEquivN :=
  let J := nFace nm (Xo X Sr K)
  let hT := Shape.names_mono (names_cutT X ρ Sr K T h ρ) (fun _ => to_faceN nm)
  let hS := Shape.names_mono (names_cutS X ρ Sr K T h ρ) (fun _ => to_faceN nm)
  let hJ1 : (cutShape ρ T Sr K (σo X Sr K)).Names J.names ρ := par_names hT hS
  let i1 := Iso.par e (Iso.refl (Sr.opn (σSo X Sr K) (ρo X ρ Sr K)))
  let hPS := i1.names hJ1
  let hP := Shape.names_par_left hPS
  let inner :=
    (i1.equivR (J := J) (stop := fun _ => rN₁ nm _) (ttop := fun _ => rN₁ nm _) (fun _ => rfl)
      hJ1 hPS).trans
      ((parEquivJ J (rN₁ nm _) ρ (plugN R nm zn M) _ hP hS).trans
        (compCongr (SupportEquiv.refl _)
          (plugEquivN R nm zn hz (Xo X Sr K) hX M ρ hM hnd hP).symm))
  (closeResEquiv X ρ T Sr K (σo X Sr K) J (fresh_mem_faceN nm X (Sr.resN K))
      (fresh_not_mem X (Sr.resN K)) h (rN₁ nm _) (fresh_inj X (Sr.resN K)) hJ1).trans
    ((leanCongrI (compCongr (SupportEquiv.refl (closeCtx J X)) inner).toSelfI).trans
      (leanCongrI (assoc (closeCtx J X) _ _).toSelfI))

/-- **It sends the rule's positions to the rule's nodes.** -/
theorem canonEquivN_rN {l' : Nat} (zn' : Fin l' → Nat) (hz' : ∀ s t, zn' s = zn' t → s = t)
    (hX' : ∀ s, zn' s ∉ (Xo X Sr K).names) (hL : M.Loc) (hB : M.s.Bound) {t : T.V} {r : R.V}
    (he : e.to t = .inr r) :
    (canonEquivN X ρ Sr K T h R nm zn hz hX M hM hnd e).nodeTo (.inl t) =
      (canonOcc X ρ Sr K (names_cutS X ρ Sr K T h ρ) R l' nm zn hz zn' hz' hX hX' M hL hB hM).rN r := by
  show PlaceGraph.sumAssoc (Sum.inl (Sum.inl
    ((plugEquivN R nm zn hz (Xo X Sr K) hX M ρ hM hnd _).nodeFrom (e.to t)))) = _
  rw [he]
  rfl

end CanonN

/-! ## The canonical reactum is the reduct -/

section CanonReactumN

variable {m m' k l l' : Nat} (X : NameSet Nat) (ρ : Nat → Nat) (Sr : Shape S) (K : Nat) (T' : Shape S)
  (h' : (Tc T' Sr K).Names X ρ) (hS : (Sr.opn (σSo X Sr K) (ρo X ρ Sr K)).Names (Xo X Sr K) ρ)
  (R : RShape S m k l) (R' : RShape S m' k l') (ϱ : Fin m' → Fin m) (η : Fin m' → Fin l → Fin l')
  (nm : Fin k → Nat) (zn : Fin l → Nat) (hz : ∀ s t, zn s = zn t → s = t)
  (zn' : Fin l' → Nat) (hz' : ∀ s t, zn' s = zn' t → s = t)
  (hX : ∀ s, zn s ∉ (Xo X Sr K).names) (hX' : ∀ s, zn' s ∉ (Xo X Sr K).names)
  (M : MShape S m) (hL : M.Loc) (hB : M.s.Bound)
  (hM : M.s.Names (NameSet.union (innN zn hz) (Xo X Sr K)) ρ) (hnd : M.NoDang)
  (e' : Iso (T'.cls (ρo X ρ Sr K)) (plugN R' nm zn' (M.copyR ϱ hL (renN zn zn' η))))

include hnd e' in
/-- **The canonical reactum is the reduct**: the parameter copied, bound
    edges and all, its inner names renamed, in the canonical context. -/
theorem canon_reactumN :
    Abstract.mk ((Tc T' Sr K).bg X ρ h') =
      Abstract.mk ((canonOcc X ρ Sr K hS R l' nm zn hz zn' hz' hX hX' M hL hB hM).Gy R' ϱ η) := by
  let J := nFace nm (Xo X Sr K)
  have hrn : ∀ j n, n ∈ (NameSet.union (innN zn hz) (Xo X Sr K)).names →
      renN zn zn' η j n ∈ (NameSet.union (innN zn' hz') (Xo X Sr K)).names :=
    fun j n hn => renN_mem zn hz zn' hz' η (Xo X Sr K) j n hn
  have hT := Shape.names_mono (names_cutT X ρ Sr K T' h' ρ) (fun _ => to_faceN nm)
  have hS' := Shape.names_mono hS (fun _ => to_faceN nm)
  have hJ1 : (cutShape ρ T' Sr K (σo X Sr K)).Names J.names ρ := par_names hT hS'
  let i1 := Iso.par e' (Iso.refl (Sr.opn (σSo X Sr K) (ρo X ρ Sr K)))
  have hPS := i1.names hJ1
  have hP := Shape.names_par_left hPS
  refine (close_res X ρ T' Sr K (σo X Sr K) J (fresh_mem_faceN nm X (Sr.resN K))
    (fresh_not_mem X (Sr.resN K)) h' (rN₁ nm _) (fresh_inj X (Sr.resN K)) hJ1).trans ?_
  refine (Abstract.mk_comp_right _ (Abstract.sound (i1.equivR (J := J)
    (stop := fun _ => rN₁ nm _) (ttop := fun _ => rN₁ nm _) (fun _ => rfl) hJ1 hPS))).trans ?_
  refine (Abstract.mk_comp_right _ (Abstract.sound
    (parEquivJ J (rN₁ nm _) ρ (plugN R' nm zn' (M.copyR ϱ hL (renN zn zn' η))) _ hP hS'))).trans ?_
  refine (Abstract.comp_assoc _ _ _).trans ?_
  refine Abstract.mk_comp_right _ ?_
  refine (plug_mkN R' nm zn' hz' (Xo X Sr K) hX' (M.copyR ϱ hL (renN zn zn' η)) ρ
    (MShape.copyR_names ϱ M hL (renN zn zn' η) hM hnd hrn)
    (MShape.copyR_noDang ϱ M hL _ hnd) hP).symm.trans ?_
  exact Abstract.mk_comp_right _ (MShape.instR_mk ϱ M hL hB _ _ ρ hM hnd (renN zn zn' η) hrn).symm

end CanonReactumN

/-! ## The frame of completeness for name-passing rules -/

/-- **The frame of completeness.**  Given a shape rearranged as
    `ν^K (T | rest)` by `e₃`, `T` named being a name-passing rule plugged
    with `M` (by `e`), and the rule's nodes in a given occurrence `o`
    landing, through the given equivalence and `e₃`, on the positions `e`
    sends to them, the given reactum is the canonical one, which is
    `ν^K (T′ | rest)`. -/
theorem frameN {m m' k l l' : Nat} (R : RShape S m k l) (hsite : ∀ j, ∃ r, R.site j = some r)
    (hinj : ∀ j j' r, R.site j = some r → R.site j' = some r → j = j')
    (R' : RShape S m' k l') (ϱ : Fin m' → Fin m) (η : Fin m' → Fin l → Fin l')
    (hre : ∀ e : R.E, ∃ (r : R.V) (i : Fin (S.ar (R.ctl r))), R.port r i = .inl e)
    (hinE : ∀ s : Fin l, ∃ e, R.inner s = .inl e)
    (hinI : ∀ s s' : Fin l, R.inner s = R.inner s' → s = s')
    (hrt : ∀ t : Fin k, ∃ (r : R.V) (i : Fin (S.ar (R.ctl r))), R.port r i = .inr t)
    (rtop : R.V) (htop : R.up rtop = none)
    (X : NameSet Nat) (ρ : Nat → Nat) (s : Shape S) (hs : s.Names X ρ) (o : OccN R l')
    {ι : IfaceIso (Iface.origin : Iface Nat) Iface.origin} {κ : IfaceIso ⟨1, X⟩ o.K}
    (φ : SupportEquivI ι κ (s.bg X ρ hs).lean o.Gx.lean) (hι : ι.Keeps) (hκ : κ.Keeps)
    (T Sr : Shape S) (K : Nat) (e₃ : Iso s (Tc T Sr K))
    (nm₀ : Fin k → Nat) (zn₀ : Fin l → Nat) (hz₀ : ∀ s t, zn₀ s = zn₀ t → s = t)
    (zn₀' : Fin l' → Nat) (hz₀' : ∀ s t, zn₀' s = zn₀' t → s = t)
    (hX₀ : ∀ s, zn₀ s ∉ (Xo X Sr K).names) (hX₀' : ∀ s, zn₀' s ∉ (Xo X Sr K).names)
    (M : MShape S m) (hL : M.Loc) (hB : M.s.Bound)
    (hM : M.s.Names (NameSet.union (innN zn₀ hz₀) (Xo X Sr K)) ρ) (hnd : M.NoDang)
    (e : Iso (T.cls (ρo X ρ Sr K)) (plugN R nm₀ zn₀ M))
    (hpos : ∀ r, ∃ t, e₃.to (φ.nodeFrom (o.rN r)) = .inl t ∧ e.to t = .inr r)
    (T' : Shape S) (e' : Iso (T'.cls (ρo X ρ Sr K)) (plugN R' nm₀ zn₀' (M.copyR ϱ hL (renN zn₀ zn₀' η))))
    (h' : (Tc T' Sr K).Names X ρ) :
    Abstract.mk (o.Gy R' ϱ η) = Abstract.mk ((Tc T' Sr K).bg X ρ h') := by
  have hTc : (Tc T Sr K).Names X ρ := e₃.names hs
  let hS := names_cutS X ρ Sr K T hTc ρ
  let o₀ := canonOcc X ρ Sr K hS R l' nm₀ zn₀ hz₀ zn₀' hz₀' hX₀ hX₀' M hL hB hM
  let φ₀ := canonEquivN X ρ Sr K T hTc R nm₀ zn₀ hz₀ hX₀ M hM hnd e
  let ψ : SupportEquivI _ _ o.Gx.lean o₀.Gx.lean :=
    φ.symm.trans ((leanCongrI (e₃.equiv hs hTc).toSelfI).trans φ₀)
  have hψ : ∀ r, ψ.nodeTo (o.rN r) = o₀.rN r := by
    intro r
    obtain ⟨t, h1, h2⟩ := hpos r
    show φ₀.nodeTo (e₃.to (φ.nodeFrom (o.rN r))) = _
    rw [h1]
    exact canonEquivN_rN X ρ Sr K T hTc R nm₀ zn₀ hz₀ hX₀ M hM hnd e zn₀' hz₀' hX₀' hL hB h2
  refine (mk_eq_of_lean (occEquivN R hsite hinj R' ϱ η o o₀ ψ hψ hre hinE hinI hrt rtop htop)
    (keeps_trans (keeps_symm hι) ⟨fun _ => rfl, fun _ => rfl⟩)
    (keeps_trans (keeps_symm hκ) ⟨fun _ => rfl, fun _ => rfl⟩)).trans
    (canon_reactumN X ρ Sr K T' h' hS R R' ϱ η nm₀ zn₀ hz₀ zn₀' hz₀' hX₀ hX₀' M hL hB hM hnd e').symm

end Bigraph.Shapes

/-! ## Axiom bounds -/

