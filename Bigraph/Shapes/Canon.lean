/-
  **The canonical instance and reading an occurrence back**, generic in the
  signature: restriction of `K` names at once (`resN`), the context
  `− | t`, the binders above a body (`nus`), cutting a rearranged agent into
  its rule part and its rest (`cutN`), names under `K` binders (`NamesK`),
  and the lemmas that read a port's link, a node's control and its parent
  back through a support equivalence. Written for the CCS encodings
  (`Bigraph/CCSFullCanon.lean` … `Bigraph/CCSBindIff.lean`) and made
  generic for the π-calculus (`Pi/`).
-/
import Bigraph.Shapes.Bind

set_option autoImplicit false

namespace Bigraph.Shapes

open Bigraph Bg

/-- **Every control passive**: nothing reacts under a node. -/
class AllPassive {C : Type} (S : Sig C) : Prop where
  passive : ∀ c, S.passive c = true

variable {C : Type} {S : Sig C} [NoAtomic S] [Binder S]

/-- A parameter node of a composite, by its proof of being one. -/
def getD {V₁ V₂ V₃ : Type} : (w : (V₁ ⊕ (V₂ ⊕ Empty)) ⊕ V₃) → (∃ v, w = .inl (.inl v)) → V₁
  | .inl (.inl v), _ => v
  | .inl (.inr (.inl _)), h => False.elim (let ⟨_, hv⟩ := h; nomatch hv)
  | .inl (.inr (.inr x)), _ => x.elim
  | .inr _, h => False.elim (let ⟨_, hv⟩ := h; nomatch hv)

theorem getD_eq {V₁ V₂ V₃ : Type} {w : (V₁ ⊕ (V₂ ⊕ Empty)) ⊕ V₃} {v : V₁}
    (hw : w = .inl (.inl v)) (h : ∃ v, w = .inl (.inl v)) : getD w h = v := by
  subst hw; rfl

theorem getD_spec {V₁ V₂ V₃ : Type} (w : (V₁ ⊕ (V₂ ⊕ Empty)) ⊕ V₃) (h : ∃ v, w = .inl (.inl v)) :
    Sum.inl (Sum.inl (getD w h)) = w := by
  obtain ⟨v, rfl⟩ := h; rfl

/-- A context node of a composite, likewise. -/
def getC {V₁ V₃ : Type} : (w : V₁ ⊕ V₃) → (∃ y, w = .inr y) → V₃
  | .inr y, _ => y
  | .inl _, h => False.elim (let ⟨_, hv⟩ := h; nomatch hv)

theorem getC_spec {V₁ V₃ : Type} (w : V₁ ⊕ V₃) (h : ∃ y, w = .inr y) : Sum.inr (getC w h) = w := by
  obtain ⟨y, rfl⟩ := h; rfl

omit [NoAtomic S] [Binder S] in
theorem liftE1_inl_inr {E₀ : Type} {J K : Iface Nat} (A : LinkGraph S J.names K.names)
    {l : A.E ⊕ K.names.Elt} {e : A.E} (h : LinkGraph.liftE1 (E₀ := E₀) A l = .inl (.inr e)) :
    l = .inl e := by
  cases l with
  | inl e' => cases h; rfl
  | inr z => cases h

section
variable {m m' : Nat} (ϱ : Fin m' → Fin m) {X' : NameSet Nat} (d : Bg S Iface.origin ⟨m, X'⟩)

omit [NoAtomic S] [Binder S] in
theorem instV_eq {j : Fin m'} {v v' : d.V} (hv : d.root v = ϱ j) (hv' : d.root v' = ϱ j)
    (h : v = v') : (⟨j, v, hv⟩ : InstV ϱ d) = ⟨j, v', hv'⟩ := by
  subst h; rfl

end

/-- The edges under `k` binders. -/
def optN : Nat → Type → Type
  | 0, E => E
  | k + 1, E => Option (optN k E)

def finOptN {E : Type} : (k : Nat) → Finite E → Finite (optN k E)
  | 0, f => f
  | k + 1, f => finOption (finOptN k f)

/-- An inner edge, under `k` binders. -/
def innerN {E : Type} : (k : Nat) → E → optN k E
  | 0, e => e
  | k + 1, e => some (innerN k e)

/-- The binder of index `i < k`. -/
def binderN {E : Type} : (k : Nat) → (i : Nat) → i < k → optN k E
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, i, _ => if h : i < k then some (binderN k i h) else none

def mapN {E F : Type} (f : E → F) : (k : Nat) → optN k E → optN k F
  | 0, e => f e
  | k + 1, o => (o : Option (optN k E)).map (mapN f k)

/-- A reference, under `k` binders. -/
def Ref.resN {E : Type} : (k : Nat) → Ref E → Ref (optN k E)
  | 0, r => r
  | k + 1, r => (r.resN k).res

theorem Ref.resN_mapE {E F : Type} (f : E → F) :
    ∀ (k : Nat) (r : Ref E), (r.mapE f).resN k = (r.resN k).mapE (mapN f k)
  | 0, _ => rfl
  | k + 1, r => by
      show ((r.mapE f).resN k).res = ((r.resN k).res).mapE (Option.map (mapN f k))
      rw [Ref.resN_mapE f k r, Ref.res_mapE]

/-- **`k` restrictions around a shape**: the same nodes, `k` more edges. -/
def Shape.resN (k : Nat) (s : Shape S) : Shape S where
  V := s.V
  E := optN k s.E
  finV := s.finV
  finE := finOptN k s.finE
  ctl := s.ctl
  up := s.up
  depth := s.depth
  up_depth := s.up_depth
  port := fun v i => (s.port v i).resN k

/-- Iterated shifting at cutoff `0`. -/
def Ref.shiftN {E : Type} : Nat → Ref E → Ref E
  | 0, r => r
  | k + 1, r => (r.shift 0).shiftN k

def Shape.shiftN (k : Nat) (s : Shape S) : Shape S where
  V := s.V
  E := s.E
  finV := s.finV
  finE := s.finE
  ctl := s.ctl
  up := s.up
  depth := s.depth
  up_depth := s.up_depth
  port := fun v i => (s.port v i).shiftN k

theorem mapN_inv {E F : Type} {f : E → F} {g : F → E} (h : ∀ e, g (f e) = e) :
    ∀ (k : Nat) (x : optN k E), mapN g k (mapN f k x) = x
  | 0, x => h x
  | _ + 1, none => rfl
  | k + 1, some x => congrArg some (mapN_inv h k x)

/-- Restriction respects isomorphism. -/
def Iso.resN {s t : Shape S} (k : Nat) (e : Iso s t) : Iso (s.resN k) (t.resN k) where
  to := e.to
  fro := e.fro
  left := e.left
  right := e.right
  eto := mapN e.eto k
  efro := mapN e.efro k
  eleft := mapN_inv e.eleft k
  eright := mapN_inv e.eright k
  ctl_eq := e.ctl_eq
  up_eq := e.up_eq
  port_eq := fun v i j hij => by
    show (t.port (e.to v) j).resN k = ((s.port v i).resN k).mapE (mapN e.eto k)
    rw [e.port_eq v i j hij, Ref.resN_mapE]

/-- **Scope extrusion, `k` times.**  The nodes stay where they are. -/
def resParN : (k : Nat) → (s t : Shape S) → Iso (s.par (t.resN k)) (((s.shiftN k).par t).resN k)
  | 0, s, t => Iso.refl (s.par t)
  | k + 1, s, t => (Iso.resPar s (t.resN k)).trans (Iso.res (resParN k (s.shift 0) t))

omit [NoAtomic S] [Binder S] in
theorem up_par_inl_none {s t : Shape S} {u : s.V} (h : (s.par t).up (.inl u) = none) : s.up u = none := by
  have h' : (s.up u).map Sum.inl = none := h
  cases hu : s.up u with
  | none => rfl
  | some _ => rw [hu] at h'; cases h'

omit [NoAtomic S] [Binder S] in
theorem up_par_inr_none {s t : Shape S} {u : t.V} (h : (s.par t).up (.inr u) = none) : t.up u = none := by
  have h' : (t.up u).map Sum.inr = none := h
  cases hu : t.up u with
  | none => rfl
  | some _ => rw [hu] at h'; cases h'

def fromInr {A B : Type} : (w : A ⊕ B) → (∀ a, w ≠ .inl a) → B
  | .inl a, h => absurd rfl (h a)
  | .inr b, _ => b

theorem fromInr_spec {A B : Type} : ∀ (w : A ⊕ B) (h : ∀ a, w ≠ .inl a), Sum.inr (fromInr w h) = w
  | .inl a, h => absurd rfl (h a)
  | .inr _, _ => rfl

omit [NoAtomic S] [Binder S] in
theorem Iso.to_inj {s t : Shape S} (e : Iso s t) {x y : s.V} (h : e.to x = e.to y) : x = y :=
  (e.left x).symm.trans ((congrArg e.fro h).trans (e.left y))

omit [NoAtomic S] [Binder S] in
theorem Iso.up_none {s t : Shape S} (e : Iso s t) {x : s.V} (h : s.up x = none) : t.up (e.to x) = none := by
  rw [e.up_eq, h]; rfl

namespace Shape

/-- **The context `− | s` over a face `J`**: the site in place, the nodes
    of `s` beside it in the region `r₀`, names passed through. -/
def ctxJ (J : Iface Nat) (r₀ : Fin J.width) (ρ : Nat → Nat) (s : Shape S) (h : s.Names J.names ρ) :
    Bg S J J where
  V := s.V
  E := s.E
  finV := s.finV
  finE := s.finE
  ctrl := s.ctl
  prnt := fun
    | .inl i => .inr i
    | .inr v => s.prntR (fun _ => r₀) (.inr v)
  link := fun
    | .inl x => .inr x
    | .inr ⟨v, i⟩ => (s.port v i).link J.names ρ (h v i)
  acyclic := s.acc_of _ (fun _ _ hu => s.prntR_up _ hu)
  atomic_childless := fun _ _ _ => NoAtomic.noAtomic _

end Shape

/-- **`s | t` is `s` in the context `− | t`**, over any face. -/
def parEquivJ (J : Iface Nat) (r₀ : Fin J.width) (ρ : Nat → Nat) (s t : Shape S)
    (hs : s.Names J.names ρ) (ht : t.Names J.names ρ) :
    (s.par t).bgR J ρ (fun _ => r₀) (par_names hs ht) ≏ comp (t.ctxJ J r₀ ρ ht) (s.bgR J ρ (fun _ => r₀) hs) :=
  agentEquiv id id (fun _ => rfl) (fun _ => rfl) id id (fun _ => rfl) (fun _ => rfl)
    (fun
      | .inl _ => rfl
      | .inr _ => rfl)
    (by
      rintro (v | v)
      · show PlaceGraph.liftL (t.ctxJ J r₀ ρ ht).toPlace (s.prntR (fun _ => r₀) (.inr v)) =
          mapParentI (IfaceIso.ofMem (I := J) (J := J) rfl (fun _ => Iff.rfl)) id
            ((s.par t).prntR (fun _ => r₀) (.inr (.inl v)))
        simp only [Shape.prntR, Shape.par]
        cases s.up v <;> rfl
      · show PlaceGraph.liftR s.V (t.prntR (fun _ => r₀) (.inr v)) =
          mapParentI (IfaceIso.ofMem (I := J) (J := J) rfl (fun _ => Iff.rfl)) id
            ((s.par t).prntR (fun _ => r₀) (.inr (.inr v)))
        simp only [Shape.prntR, Shape.par]
        cases t.up v <;> rfl)
    (by
      rintro (v | v) i j hij <;> (have : i = j := Fin.ext hij) <;> subst this
      · show LinkGraph.liftE0 (t.ctxJ J r₀ ρ ht).toLink ((s.port v i).link J.names ρ (hs v i)) = _
        have key : ∀ (r : Ref s.E) h h', LinkGraph.liftE0 (E₀ := s.E) (t.ctxJ J r₀ ρ ht).toLink
            (r.link J.names ρ h) =
            mapLinkI (IfaceIso.ofMem (I := J) (J := J) rfl (fun _ => Iff.rfl)) id
              ((r.mapE Sum.inl).link J.names ρ h')
          | .edge _, _, _ => rfl
          | .free _, _, _ => rfl
          | .dang _, _, _ => rfl
        exact key _ _ _
      · show LinkGraph.liftE1 (t.ctxJ J r₀ ρ ht).toLink ((t.port v i).link J.names ρ (ht v i)) = _
        have key : ∀ (r : Ref t.E) h h', LinkGraph.liftE1 (E₀ := s.E) (t.ctxJ J r₀ ρ ht).toLink
            (r.link J.names ρ h) =
            mapLinkI (IfaceIso.ofMem (I := J) (J := J) rfl (fun _ => Iff.rfl)) id
              ((r.mapE Sum.inr).link J.names ρ h')
          | .edge _, _, _ => rfl
          | .free _, _, _ => rfl
          | .dang _, _, _ => rfl
        exact key _ _ _)

/-- The environment inside `k` restrictions opened by `σ`: the binders'
    names first. -/
def envN {E : Type} : (k : Nat) → (optN k E → Nat) → (Nat → Nat) → Nat → Nat
  | 0, _, ρ => ρ
  | k + 1, σ, ρ => envN k (fun x => σ (some x)) (consEnv (σ none) ρ)

section
variable {m : Nat} (X : NameSet Nat) (ρ : Nat → Nat) (T Sr : Shape S) (K : Nat)

/-- The canonical shape: `ν^K (T | rest)`. -/
abbrev Tc : Shape S := (T.par Sr).resN K

end

theorem Ref.free_resN {E : Type} (n : Nat) : ∀ K : Nat, ((Ref.free n : Ref E).resN K) = .free n
  | 0 => rfl
  | K + 1 => by
      show ((Ref.free n : Ref E).resN K).res = _
      rw [Ref.free_resN n K]
      rfl

theorem Ref.dang_resN_ge {E : Type} : ∀ (K j : Nat), ((Ref.dang (K + j) : Ref E).resN K) = .dang j
  | 0, j => by rw [Nat.zero_add]; rfl
  | K + 1, j => by
      show ((Ref.dang (K + 1 + j) : Ref E).resN K).res = .dang j
      rw [show K + 1 + j = K + (j + 1) by omega, Ref.dang_resN_ge K (j + 1)]
      rfl

theorem Ref.dang_resN_lt {E : Type} : ∀ (K i : Nat) (h : i < K),
    ((Ref.dang i : Ref E).resN K) = .edge (binderN K i h)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | K + 1, i, h => by
      show ((Ref.dang i : Ref E).resN K).res = .edge (binderN (K + 1) i h)
      by_cases hi : i < K
      · rw [Ref.dang_resN_lt K i hi]
        show Ref.edge (some (binderN K i hi)) = .edge (if h : i < K then some (binderN K i h) else none)
        rw [dif_pos hi]
      · have hK : i = K := Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.not_lt.mp hi)
        subst hK
        have h0 := Ref.dang_resN_ge (E := E) i 0
        rw [Nat.add_zero] at h0
        rw [h0]
        show Ref.edge none = .edge (if h : i < i then some (binderN i i h) else none)
        rw [dif_neg hi]

theorem binderN_inj {E : Type} : ∀ (K i i' : Nat) (h : i < K) (h' : i' < K),
    (binderN K i h : optN K E) = binderN K i' h' → i = i'
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | K + 1, i, i', h, h', he => by
      have e1 : (binderN (K + 1) i h : optN (K + 1) E) =
          if hi : i < K then some (binderN K i hi) else none := rfl
      have e2 : (binderN (K + 1) i' h' : optN (K + 1) E) =
          if hi : i' < K then some (binderN K i' hi) else none := rfl
      rw [e1, e2] at he
      by_cases hi : i < K
      · by_cases hi' : i' < K
        · rw [dif_pos hi, dif_pos hi'] at he
          exact binderN_inj K i i' hi hi' (Option.some.inj he)
        · rw [dif_pos hi, dif_neg hi'] at he; cases he
      · by_cases hi' : i' < K
        · rw [dif_neg hi, dif_pos hi'] at he; cases he
        · omega

/-- **Two channels under the same binders, linked alike, are equal**, if
    neither escapes the binders. -/
theorem chan_of_link {E : Type} (X : NameSet Nat) (ρ : Nat → Nat) (K : Nat) {c₁ c₂ : Chan}
    (hc₁ : ∀ i, c₁ = .bound i → i < K) (hc₂ : ∀ i, c₂ = .bound i → i < K)
    {r₁ r₂ : Ref (optN K E)}
    (hr₁ : r₁ = (Ref.ofChan c₁ : Ref E).resN K) (hr₂ : r₂ = (Ref.ofChan c₂ : Ref E).resN K) (h₁ h₂)
    (h : r₁.link X ρ h₁ = r₂.link X ρ h₂) : c₁ = c₂ := by
  subst hr₁ hr₂
  cases c₁ with
  | free n₁ =>
      cases c₂ with
      | free n₂ =>
          have e1 := Ref.free_resN (E := E) n₁ K
          have e2 := Ref.free_resN (E := E) n₂ K
          revert h₁ h₂ h
          show ∀ h₁ h₂, ((Ref.free n₁ : Ref E).resN K).link X ρ h₁ =
            ((Ref.free n₂ : Ref E).resN K).link X ρ h₂ → _
          rw [e1, e2]
          intro _ _ h
          exact congrArg Chan.free (congrArg Subtype.val (Sum.inr.inj h))
      | bound i₂ =>
          exfalso
          have e1 := Ref.free_resN (E := E) n₁ K
          have e2 := Ref.dang_resN_lt (E := E) K i₂ (hc₂ i₂ rfl)
          revert h₁ h₂ h
          show ∀ h₁ h₂, ((Ref.free n₁ : Ref E).resN K).link X ρ h₁ =
            ((Ref.dang i₂ : Ref E).resN K).link X ρ h₂ → _
          rw [e1, e2]
          intro _ _ h
          cases h
  | bound i₁ =>
      cases c₂ with
      | free n₂ =>
          exfalso
          have e1 := Ref.dang_resN_lt (E := E) K i₁ (hc₁ i₁ rfl)
          have e2 := Ref.free_resN (E := E) n₂ K
          revert h₁ h₂ h
          show ∀ h₁ h₂, ((Ref.dang i₁ : Ref E).resN K).link X ρ h₁ =
            ((Ref.free n₂ : Ref E).resN K).link X ρ h₂ → _
          rw [e1, e2]
          intro _ _ h
          cases h
      | bound i₂ =>
          have e1 := Ref.dang_resN_lt (E := E) K i₁ (hc₁ i₁ rfl)
          have e2 := Ref.dang_resN_lt (E := E) K i₂ (hc₂ i₂ rfl)
          revert h₁ h₂ h
          show ∀ h₁ h₂, ((Ref.dang i₁ : Ref E).resN K).link X ρ h₁ =
            ((Ref.dang i₂ : Ref E).resN K).link X ρ h₂ → _
          rw [e1, e2]
          intro _ _ h
          exact congrArg Chan.bound (binderN_inj K i₁ i₂ _ _ (Sum.inl.inj h))

theorem ofChan_mapE3 {E F G H : Type} (f : E → F) (g : F → G) (h : G → H) (c : Chan) :
    (((Ref.ofChan c : Ref E).mapE f).mapE g).mapE h = Ref.ofChan c := by
  cases c <;> rfl

theorem ofChan_mapE2 {E F G : Type} (f : E → F) (g : F → G) (c : Chan) :
    ((Ref.ofChan c : Ref E).mapE f).mapE g = Ref.ofChan c := by
  cases c <;> rfl

omit [NoAtomic S] [Binder S] in
theorem Shape.port_congr (s : Shape S) {v v' : s.V} (hv : v = v') (k : Fin (S.ar (s.ctl v)))
    (k' : Fin (S.ar (s.ctl v'))) (hk : k.val = k'.val) : s.port v k = s.port v' k' := by
  subst hv
  cases Fin.ext hk
  rfl

omit [NoAtomic S] [Binder S] in
/-- Ports linked alike stay linked alike across an isomorphism. -/
theorem iso_link {s t : Shape S} (e : Iso s t) {X : NameSet Nat} {ρ : Nat → Nat}
    (hs : s.Names X ρ) (ht : t.Names X ρ) {x₁ x₂ : s.V} (j₁ : Fin (S.ar (s.ctl x₁)))
    (j₂ : Fin (S.ar (s.ctl x₂)))
    (h : (s.port x₁ j₁).link X ρ (hs x₁ j₁) = (s.port x₂ j₂).link X ρ (hs x₂ j₂))
    (k₁ : Fin (S.ar (t.ctl (e.to x₁)))) (k₂ : Fin (S.ar (t.ctl (e.to x₂))))
    (hk₁ : j₁.val = k₁.val) (hk₂ : j₂.val = k₂.val) :
    (t.port (e.to x₁) k₁).link X ρ (ht _ k₁) = (t.port (e.to x₂) k₂).link X ρ (ht _ k₂) :=
  (Ref.link_mapE X ρ e.eto _ _ (e.port_eq x₁ j₁ k₁ hk₁) _ _).trans
    ((congrArg (mapLink e.eto) h).trans (Ref.link_mapE X ρ e.eto _ _ (e.port_eq x₂ j₂ k₂ hk₂) _ _).symm)

omit [NoAtomic S] [Binder S] in
theorem Shape.prntR_none {n : Nat} (s : Shape S) (top : s.V → Fin n) {v : s.V} {k : Fin n}
    (h : s.prntR top (.inr v) = .inr k) : s.up v = none := by
  change (match s.up v with | none => .inr (top v) | some u => .inl u) = (Sum.inr k : Parent s.V n) at h
  cases hv : s.up v with
  | none => rfl
  | some u' => rw [hv] at h; cases h

omit [NoAtomic S] [Binder S] in
theorem active_flat [AllPassive S] {I K : Iface Nat} (D : Bg S I K) (h : D.Active) (s : Fin I.width) :
    ∃ r, D.prnt (.inl s) = .inr r := by
  cases hs : D.prnt (.inl s) with
  | inl v => exact absurd (h s v (.parent hs)) (by simp [NodeActive, AllPassive.passive])
  | inr r => exact ⟨r, rfl⟩

theorem keeps_symm {I I' : Iface Nat} {ι : IfaceIso I I'} (h : ι.Keeps) : ι.symm.Keeps :=
  ⟨fun t => by have := h.1 (ι.siteFrom t); rw [ι.site_right] at this; exact this.symm,
   fun y => by have := h.2 (ι.nameFrom y); rw [ι.name_right] at this; exact this.symm⟩

theorem keeps_trans {I I' I'' : Iface Nat} {ι : IfaceIso I I'} {ι' : IfaceIso I' I''}
    (h : ι.Keeps) (h' : ι'.Keeps) : (ι.trans ι').Keeps :=
  ⟨fun s => (h'.1 _).trans (h.1 s), fun x => (h'.2 _).trans (h.2 x)⟩

omit [NoAtomic S] [Binder S] in
theorem mk_eq_of_lean {I J I' J' : Iface Nat} {G : Bg S I J} {H : Bg S I' J'}
    {ι : IfaceIso I I'} {κ : IfaceIso J J'} (e : SupportEquivI ι κ G.lean H.lean)
    (hι : ι.Keeps) (hκ : κ.Keeps) : Abstract.mk G = Abstract.mk H :=
  Quotient.sound (e.toSetEquiv hι hκ)

omit [NoAtomic S] [Binder S] in
theorem child_inl {A B C : Shape S} {l : Lab S} :
    ∀ w : (((A.node l).par B).par C).V, (((A.node l).par B).par C).up w = some (.inl (.inl none)) →
      ∃ s, w = .inl (.inl (some s)) ∧ A.up s = none
  | .inl (.inl none), h => by cases h
  | .inl (.inl (some s)), h => by
      refine ⟨s, rfl, ?_⟩
      have h' : ((some (A.up s)).map Sum.inl).map Sum.inl =
          (some (Sum.inl (Sum.inl none)) : Option (((A.node l).par B).par C).V) := h
      cases hs : A.up s with
      | none => rfl
      | some u => rw [hs] at h'; cases h'
  | .inl (.inr w), h => by
      have h' : ((B.up w).map Sum.inr).map Sum.inl =
          (some (Sum.inl (Sum.inl none)) : Option (((A.node l).par B).par C).V) := h
      cases hw : B.up w with
      | none => rw [hw] at h'; cases h'
      | some u => rw [hw] at h'; cases h'
  | .inr w, h => by
      have h' : (C.up w).map Sum.inr =
          (some (Sum.inl (Sum.inl none)) : Option (((A.node l).par B).par C).V) := h
      cases hw : C.up w with
      | none => rw [hw] at h'; cases h'
      | some u => rw [hw] at h'; cases h'

omit [NoAtomic S] [Binder S] in
theorem child_inr {A B C : Shape S} {l : Lab S} :
    ∀ w : ((A.par (B.node l)).par C).V, ((A.par (B.node l)).par C).up w = some (.inl (.inr none)) →
      ∃ s, w = .inl (.inr (some s)) ∧ B.up s = none
  | .inl (.inr none), h => by cases h
  | .inl (.inr (some s)), h => by
      refine ⟨s, rfl, ?_⟩
      have h' : ((some (B.up s)).map Sum.inr).map Sum.inl =
          (some (Sum.inl (Sum.inr none)) : Option ((A.par (B.node l)).par C).V) := h
      cases hs : B.up s with
      | none => rfl
      | some u => rw [hs] at h'; cases h'
  | .inl (.inl w), h => by
      have h' : ((A.up w).map Sum.inl).map Sum.inl =
          (some (Sum.inl (Sum.inr none)) : Option ((A.par (B.node l)).par C).V) := h
      cases hw : A.up w with
      | none => rw [hw] at h'; cases h'
      | some u => rw [hw] at h'; cases h'
  | .inr w, h => by
      have h' : (C.up w).map Sum.inr =
          (some (Sum.inl (Sum.inr none)) : Option ((A.par (B.node l)).par C).V) := h
      cases hw : C.up w with
      | none => rw [hw] at h'; cases h'
      | some u => rw [hw] at h'; cases h'

theorem fin4_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  rcases j with ⟨_ | _ | _ | _ | n, hj⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))
  · exact absurd hj (by omega)

/-- An edge of a parameter, by its proof of being one. -/
def getDE {A B C : Type} : (w : (A ⊕ B) ⊕ C) → (∃ a, w = .inl (.inl a)) → A
  | .inl (.inl a), _ => a
  | .inl (.inr _), h => False.elim (let ⟨_, hv⟩ := h; nomatch hv)
  | .inr _, h => False.elim (let ⟨_, hv⟩ := h; nomatch hv)

theorem getDE_spec {A B C : Type} (w : (A ⊕ B) ⊕ C) (h : ∃ a, w = .inl (.inl a)) :
    Sum.inl (Sum.inl (getDE w h)) = w := by
  obtain ⟨a, rfl⟩ := h; rfl

section
variable {m m' : Nat} (ϱ : Fin m' → Fin m) {X' : NameSet Nat} (d : Bg S Iface.origin ⟨m, X'⟩)
  (hb : BDiscrete ob d)

omit [NoAtomic S] in
theorem instE_eq {j : Fin m'} {e e' : d.E} (h : hb.reg e = ϱ j) (h' : hb.reg e' = ϱ j)
    (he : e = e') : (⟨j, e, h⟩ : InstE ϱ d hb) = ⟨j, e', h'⟩ := by
  subst he; rfl

end

/-- **`k` binder nodes**, the `j`-th on index `j`. -/
def nus : Nat → Shape S
  | 0 => Shape.empty
  | k + 1 => (nus k).par (nuS.shiftN k)

omit [NoAtomic S] in
theorem nus_ctl : ∀ (k : Nat) (w : (nus (S := S) k).V), (nus k).ctl w = nuC (S := S)
  | 0, w => (w : Empty).elim
  | k + 1, .inl w => nus_ctl k w
  | _ + 1, .inr none => rfl
  | _ + 1, .inr (some w) => (w : Empty).elim

/-- One more restriction: its binder joins the others. -/
def Iso.stepNu (k : Nat) (A : Shape S) :
    Iso (((A.resN k).par nuS).res) ((A.par (nuS.shiftN k)).resN (k + 1)) :=
  Iso.res ((Iso.parComm _ _).trans ((resParN k nuS A).trans (Iso.resN k (Iso.parComm _ _))))

omit [NoAtomic S] in
/-- A top node of the process that is not a binder is a top node of the
    body. -/
theorem top_body {s A : Shape S} {K : Nat} (e : Iso s ((A.par (nus K)).resN K)) {x : s.V}
    (hx : s.up x = none) (hc : s.ctl x ≠ nuC (S := S)) : ∃ u, e.to x = .inl u ∧ A.up u = none := by
  cases h : e.to x with
  | inl u =>
      refine ⟨u, rfl, up_par_inl_none (s := A) (t := nus K) ?_⟩
      have h1 := e.up_none hx
      rw [h] at h1
      exact h1
  | inr w =>
      exfalso
      have h1 := e.ctl_eq x
      rw [h] at h1
      exact hc (h1.symm.trans (nus_ctl K w))

omit [NoAtomic S] in
/-- A child of a node of the body is in the body. -/
theorem child_body {s A : Shape S} {K : Nat} (e : Iso s ((A.par (nus K)).resN K)) {x y : s.V}
    {u : A.V} (hxy : s.up x = some y) (hy : e.to y = .inl u) :
    ∃ w, e.to x = .inl w ∧ A.up w = some u := by
  have h1 : ((A.par (nus K)).resN K).up (e.to x) = some (.inl u) := by
    rw [e.up_eq, hxy]
    show some (e.to y) = _
    rw [hy]
  cases h : e.to x with
  | inl w =>
      rw [h] at h1
      refine ⟨w, rfl, ?_⟩
      have h2 : (A.up w).map Sum.inl = some (Sum.inl u) := h1
      cases hw : A.up w with
      | none => rw [hw] at h2; cases h2
      | some u' => rw [hw] at h2; cases h2; rfl
  | inr w =>
      exfalso
      rw [h] at h1
      have h2 : ((nus K).up w).map Sum.inr = some (Sum.inl u) := h1
      cases hw : (nus K).up w with
      | none => rw [hw] at h2; cases h2
      | some _ => rw [hw] at h2; cases h2

/-- An edge under `k` binders, of the left part, or outside it: a binder,
    or an edge of the right part. -/
def cutN {A B : Type} : (k : Nat) → optN k (A ⊕ B) → A ⊕ optN k B
  | 0, x => x
  | _ + 1, none => .inr none
  | k + 1, some x => (cutN k x).map id some

theorem cutN_inl {A B : Type} : ∀ (k : Nat) (a : A), cutN k (innerN k (.inl a : A ⊕ B)) = .inl a
  | 0, _ => rfl
  | k + 1, a => by
      show (cutN k (innerN k (.inl a : A ⊕ B))).map id some = _
      rw [cutN_inl k a]; rfl

theorem cutN_inr {A B : Type} : ∀ (k : Nat) (b : B),
    cutN k (innerN k (.inr b : A ⊕ B)) = .inr (innerN k b)
  | 0, _ => rfl
  | k + 1, b => by
      show (cutN k (innerN k (.inr b : A ⊕ B))).map id some = _
      rw [cutN_inr k b]; rfl

theorem cutN_binder {A B : Type} : ∀ (k i : Nat) (h : i < k),
    cutN k (binderN k i h : optN k (A ⊕ B)) = .inr (binderN k i h)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, i, h => by
      have e1 : (binderN (k + 1) i h : optN (k + 1) (A ⊕ B)) =
          if h' : i < k then some (binderN k i h') else none := rfl
      have e2 : (binderN (k + 1) i h : optN (k + 1) B) =
          if h' : i < k then some (binderN k i h') else none := rfl
      by_cases hi : i < k
      · rw [dif_pos hi] at e1 e2
        rw [e1, e2]
        show (cutN k (binderN k i hi : optN k (A ⊕ B))).map id some = _
        rw [cutN_binder k i hi]; rfl
      · rw [dif_neg hi] at e1 e2
        rw [e1, e2]; rfl

theorem sum_map_some_inj {A C : Type} :
    ∀ u v : A ⊕ C, u.map id some = v.map id some → u = v
  | .inl _, .inl _, h => congrArg Sum.inl (Sum.inl.inj h)
  | .inr _, .inr _, h => congrArg Sum.inr (Option.some.inj (Sum.inr.inj h))
  | .inl _, .inr _, h => by cases h
  | .inr _, .inl _, h => by cases h

theorem cutN_inj {A B : Type} : ∀ (k : Nat) (x y : optN k (A ⊕ B)), cutN k x = cutN k y → x = y
  | 0, _, _, h => h
  | _ + 1, none, none, _ => rfl
  | k + 1, some x, some y, h => congrArg some (cutN_inj k x y (sum_map_some_inj _ _ h))
  | k + 1, none, some y, h => by
      change Sum.inr none = (cutN k y).map id some at h
      cases hy : cutN k y with
      | inl _ => rw [hy] at h; cases h
      | inr _ => rw [hy] at h; cases h
  | k + 1, some x, none, h => by
      change (cutN k x).map id some = Sum.inr none at h
      cases hx : cutN k x with
      | inl _ => rw [hx] at h; cases h
      | inr _ => rw [hx] at h; cases h

theorem Ref.edge_resN {E : Type} (e : E) : ∀ k : Nat, ((Ref.edge e : Ref E).resN k) = .edge (innerN k e)
  | 0 => rfl
  | k + 1 => by
      show ((Ref.edge e : Ref E).resN k).res = _
      rw [Ref.edge_resN e k]; rfl

theorem Ref.fv_resN {E : Type} (ρ : Nat → Nat) :
    ∀ (k c : Nat) (r : Ref E), (r.resN k).fv ρ c = r.fv ρ (c + k)
  | 0, _, _ => rfl
  | k + 1, c, r => by
      show ((r.resN k).res).fv ρ c = _
      rw [Ref.fv_res, Ref.fv_resN ρ k (c + 1) r, show c + 1 + k = c + (k + 1) by omega]

theorem envN_ge {E : Type} : ∀ (k : Nat) (σ : optN k E → Nat) (ρ : Nat → Nat) (j : Nat),
    envN k σ ρ (k + j) = ρ j
  | 0, _, _, j => by rw [Nat.zero_add]; rfl
  | k + 1, σ, ρ, j => by
      show envN k (fun x => σ (some x)) (consEnv (σ none) ρ) (k + 1 + j) = ρ j
      rw [show k + 1 + j = k + (j + 1) by omega, envN_ge k _ _ (j + 1)]
      rfl

theorem envN_lt {E : Type} : ∀ (k : Nat) (σ : optN k E → Nat) (ρ : Nat → Nat) (i : Nat) (h : i < k),
    envN k σ ρ i = σ (binderN k i h)
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, σ, ρ, i, h => by
      have e1 : (binderN (k + 1) i h : optN (k + 1) E) =
          if h' : i < k then some (binderN k i h') else none := rfl
      show envN k (fun x => σ (some x)) (consEnv (σ none) ρ) i = _
      by_cases hi : i < k
      · rw [envN_lt k _ _ i hi, e1, dif_pos hi]
      · rw [e1, dif_neg hi]
        have h0 := envN_ge k (fun x => σ (some x)) (consEnv (σ none) ρ) 0
        rw [Nat.add_zero] at h0
        rw [show i = k by omega]
        exact h0

/-- **Names at depth `k`**: every free name of every port, `k` binders up,
    is among `X`. -/
def Shape.NamesK (X : NameSet Nat) (ρ : Nat → Nat) (k : Nat) (s : Shape S) : Prop :=
  ∀ v i, ∀ n ∈ (s.port v i).fv ρ k, n ∈ X.names

namespace Shape.NamesK
section
variable {X : NameSet Nat} {ρ : Nat → Nat} {k : Nat}

omit [NoAtomic S] [Binder S] in
theorem of_resN {s : Shape S} (h : (s.resN k).Names X ρ) : s.NamesK X ρ k := by
  intro v i n hn
  apply h v i n
  show n ∈ ((s.port v i).resN k).fv ρ 0
  rw [Ref.fv_resN, Nat.zero_add]
  exact hn

omit [NoAtomic S] [Binder S] in
theorem par_left {s t : Shape S} (h : (s.par t).NamesK X ρ k) : s.NamesK X ρ k := by
  intro v i n hn
  apply h (.inl v) i n
  show n ∈ ((s.port v i).mapE Sum.inl).fv ρ k
  rw [Ref.fv_mapE]
  exact hn

omit [NoAtomic S] [Binder S] in
theorem par_right {s t : Shape S} (h : (s.par t).NamesK X ρ k) : t.NamesK X ρ k := by
  intro v i n hn
  apply h (.inr v) i n
  show n ∈ ((t.port v i).mapE Sum.inr).fv ρ k
  rw [Ref.fv_mapE]
  exact hn

omit [NoAtomic S] [Binder S] in
theorem node {s : Shape S} {l : Lab S} (h : (s.node l).NamesK X ρ k) : s.NamesK X ρ k :=
  fun v i => h (some v) i

end
end Shape.NamesK

section
variable {E F : Type} {X Y : NameSet Nat} {ρ : Nat → Nat} {K : Nat} (σ : optN K F → Nat)
  (hσ : ∀ x, σ x ∈ Y.names) (hXY : ∀ x ∈ X.names, x ∈ Y.names)

include hσ hXY in
theorem envN_mem (r : Ref E) (hG : ∀ n ∈ r.fv ρ K, n ∈ X.names) (i : Nat) (hr : r = .dang i) :
    envN K σ ρ i ∈ Y.names := by
  by_cases hi : i < K
  · rw [envN_lt K σ ρ i hi]; exact hσ _
  · obtain ⟨j, rfl⟩ : ∃ j, i = K + j := ⟨i - K, by omega⟩
    rw [envN_ge]
    apply hXY
    apply hG
    subst hr
    show ρ j ∈ (if K + j < K then [] else [ρ (K + j - K)])
    rw [if_neg (by omega), show K + j - K = j by omega]
    exact List.mem_singleton_self _

include hσ hXY in
theorem cls_envN_names (r : Ref E) (hG : ∀ n ∈ r.fv ρ K, n ∈ X.names) (ρ' : Nat → Nat) :
    ∀ n ∈ (r.cls (envN K σ ρ)).fv ρ' 0, n ∈ Y.names := by
  intro n hn
  cases r with
  | edge _ => exact absurd hn List.not_mem_nil
  | free m => rw [List.mem_singleton.mp hn]; exact hXY _ (hG m (List.mem_singleton_self m))
  | dang i => rw [List.mem_singleton.mp hn]; exact envN_mem σ hσ hXY _ hG i rfl

include hσ hXY in
theorem opn_envN_names (r : Ref E) (hG : ∀ n ∈ r.fv ρ K, n ∈ X.names) (f : E → optN K F)
    (ρ' : Nat → Nat) : ∀ n ∈ (r.opn (fun e => σ (f e)) (envN K σ ρ)).fv ρ' 0, n ∈ Y.names := by
  intro n hn
  cases r with
  | edge _ => rw [List.mem_singleton.mp hn]; exact hσ _
  | free m => rw [List.mem_singleton.mp hn]; exact hXY _ (hG m (List.mem_singleton_self m))
  | dang i => rw [List.mem_singleton.mp hn]; exact envN_mem σ hσ hXY _ hG i rfl

end

section
variable (X : NameSet Nat) (ρ : Nat → Nat) (T Sr : Shape S) (K : Nat) (σ : optN K Sr.E → Nat)

/-- **The matched part named, the rest opened**: the edges of `T` kept,
    every other edge, binders included, a name by `σ`. -/
abbrev cutShape : Shape S :=
  (T.cls (envN K σ ρ)).par (Sr.opn (fun e => σ (innerN K e)) (envN K σ ρ))

end

section
variable (X : NameSet Nat) (ρ : Nat → Nat) (T Sr : Shape S) (K : Nat) (σ : optN K Sr.E → Nat)
variable (J : Iface Nat) (hσJ : ∀ y, σ y ∈ J.names.names) (hσX : ∀ y, σ y ∉ X.names)

/-- Where an edge goes: an edge of `T` stays, any other is closed. -/
def cutE (x : optN K (T.E ⊕ Sr.E)) : (T.E ⊕ Empty) ⊕ (closeCtx (S := S) J X).E :=
  Sum.elim (fun t => .inl (.inl t)) (fun y => .inr ⟨⟨σ y, hσJ y⟩, hσX y⟩) (cutN K x)

omit [NoAtomic S] [Binder S] in
theorem cutE_inl (t : T.E) : cutE X T Sr K σ J hσJ hσX (innerN K (.inl t)) = .inl (.inl t) := by
  unfold cutE; rw [cutN_inl]; rfl

omit [NoAtomic S] [Binder S] in
theorem cutE_out (x : optN K (T.E ⊕ Sr.E)) (y : optN K Sr.E) (h : cutN K x = .inr y) :
    cutE X T Sr K σ J hσJ hσX x = .inr ⟨⟨σ y, hσJ y⟩, hσX y⟩ := by
  unfold cutE; rw [h]; rfl

omit [NoAtomic S] [Binder S] in
theorem cutE_inj (hinj : ∀ y y', σ y = σ y' → y = y') :
    ∀ x x', cutE X T Sr K σ J hσJ hσX x = cutE X T Sr K σ J hσJ hσX x' → x = x' := by
  intro x x' h
  apply cutN_inj K x x'
  unfold cutE at h
  cases hx : cutN K x with
  | inl t =>
      cases hx' : cutN K x' with
      | inl t' =>
          rw [hx, hx'] at h
          exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
      | inr _ => rw [hx, hx'] at h; cases h
  | inr y =>
      cases hx' : cutN K x' with
      | inl _ => rw [hx, hx'] at h; cases h
      | inr y' =>
          rw [hx, hx'] at h
          exact congrArg Sum.inr (hinj y y'
            (congrArg (fun z : (closeCtx (S := S) J X).E => z.val.val) (Sum.inr.inj h)))

omit [NoAtomic S] [Binder S] in
/-- A name, the same on both sides. -/
theorem cut_link_free (n : Nat) (hG : ∀ m ∈ ((Ref.free n : Ref (T.E ⊕ Sr.E)).resN K).fv ρ 0, m ∈ X.names)
    (hH : ∀ m ∈ (Ref.free n : Ref (T.E ⊕ Empty)).fv ρ 0, m ∈ J.names.names) :
    LinkGraph.liftE0 (E₀ := T.E ⊕ Empty) (closeCtx (S := S) J X).toLink
        ((Ref.free n : Ref (T.E ⊕ Empty)).link J.names ρ hH) =
      mapLinkI (IfaceIso.ofMem (I := ⟨1, X⟩) (J := ⟨1, X⟩) rfl (fun _ => Iff.rfl))
        (cutE X T Sr K σ J hσJ hσX) (((Ref.free n : Ref (T.E ⊕ Sr.E)).resN K).link X ρ hG) := by
  revert hG
  rw [Ref.free_resN n K]
  intro hG
  have hn : n ∈ X.names := hG n (List.mem_singleton_self n)
  show LinkGraph.liftE1 (closeCtx (S := S) J X).toLink ((closeCtx (S := S) J X).link (.inl ⟨n, _⟩)) = _
  rw [closeCtx_link_open J X _ hn]
  rfl

omit [NoAtomic S] [Binder S] in
/-- A dangling index: a binder, closed, or a name of the environment. -/
theorem cut_link_dang (i : Nat)
    (hG : ∀ m ∈ ((Ref.dang i : Ref (T.E ⊕ Sr.E)).resN K).fv ρ 0, m ∈ X.names)
    (hH : ∀ m ∈ (Ref.free (envN K σ ρ i) : Ref (T.E ⊕ Empty)).fv ρ 0, m ∈ J.names.names) :
    LinkGraph.liftE0 (E₀ := T.E ⊕ Empty) (closeCtx (S := S) J X).toLink
        ((Ref.free (envN K σ ρ i) : Ref (T.E ⊕ Empty)).link J.names ρ hH) =
      mapLinkI (IfaceIso.ofMem (I := ⟨1, X⟩) (J := ⟨1, X⟩) rfl (fun _ => Iff.rfl))
        (cutE X T Sr K σ J hσJ hσX) (((Ref.dang i : Ref (T.E ⊕ Sr.E)).resN K).link X ρ hG) := by
  by_cases hi : i < K
  · revert hG
    rw [Ref.dang_resN_lt K i hi]
    intro hG
    have hX : envN K σ ρ i ∉ X.names := by rw [envN_lt K σ ρ i hi]; exact hσX _
    show LinkGraph.liftE1 (closeCtx (S := S) J X).toLink ((closeCtx (S := S) J X).link (.inl ⟨envN K σ ρ i, _⟩)) =
      Sum.inl (cutE X T Sr K σ J hσJ hσX (binderN K i hi))
    rw [closeCtx_link_closed J X _ hX, cutE_out X T Sr K σ J hσJ hσX _ _ (cutN_binder K i hi)]
    exact congrArg (fun z => Sum.inl (Sum.inr z)) (Subtype.ext (Subtype.ext (envN_lt K σ ρ i hi)))
  · obtain ⟨j, rfl⟩ : ∃ j, i = K + j := ⟨i - K, by omega⟩
    revert hG
    rw [Ref.dang_resN_ge K j]
    intro hG
    have hj : ρ j ∈ X.names := hG _ (Ref.mem_fv_dang ρ j)
    have hX : envN K σ ρ (K + j) ∈ X.names := by rw [envN_ge]; exact hj
    show LinkGraph.liftE1 (closeCtx (S := S) J X).toLink ((closeCtx (S := S) J X).link (.inl ⟨envN K σ ρ (K + j), _⟩)) = _
    rw [closeCtx_link_open J X _ hX]
    exact congrArg Sum.inr (Subtype.ext (envN_ge K σ ρ j))

omit [NoAtomic S] [Binder S] in
/-- A port of the matched part. -/
theorem cut_link_T (r : Ref T.E)
    (hG : ∀ m ∈ ((r.mapE Sum.inl : Ref (T.E ⊕ Sr.E)).resN K).fv ρ 0, m ∈ X.names)
    (hH : ∀ m ∈ ((r.cls (envN K σ ρ)).mapE (Sum.inl : T.E → T.E ⊕ Empty)).fv ρ 0, m ∈ J.names.names) :
    LinkGraph.liftE0 (E₀ := T.E ⊕ Empty) (closeCtx (S := S) J X).toLink
        (((r.cls (envN K σ ρ)).mapE Sum.inl).link J.names ρ hH) =
      mapLinkI (IfaceIso.ofMem (I := ⟨1, X⟩) (J := ⟨1, X⟩) rfl (fun _ => Iff.rfl))
        (cutE X T Sr K σ J hσJ hσX) (((r.mapE Sum.inl).resN K).link X ρ hG) := by
  cases r with
  | edge t =>
      revert hG
      rw [show ((Ref.edge t : Ref T.E).mapE Sum.inl : Ref (T.E ⊕ Sr.E)).resN K =
        .edge (innerN K (.inl t)) from Ref.edge_resN _ K]
      intro hG
      show Sum.inl (Sum.inl (Sum.inl t)) = Sum.inl (cutE X T Sr K σ J hσJ hσX (innerN K (.inl t)))
      rw [cutE_inl]
  | free n => exact cut_link_free X ρ T Sr K σ J hσJ hσX n hG hH
  | dang i => exact cut_link_dang X ρ T Sr K σ J hσJ hσX i hG hH

omit [NoAtomic S] [Binder S] in
/-- A port of the rest. -/
theorem cut_link_S (r : Ref Sr.E)
    (hG : ∀ m ∈ ((r.mapE Sum.inr : Ref (T.E ⊕ Sr.E)).resN K).fv ρ 0, m ∈ X.names)
    (hH : ∀ m ∈ ((r.opn (fun e => σ (innerN K e)) (envN K σ ρ)).mapE
      (Sum.inr : Empty → T.E ⊕ Empty)).fv ρ 0, m ∈ J.names.names) :
    LinkGraph.liftE0 (E₀ := T.E ⊕ Empty) (closeCtx (S := S) J X).toLink
        (((r.opn (fun e => σ (innerN K e)) (envN K σ ρ)).mapE Sum.inr).link J.names ρ hH) =
      mapLinkI (IfaceIso.ofMem (I := ⟨1, X⟩) (J := ⟨1, X⟩) rfl (fun _ => Iff.rfl))
        (cutE X T Sr K σ J hσJ hσX) (((r.mapE Sum.inr).resN K).link X ρ hG) := by
  cases r with
  | edge e =>
      revert hG
      rw [show ((Ref.edge e : Ref Sr.E).mapE Sum.inr : Ref (T.E ⊕ Sr.E)).resN K =
        .edge (innerN K (.inr e)) from Ref.edge_resN _ K]
      intro hG
      show LinkGraph.liftE1 (closeCtx (S := S) J X).toLink ((closeCtx (S := S) J X).link (.inl ⟨σ (innerN K e), _⟩)) =
        Sum.inl (cutE X T Sr K σ J hσJ hσX (innerN K (.inr e)))
      rw [closeCtx_link_closed J X _ (hσX _), cutE_out X T Sr K σ J hσJ hσX _ _ (cutN_inr K e)]
      rfl
  | free n => exact cut_link_free X ρ T Sr K σ J hσJ hσX n hG hH
  | dang i => exact cut_link_dang X ρ T Sr K σ J hσJ hσX i hG hH

include hσJ hσX in
/-- **Open the outside, then close it**: `ν^K (T | rest)` is the closure of
    `T` named beside the rest opened, as an equivalence of the leaned
    agents that puts each node as itself. -/
def closeResEquiv (h : (Tc T Sr K).Names X ρ) (r₀ : Fin J.width)
    (hinj : ∀ y y', σ y = σ y' → y = y') (h' : (cutShape ρ T Sr K σ).Names J.names ρ) :
    SupportEquivI (IfaceIso.ofMem (I := Iface.origin) (J := Iface.origin) rfl (fun _ => Iff.rfl))
      (IfaceIso.ofMem (I := ⟨1, X⟩) (J := ⟨1, X⟩) rfl (fun _ => Iff.rfl)) ((Tc T Sr K).bg X ρ h).lean
      (comp (closeCtx (S := S) J X) ((cutShape ρ T Sr K σ).bgR J ρ (fun _ => r₀) h')).lean :=
  embedEquiv (G := (Tc T Sr K).bg X ρ h)
    (H := comp (closeCtx (S := S) J X) ((cutShape ρ T Sr K σ).bgR J ρ (fun _ => r₀) h')) rfl (fun _ => Iff.rfl)
    (fun v => .inl v)
    (fun
      | .inl v => v
      | .inr x => x.elim)
    (fun _ => rfl)
    (fun
      | .inl _ => rfl
      | .inr x => x.elim)
    (cutE X T Sr K σ J hσJ hσX)
    (cutE_inj X T Sr K σ J hσJ hσX hinj)
    (fun
      | .inl _ => rfl
      | .inr _ => rfl)
    (by
      intro v
      have hu : (cutShape ρ T Sr K σ).up v = (Tc T Sr K).up v := by cases v <;> rfl
      show PlaceGraph.liftL (closeCtx (S := S) J X).toPlace ((cutShape ρ T Sr K σ).prntR (fun _ => r₀) (.inr v)) =
        mapParentI (IfaceIso.ofMem (I := ⟨1, X⟩) (J := ⟨1, X⟩) rfl (fun _ => Iff.rfl))
          (fun v => Sum.inl v) ((Tc T Sr K).prntR (fun _ => (0 : Fin 1)) (.inr v))
      simp only [Shape.prntR]
      rw [hu]
      cases (Tc T Sr K).up v <;> rfl)
    (by
      rintro (v | v) i j hij <;> (have : i = j := Fin.ext hij) <;> subst this
      · exact cut_link_T X ρ T Sr K σ J hσJ hσX (T.port v i) (h (.inl v) i) (h' (.inl v) i)
      · exact cut_link_S X ρ T Sr K σ J hσJ hσX (Sr.port v i) (h (.inr v) i) (h' (.inr v) i))

include hσJ hσX in
omit [Binder S] in
theorem close_res (h : (Tc T Sr K).Names X ρ) (r₀ : Fin J.width)
    (hinj : ∀ y y', σ y = σ y' → y = y') (h' : (cutShape ρ T Sr K σ).Names J.names ρ) :
    Abstract.mk ((Tc T Sr K).bg X ρ h) =
      Abstract.mk (comp (closeCtx (S := S) J X) ((cutShape ρ T Sr K σ).bgR J ρ (fun _ => r₀) h')) :=
  Quotient.sound (SetEquiv.of_iso (closeResEquiv X ρ T Sr K σ J hσJ hσX h r₀ hinj h'))

end

section
variable (X : NameSet Nat) (ρ : Nat → Nat) (Sr : Shape S) (K : Nat)

/-- Fresh names for the edges outside: the binders', and the rest's. -/
abbrev σo : optN K Sr.E → Nat := fresh X (Sr.resN K)

/-- The parameter's names. -/
abbrev Xo : NameSet Nat := paramNames X (Sr.resN K)

/-- The environment inside the binders, opened. -/
abbrev ρo : Nat → Nat := envN K (σo X Sr K) ρ

abbrev σSo : Sr.E → Nat := fun e => σo X Sr K (innerN K e)

omit [NoAtomic S] [Binder S] in
theorem NamesK.clsO {s : Shape S} (h : s.NamesK X ρ K) (ρ' : Nat → Nat) :
    (s.cls (ρo X ρ Sr K)).Names (Xo X Sr K) ρ' :=
  fun v i => cls_envN_names (σo X Sr K) (fresh_mem_param X (Sr.resN K)) (fun _ => mem_param X _)
    (s.port v i) (h v i) ρ'

omit [NoAtomic S] [Binder S] in
theorem names_cutT (T : Shape S) (h : (Tc T Sr K).Names X ρ) (ρ' : Nat → Nat) :
    (T.cls (ρo X ρ Sr K)).Names (Xo X Sr K) ρ' :=
  NamesK.clsO X ρ Sr K (Shape.NamesK.of_resN h).par_left ρ'

omit [NoAtomic S] [Binder S] in
theorem names_cutS (T : Shape S) (h : (Tc T Sr K).Names X ρ) (ρ' : Nat → Nat) :
    (Sr.opn (σSo X Sr K) (ρo X ρ Sr K)).Names (Xo X Sr K) ρ' :=
  fun v i => opn_envN_names (σo X Sr K) (fresh_mem_param X (Sr.resN K)) (fun _ => mem_param X _)
    (Sr.port v i) ((Shape.NamesK.of_resN h).par_right v i) (innerN K) ρ'

end

section
variable {X : NameSet Nat} {ρ : Nat → Nat} {s : Shape S} {hs : s.Names X ρ}
  {J : Iface Nat} {G : Bg S Iface.origin J} {ι : IfaceIso (Iface.origin : Iface Nat) Iface.origin}
  {κ : IfaceIso ⟨1, X⟩ J} (φ : SupportEquivI ι κ (s.bg X ρ hs).lean G.lean)

omit [Binder S] in
theorem occS_ctl (y : G.V) : s.ctl (φ.nodeFrom y) = G.ctrl y := by
  have h2 := congrArg G.lean.ctrl (φ.node_right y)
  exact (h2.symm.trans (φ.ctrl_eq (φ.nodeFrom y))).symm

omit [Binder S] in
theorem occS_prnt (y : G.V) :
    s.prntR (fun _ => (0 : Fin 1)) (.inr (φ.nodeFrom y)) =
      mapParentI κ.symm φ.nodeFrom (G.prnt (.inr y)) :=
  φ.symm.prnt_eq (.inr y)

omit [Binder S] in
theorem occS_up_some {y y' : G.V} (h : G.prnt (.inr y) = .inl y') :
    s.up (φ.nodeFrom y) = some (φ.nodeFrom y') := by
  have h1 := occS_prnt φ y
  rw [h] at h1
  exact Shape.prntR_up _ _ h1

omit [Binder S] in
theorem occS_up_none {y : G.V} {k : Fin J.width} (h : G.prnt (.inr y) = .inr k) :
    s.up (φ.nodeFrom y) = none := by
  have h1 := occS_prnt φ y
  rw [h] at h1
  exact Shape.prntR_none _ _ h1

omit [Binder S] in
/-- **Ports linked alike in the bigraph are linked alike in the shape.** -/
theorem occS_link {y₁ y₂ : G.V} (i₁ : Fin (S.ar (G.ctrl y₁))) (i₂ : Fin (S.ar (G.ctrl y₂)))
    (h : G.link (.inr ⟨y₁, i₁⟩) = G.link (.inr ⟨y₂, i₂⟩))
    (j₁ : Fin (S.ar (s.ctl (φ.nodeFrom y₁)))) (j₂ : Fin (S.ar (s.ctl (φ.nodeFrom y₂))))
    (hj₁ : j₁.val = i₁.val) (hj₂ : j₂.val = i₂.val) :
    (s.port (φ.nodeFrom y₁) j₁).link X ρ (hs _ j₁) = (s.port (φ.nodeFrom y₂) j₂).link X ρ (hs _ j₂) := by
  have l₁ := φ.link_eq (.inr ⟨φ.nodeFrom y₁, j₁⟩) (.inr ⟨y₁, i₁⟩)
    (.port _ _ (φ.node_right y₁) j₁ i₁ hj₁)
  have l₂ := φ.link_eq (.inr ⟨φ.nodeFrom y₂, j₂⟩) (.inr ⟨y₂, i₂⟩)
    (.port _ _ (φ.node_right y₂) j₂ i₂ hj₂)
  have hG : G.lean.link (.inr ⟨y₁, i₁⟩) = G.lean.link (.inr ⟨y₂, i₂⟩) :=
    mapLink_val_injective (by rw [lean_link_val, lean_link_val]; exact h)
  have h3 := congrArg (mapLinkI κ.symm φ.edgeFrom) (l₁.symm.trans (hG.trans l₂))
  rw [mapLinkI_symm κ φ.edgeTo φ.edgeFrom φ.edge_left,
    mapLinkI_symm κ φ.edgeTo φ.edgeFrom φ.edge_left] at h3
  have h4 := congrArg (mapLink Subtype.val) h3
  rw [lean_link_val, lean_link_val] at h4
  exact h4

end

/-! ## Shifting, merging and opening under binders, used by the CCS encodings -/

theorem Ref.shift_mapE' {E F : Type} (f : E → F) (c : Nat) (r : Ref E) :
    (r.mapE f).shift c = (r.shift c).mapE f := Ref.shift_mapE f c r

theorem Ref.shiftN_mapE {E F : Type} (f : E → F) :
    ∀ (k : Nat) (r : Ref E), (r.mapE f).shiftN k = (r.shiftN k).mapE f
  | 0, _ => rfl
  | k + 1, r => by
      show ((r.mapE f).shift 0).shiftN k = ((r.shift 0).shiftN k).mapE f
      rw [Ref.shift_mapE, Ref.shiftN_mapE f k]

/-- Shifting respects isomorphism. -/
def Iso.shiftN {s t : Shape S} (k : Nat) (e : Iso s t) : Iso (s.shiftN k) (t.shiftN k) where
  to := e.to
  fro := e.fro
  left := e.left
  right := e.right
  eto := e.eto
  efro := e.efro
  eleft := e.eleft
  eright := e.eright
  ctl_eq := e.ctl_eq
  up_eq := e.up_eq
  port_eq := fun v i j hij => by
    show (t.port (e.to v) j).shiftN k = ((s.port v i).shiftN k).mapE e.eto
    rw [e.port_eq v i j hij, Ref.shiftN_mapE]

def Iso.shift {s t : Shape S} (c : Nat) (e : Iso s t) : Iso (s.shift c) (t.shift c) where
  to := e.to
  fro := e.fro
  left := e.left
  right := e.right
  eto := e.eto
  efro := e.efro
  eleft := e.eleft
  eright := e.eright
  ctl_eq := e.ctl_eq
  up_eq := e.up_eq
  port_eq := fun v i j hij => by
    show (t.port (e.to v) j).shift c = ((s.port v i).shift c).mapE e.eto
    rw [e.port_eq v i j hij, Ref.shift_mapE]

/-- `k` restrictions inside `j` more: `j + k` of them. -/
def mergeTo {E : Type} (j : Nat) : (k : Nat) → optN k (optN j E) → optN (j + k) E
  | 0, x => x
  | _ + 1, none => none
  | k + 1, some x => some (mergeTo j k x)

def mergeFro {E : Type} (j : Nat) : (k : Nat) → optN (j + k) E → optN k (optN j E)
  | 0, x => x
  | _ + 1, none => none
  | k + 1, some x => some (mergeFro j k x)

theorem merge_left {E : Type} (j : Nat) :
    ∀ (k : Nat) (x : optN k (optN j E)), mergeFro j k (mergeTo j k x) = x
  | 0, _ => rfl
  | _ + 1, none => rfl
  | k + 1, some x => congrArg some (merge_left j k x)

theorem merge_right {E : Type} (j : Nat) :
    ∀ (k : Nat) (x : optN (j + k) E), mergeTo j k (mergeFro j k x) = x
  | 0, _ => rfl
  | _ + 1, none => rfl
  | k + 1, some x => congrArg some (merge_right j k x)

theorem Ref.resN_merge {E : Type} (j : Nat) :
    ∀ (k : Nat) (r : Ref E), (r.resN (j + k)) = ((r.resN j).resN k).mapE (mergeTo j k)
  | 0, r => (Ref.mapE_id _).symm
  | k + 1, r => by
      show (r.resN (j + k)).res = (((r.resN j).resN k).res).mapE (mergeTo j (k + 1))
      have h : ∀ r' : Ref (optN k (optN j E)),
          r'.res.mapE (mergeTo j (k + 1)) = r'.res.mapE (Option.map (mergeTo j k)) := by
        intro r'; cases r' with
        | edge _ => rfl
        | free _ => rfl
        | dang i => cases i <;> rfl
      rw [h, ← Ref.res_mapE, ← Ref.resN_merge j k r]

def Iso.mergeN (j k : Nat) (s : Shape S) : Iso ((s.resN j).resN k) (s.resN (j + k)) where
  to := id
  fro := id
  left := fun _ => rfl
  right := fun _ => rfl
  eto := mergeTo j k
  efro := mergeFro j k
  eleft := merge_left j k
  eright := merge_right j k
  ctl_eq := fun _ => rfl
  up_eq := fun v => by
    show s.up v = (s.up v).map id
    cases s.up v <;> rfl
  port_eq := fun v i i' hij => by
    have : i = i' := Fin.ext hij
    subst this
    exact Ref.resN_merge j k (s.port v i)

def Ref.shiftAtN {E : Type} (c : Nat) : Nat → Ref E → Ref E
  | 0, r => r
  | j + 1, r => (r.shift c).shiftAtN c j

def Shape.shiftAtN (c j : Nat) (s : Shape S) : Shape S where
  V := s.V
  E := s.E
  finV := s.finV
  finE := s.finE
  ctl := s.ctl
  up := s.up
  depth := s.depth
  up_depth := s.up_depth
  port := fun v i => (s.port v i).shiftAtN c j

theorem Ref.shiftAtN_mapE {E F : Type} (f : E → F) (c : Nat) :
    ∀ (j : Nat) (r : Ref E), (r.mapE f).shiftAtN c j = (r.shiftAtN c j).mapE f
  | 0, _ => rfl
  | j + 1, r => by
      show ((r.mapE f).shift c).shiftAtN c j = ((r.shift c).shiftAtN c j).mapE f
      rw [Ref.shift_mapE, Ref.shiftAtN_mapE f c j]

def Iso.shiftAtN {s t : Shape S} (c j : Nat) (e : Iso s t) : Iso (s.shiftAtN c j) (t.shiftAtN c j) where
  to := e.to
  fro := e.fro
  left := e.left
  right := e.right
  eto := e.eto
  efro := e.efro
  eleft := e.eleft
  eright := e.eright
  ctl_eq := e.ctl_eq
  up_eq := e.up_eq
  port_eq := fun v i i' hij => by
    show (t.port (e.to v) i').shiftAtN c j = ((s.port v i).shiftAtN c j).mapE e.eto
    rw [e.port_eq v i i' hij, Ref.shiftAtN_mapE]

theorem Ref.shiftN_eq {E : Type} : ∀ (j : Nat) (r : Ref E), r.shiftN j = r.shiftAtN 0 j
  | 0, _ => rfl
  | j + 1, r => Ref.shiftN_eq j (r.shift 0)

/-- Shifting passes under binders, the cutoff rising. -/
theorem Ref.resN_shift {E : Type} :
    ∀ (k c : Nat) (r : Ref E), (r.resN k).shift c = (r.shift (c + k)).resN k
  | 0, _, _ => rfl
  | k + 1, c, r => by
      show ((r.resN k).res).shift c = ((r.shift (c + (k + 1))).resN k).res
      rw [← Ref.res_shift, Ref.resN_shift k (c + 1) r, Nat.add_right_comm]
      rfl

theorem Ref.resN_shiftAtN {E : Type} (k c : Nat) :
    ∀ (j : Nat) (r : Ref E), (r.resN k).shiftAtN c j = (r.shiftAtN (c + k) j).resN k
  | 0, _ => rfl
  | j + 1, r => by
      show ((r.resN k).shift c).shiftAtN c j = ((r.shift (c + k)).shiftAtN (c + k) j).resN k
      rw [Ref.resN_shift, Ref.resN_shiftAtN k c j]

/-- Shifting a restricted shape shifts inside, past the binders. -/
def Iso.shiftRes (j k : Nat) (s : Shape S) : Iso ((s.resN k).shiftN j) ((s.shiftAtN k j).resN k) where
  to := id
  fro := id
  left := fun _ => rfl
  right := fun _ => rfl
  eto := id
  efro := id
  eleft := fun _ => rfl
  eright := fun _ => rfl
  ctl_eq := fun _ => rfl
  up_eq := fun v => by
    show s.up v = (s.up v).map id
    cases s.up v <;> rfl
  port_eq := fun v i i' hij => by
    have : i = i' := Fin.ext hij
    subst this
    show ((s.port v i).shiftAtN k j).resN k = (((s.port v i).resN k).shiftN j).mapE id
    rw [Ref.mapE_id, Ref.shiftN_eq, Ref.resN_shiftAtN, Nat.zero_add]

namespace Shape

omit [Binder S] in
theorem ctxJ_active (J : Iface Nat) (r₀ : Fin J.width) (ρ : Nat → Nat) (s : Shape S)
    (h : s.Names J.names ρ) : (s.ctxJ J r₀ ρ h).Active :=
  active_of_flat _ (fun i => ⟨i, rfl⟩)

end Shape

theorem Ref.opn_res {E : Type} (σ : Option E → Nat) (ρ : Nat → Nat) :
    ∀ r : Ref E, r.res.opn σ ρ = r.opn (fun e => σ (some e)) (consEnv (σ none) ρ)
  | .edge _ => rfl
  | .free _ => rfl
  | .dang 0 => rfl
  | .dang (_ + 1) => rfl

theorem Ref.opn_resN {E : Type} : ∀ (k : Nat) (σ : optN k E → Nat) (ρ : Nat → Nat) (r : Ref E),
    (r.resN k).opn σ ρ = r.opn (fun e => σ (innerN k e)) (envN k σ ρ)
  | 0, _, _, _ => rfl
  | k + 1, σ, ρ, r => by
      exact (Ref.opn_res (E := optN k E) σ ρ (r.resN k)).trans (Ref.opn_resN k _ _ r)

/-- **Opening under restrictions flattens**: the shape `ν^k (s | t)`, its
    edges and binders opened, is `s | t` opened under the binders' names. -/
def Iso.opnResPar (k : Nat) (s t : Shape S) (σ : optN k (s.E ⊕ t.E) → Nat) (ρ : Nat → Nat) :
    Iso (((s.par t).resN k).opn σ ρ)
      ((s.opn (fun e => σ (innerN k (.inl e))) (envN k σ ρ)).par
        (t.opn (fun e => σ (innerN k (.inr e))) (envN k σ ρ))) where
  to := id
  fro := id
  left := fun _ => rfl
  right := fun _ => rfl
  eto := fun e => e.elim
  efro := fun
    | .inl e => e
    | .inr e => e
  eleft := fun e => e.elim
  eright := fun
    | .inl e => e.elim
    | .inr e => e.elim
  ctl_eq := fun
    | .inl _ => rfl
    | .inr _ => rfl
  up_eq := fun
    | .inl v => by
        show (s.up v).map Sum.inl = ((s.up v).map Sum.inl).map id
        cases s.up v <;> rfl
    | .inr v => by
        show (t.up v).map Sum.inr = ((t.up v).map Sum.inr).map id
        cases t.up v <;> rfl
  port_eq := fun
    | .inl v, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        show ((s.port v i).opn _ _).mapE Sum.inl = ((((s.port v i).mapE Sum.inl).resN k).opn σ ρ).mapE _
        rw [Ref.opn_resN, Ref.opn_mapE]
        cases (s.port v i) <;> rfl
    | .inr v, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        show ((t.port v i).opn _ _).mapE Sum.inr = ((((t.port v i).mapE Sum.inr).resN k).opn σ ρ).mapE _
        rw [Ref.opn_resN, Ref.opn_mapE]
        cases (t.port v i) <;> rfl

/-- Opening by pointwise equal maps. -/
def Iso.opnCongr (s : Shape S) {f g : s.E → Nat} {ρ₁ ρ₂ : Nat → Nat} (hf : ∀ e, f e = g e)
    (hρ : ∀ i, ρ₁ i = ρ₂ i) : Iso (s.opn f ρ₁) (s.opn g ρ₂) where
  to := id
  fro := id
  left := fun _ => rfl
  right := fun _ => rfl
  eto := id
  efro := id
  eleft := fun _ => rfl
  eright := fun _ => rfl
  ctl_eq := fun _ => rfl
  up_eq := fun v => by
    show s.up v = (s.up v).map id
    cases s.up v <;> rfl
  port_eq := fun v i j hij => by
    have : i = j := Fin.ext hij
    subst this
    show (s.port v i).opn g ρ₂ = ((s.port v i).opn f ρ₁).mapE id
    rw [Ref.mapE_id]
    cases s.port v i with
    | edge e => exact congrArg Ref.free (hf e).symm
    | free _ => rfl
    | dang k => exact congrArg Ref.free (hρ k).symm

omit [NoAtomic S] [Binder S] in
/-- The names of a shape, read off its opening. -/
theorem Shape.names_of_opn {s : Shape S} {σ : s.E → Nat} {ρ ρ' : Nat → Nat} {Y : NameSet Nat}
    (h : (s.opn σ ρ).Names Y ρ') : s.Names Y ρ := by
  intro v i n hn
  apply h v i n
  have key : ∀ r : Ref s.E, n ∈ r.fv ρ 0 → n ∈ (r.opn σ ρ).fv ρ' 0
    | .edge _, hn => absurd hn List.not_mem_nil
    | .free _, hn => hn
    | .dang k, hn => by
        have h1 : n ∈ (if k < 0 then [] else [ρ (k - 0)]) := hn
        rw [if_neg (Nat.not_lt_zero k), Nat.sub_zero] at h1
        exact h1
  exact key _ hn

end Bigraph.Shapes
