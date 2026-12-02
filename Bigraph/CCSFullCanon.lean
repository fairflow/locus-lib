/-
  **The widened CCS check, completeness, the process side**: a process is
  rearranged around the positions where a rule occurs, up to structural
  congruence, by isomorphisms that track positions; and the rearranged
  process is a rule instance in an explicit context.

  Restriction is iterated (`Shape.resN`) and so is shifting
  (`Shape.shiftN`), both defined so that the nodes stay the same type:
  positions then need no transport.
-/
import Bigraph.CCSFullComplete

set_option autoImplicit false

namespace Bigraph.CCSFull

open Bigraph Bg
open Bigraph.Shapes hiding Chan
open Locus.CCSFull (Chan Act Proc Sum SC SCS Red InSum co NamesIn)

/-! ## Iterated restriction -/

def Proc.resN : Nat → Proc → Proc
  | 0, p => p
  | k + 1, p => .res (Proc.resN k p)

def Proc.shiftN : Nat → Proc → Proc
  | 0, p => p
  | k + 1, p => Proc.shiftN k (p.shift 0)

/-! ## Isomorphisms for iterated restriction and shifting -/

theorem mapN_comp {E F G : Type} (f : E → F) (g : F → G) :
    ∀ (k : Nat) (x : optN k E), mapN g k (mapN f k x) = mapN (fun e => g (f e)) k x
  | 0, _ => rfl
  | _ + 1, none => rfl
  | k + 1, some x => congrArg some (mapN_comp f g k x)

/-- The shape of an iterated shift. -/
def shiftNP : (k : Nat) → (p : Proc) → Iso (shapeP (Proc.shiftN k p)) ((shapeP p).shiftN k)
  | 0, p => Iso.refl (shapeP p)
  | k + 1, p => (shiftNP k (p.shift 0)).trans (Iso.shiftN k (shiftP 0 p))

/-- The shape of an iterated restriction. -/
def resNP : (k : Nat) → (p : Proc) → Iso (shapeP (Proc.resN k p)) ((shapeP p).resN k)
  | 0, p => Iso.refl (shapeP p)
  | k + 1, p => Iso.res (resNP k p)

theorem resParN_to : ∀ (k : Nat) (s t : Shape sig) (x : (s.par (t.resN k)).V), (resParN k s t).to x = x
  | 0, _, _, _ => rfl
  | k + 1, s, t, x => resParN_to k (s.shift 0) t x

/-! ## Shifting at a cutoff, iterated -/

def Proc.shiftAtN (c : Nat) : Nat → Proc → Proc
  | 0, p => p
  | j + 1, p => Proc.shiftAtN c j (p.shift c)

def shiftAtNP (c : Nat) : (j : Nat) → (p : Proc) →
    Iso (shapeP (Proc.shiftAtN c j p)) ((shapeP p).shiftAtN c j)
  | 0, p => Iso.refl (shapeP p)
  | j + 1, p => (shiftAtNP c j (p.shift c)).trans (Iso.shiftAtN c j (shiftP c p))

/-! ## Restrictions to the front: the prenex form -/

theorem Proc.resN_shift : ∀ (k c : Nat) (b : Proc), (Proc.resN k b).shift c = Proc.resN k (b.shift (c + k))
  | 0, _, _ => rfl
  | k + 1, c, b => by
      show Proc.res ((Proc.resN k b).shift (c + 1)) = Proc.res (Proc.resN k (b.shift (c + (k + 1))))
      rw [Proc.resN_shift k (c + 1) b, Nat.add_right_comm]
      rfl

theorem Proc.shiftN_resN (k : Nat) :
    ∀ (j : Nat) (b : Proc), Proc.shiftN j (Proc.resN k b) = Proc.resN k (Proc.shiftAtN k j b)
  | 0, _ => rfl
  | j + 1, b => by
      show Proc.shiftN j ((Proc.resN k b).shift 0) = Proc.resN k (Proc.shiftAtN k j (b.shift k))
      rw [Proc.resN_shift, Nat.zero_add, Proc.shiftN_resN k j]

theorem Proc.resN_resN (k₁ : Nat) (Z : Proc) :
    ∀ k₂ : Nat, Proc.resN k₂ (Proc.resN k₁ Z) = Proc.resN (k₁ + k₂) Z
  | 0 => rfl
  | k₂ + 1 => congrArg Proc.res (Proc.resN_resN k₁ Z k₂)

theorem SC.resNCong {X Y : Proc} (h : SC X Y) : ∀ k : Nat, SC (Proc.resN k X) (Proc.resN k Y)
  | 0 => h
  | k + 1 => .resCong (SC.resNCong h k)

theorem SC.resParN : ∀ (k : Nat) (X Y : Proc),
    SC (.par X (Proc.resN k Y)) (Proc.resN k (.par (Proc.shiftN k X) Y))
  | 0, _, _ => .refl _
  | k + 1, X, Y => .trans (.resPar X (Proc.resN k Y) rfl) (.resCong (SC.resParN k (X.shift 0) Y))

/-- No restriction at the top: only parallel compositions above the
    components. -/
def _root_.Locus.CCSFull.Proc.NoTopRes : Proc → Prop
  | .res _ => False
  | .par p q => p.NoTopRes ∧ q.NoTopRes
  | _ => True

theorem Proc.noTopRes_shift (c : Nat) : ∀ {p : Proc}, p.NoTopRes → (p.shift c).NoTopRes
  | .nil, _ => trivial
  | .par _ _, h => ⟨Proc.noTopRes_shift c h.1, Proc.noTopRes_shift c h.2⟩
  | .res _, h => h.elim
  | .sum _, _ => trivial
  | .rep _ _, _ => trivial

theorem Proc.noTopRes_shiftAtN (c : Nat) : ∀ (j : Nat) {p : Proc}, p.NoTopRes →
    (Proc.shiftAtN c j p).NoTopRes
  | 0, _, h => h
  | j + 1, _, h => Proc.noTopRes_shiftAtN c j (Proc.noTopRes_shift c h)

theorem Proc.noTopRes_shiftN : ∀ (j : Nat) {p : Proc}, p.NoTopRes → (Proc.shiftN j p).NoTopRes
  | 0, _, h => h
  | j + 1, _, h => Proc.noTopRes_shiftN j (Proc.noTopRes_shift 0 h)

/-- **The prenex form**: every restriction at the top brought to the front,
    by an isomorphism that keeps track of positions. -/
structure PNF (p : Proc) where
  k : Nat
  body : Proc
  noTop : body.NoTopRes
  sc : SC p (Proc.resN k body)
  iso : Iso (shapeP p) ((shapeP body).resN k)

def pnf : (p : Proc) → PNF p
  | .nil => ⟨0, .nil, trivial, .refl _, Iso.refl _⟩
  | .sum m => ⟨0, .sum m, trivial, .refl _, Iso.refl _⟩
  | .rep α q => ⟨0, .rep α q, trivial, .refl _, Iso.refl _⟩
  | .res p =>
      let r := pnf p
      ⟨r.k + 1, r.body, r.noTop, .resCong r.sc, Iso.res r.iso⟩
  | .par p q =>
      let a := pnf p
      let b := pnf q
      { k := a.k + b.k
        body := .par (Proc.shiftAtN a.k b.k a.body) (Proc.shiftN a.k b.body)
        noTop := ⟨Proc.noTopRes_shiftAtN _ _ a.noTop, Proc.noTopRes_shiftN _ b.noTop⟩
        sc := by
          refine .trans (.parCong a.sc b.sc) (.trans (SC.resParN b.k _ _) ?_)
          rw [Proc.shiftN_resN]
          refine .trans (SC.resNCong (.parComm _ _) b.k) ?_
          refine .trans (SC.resNCong (SC.resParN a.k _ _) b.k) ?_
          rw [Proc.resN_resN]
          exact SC.resNCong (.parComm _ _) _
        iso :=
          (Iso.par a.iso b.iso).trans <|
          (resParN b.k _ _).trans <|
          (Iso.resN b.k (Iso.par (Iso.shiftRes b.k a.k _) (Iso.refl _))).trans <|
          (Iso.resN b.k (Iso.parComm _ _)).trans <|
          (Iso.resN b.k (resParN a.k _ _)).trans <|
          (Iso.mergeN a.k b.k _).trans <|
          (Iso.resN (a.k + b.k) (Iso.parComm _ _)).trans <|
          Iso.resN (a.k + b.k) (Iso.par (shiftAtNP a.k b.k a.body).symm (shiftNP a.k b.body).symm) }

/-! ## Splitting out the components the rule matched -/

/-- A top-level component: a sum, or a replicated prefix. -/
abbrev Comp := Sum ⊕ (Act × Proc)

def compProc : Comp → Proc
  | .inl m => .sum m
  | .inr (α, q) => .rep α q

/-- Its top node. -/
def compTop : (c : Comp) → (shapeP (compProc c)).V
  | .inl _ => none
  | .inr _ => none

theorem compTop_only : ∀ (c : Comp) (x : (shapeP (compProc c)).V),
    (shapeP (compProc c)).up x = none → x = compTop c
  | .inl _, none, _ => rfl
  | .inl _, some _, h => nomatch h
  | .inr _, none, _ => rfl
  | .inr _, some _, h => nomatch h

/-- A component split out of a body with no restriction at the top. -/
structure STop (b : Proc) (u : (shapeP b).V) where
  c : Comp
  rest : Proc
  restNT : rest.NoTopRes
  sc : SC b (.par (compProc c) rest)
  iso : Iso (shapeP b) ((shapeP (compProc c)).par (shapeP rest))
  iso_u : iso.to u = .inl (compTop c)

def splitTop : (b : Proc) → b.NoTopRes → (u : (shapeP b).V) → (shapeP b).up u = none → STop b u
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
      let s := splitTop b₁ h.1 u (up_par_inl_none hu)
      { c := s.c, rest := .par s.rest b₂, restNT := ⟨s.restNT, h.2⟩,
        sc := .trans (.parCong s.sc (.refl _)) (.parAssoc _ _ _),
        iso := (Iso.par s.iso (Iso.refl _)).trans (Iso.parAssoc _ _ _),
        iso_u := by
          show Iso.assocTo (Sum.inl (s.iso.to u)) = _
          rw [s.iso_u]; rfl }
  | .par b₁ b₂, h, .inr u, hu =>
      let s := splitTop b₂ h.2 u (up_par_inr_none hu)
      { c := s.c, rest := .par b₁ s.rest, restNT := ⟨h.1, s.restNT⟩,
        sc := .trans (.parCong (.refl _) s.sc) (.trans (.symm (.parAssoc _ _ _))
          (.trans (.parCong (.parComm _ _) (.refl _)) (.parAssoc _ _ _))),
        iso := (Iso.par (Iso.refl _) s.iso).trans (((Iso.parAssoc _ _ _).symm.trans
          (Iso.par (Iso.parComm _ _) (Iso.refl _))).trans (Iso.parAssoc _ _ _)),
        iso_u := by
          show Iso.assocTo (Sum.map Sum.swap id (Iso.assocFro (Sum.inr (s.iso.to u)))) = _
          rw [s.iso_u]; rfl }

/-- Two components split out, in order. -/
structure STop2 (b : Proc) (u v : (shapeP b).V) where
  c₁ : Comp
  c₂ : Comp
  rest : Proc
  sc : SC b (.par (.par (compProc c₁) (compProc c₂)) rest)
  iso : Iso (shapeP b) (((shapeP (compProc c₁)).par (shapeP (compProc c₂))).par (shapeP rest))
  iso_u : iso.to u = .inl (.inl (compTop c₁))
  iso_v : iso.to v = .inl (.inr (compTop c₂))

theorem split2_notInl {b : Proc} {u v : (shapeP b).V} (s : STop b u) (hv : (shapeP b).up v = none)
    (hne : u ≠ v) : ∀ a, s.iso.to v ≠ .inl a := by
  intro a ha
  have h1 := s.iso.up_none hv
  rw [ha] at h1
  have h2 := compTop_only s.c a (up_par_inl_none h1)
  rw [h2, ← s.iso_u] at ha
  exact hne (s.iso.to_inj ha).symm

def split2Top (b : Proc) (h : b.NoTopRes) (u v : (shapeP b).V) (hu : (shapeP b).up u = none)
    (hv : (shapeP b).up v = none) (hne : u ≠ v) : STop2 b u v :=
  let s₁ := splitTop b h u hu
  let y := fromInr (s₁.iso.to v) (split2_notInl s₁ hv hne)
  have hy : s₁.iso.to v = .inr y := (fromInr_spec _ _).symm
  have hyu : (shapeP s₁.rest).up y = none := by
    have h1 := s₁.iso.up_none hv
    rw [hy] at h1
    exact up_par_inr_none h1
  let s₂ := splitTop s₁.rest s₁.restNT y hyu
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
structure SSum (m : Sum) (s : (shapeS m).V) where
  α : Act
  cont : Proc
  R : Shape sig
  ins : InSum α cont m
  iso : Iso (shapeS m) (((shapeP cont).node (Lab.pre α)).par R)
  iso_s : iso.to s = .inl none

def splitSum : (m : Sum) → (s : (shapeS m).V) → (shapeS m).up s = none → SSum m s
  | .pre α p, none, _ => ⟨α, p, Shape.empty, .here, (Iso.parNil _).symm, rfl⟩
  | .pre _ _, some _, h => nomatch h
  | .plus m n, .inl s, h =>
      let r := splitSum m s (up_par_inl_none h)
      ⟨r.α, r.cont, r.R.par (shapeS n), .left r.ins,
        (Iso.par r.iso (Iso.refl _)).trans (Iso.parAssoc _ _ _), by
          show Iso.assocTo (Sum.inl (r.iso.to s)) = _
          rw [r.iso_s]; rfl⟩
  | .plus m n, .inr s, h =>
      let r := splitSum n s (up_par_inr_none h)
      ⟨r.α, r.cont, (shapeS m).par r.R, .right r.ins,
        (Iso.par (Iso.refl _) r.iso).trans (((Iso.parAssoc _ _ _).symm.trans
          (Iso.par (Iso.parComm _ _) (Iso.refl _))).trans (Iso.parAssoc _ _ _)), by
          show Iso.assocTo (Sum.map Sum.swap id (Iso.assocFro (Sum.inr (r.iso.to s)))) = _
          rw [r.iso_s]; rfl⟩

/-! ## The canonical rule instance -/

section Canon

variable {m : Nat} (X : NameSet Nat) (ρ : Nat → Nat) (T Sr : Shape sig) (K : Nat)

/-- Fresh names for its edges, binders included. -/
abbrev σc : (Tc T Sr K).E → Nat := fresh X (Tc T Sr K)

/-- The parameter's names. -/
abbrev Xc : NameSet Nat := paramNames X (Tc T Sr K)

/-- The environment inside the binders, opened. -/
abbrev ρK : Nat → Nat := envN K (σc X T Sr K) ρ

abbrev σT : T.E → Nat := fun e => σc X T Sr K (innerN K (.inl e))
abbrev σS : Sr.E → Nat := fun e => σc X T Sr K (innerN K (.inr e))

abbrev r₁ (a : Nat) (Y : NameSet Nat) : Fin (ruleFace a Y).width := ⟨0, Nat.one_pos⟩

variable (h : (Tc T Sr K).Names X ρ)

include h in
theorem hOpnX : ((Tc T Sr K).opn (σc X T Sr K) ρ).Names (Xc X T Sr K) ρ :=
  Shape.opn_names h (fun _ => mem_param X _) _ (fresh_mem_param X _) ρ

include h in
theorem hFlat : ((T.opn (σT X T Sr K) (ρK X ρ T Sr K)).par
    (Sr.opn (σS X T Sr K) (ρK X ρ T Sr K))).Names (Xc X T Sr K) ρ :=
  (Iso.opnResPar K T Sr (σc X T Sr K) ρ).names (hOpnX X ρ T Sr K h)

include h in
theorem hTopn : (T.opn (σT X T Sr K) (ρK X ρ T Sr K)).Names (Xc X T Sr K) ρ :=
  Shape.names_par_left (hFlat X ρ T Sr K h)

include h in
theorem hSopn : (Sr.opn (σS X T Sr K) (ρK X ρ T Sr K)).Names (Xc X T Sr K) ρ :=
  Shape.names_par_right (hFlat X ρ T Sr K h)

theorem face_of_param (a : Nat) {x : Nat} (hx : x ∈ (Xc X T Sr K).names) :
    x ∈ (ruleFace a (Xc X T Sr K)).names.names :=
  NameSet.mem_union_right hx

/-- The canonical context: the rest beside the site, every opened name of
    `X`'s complement closed. -/
abbrev Dc (a : Nat) : Bg sig (ruleFace a (Xc X T Sr K)) ⟨1, X⟩ :=
  comp (closeCtx (ruleFace a (Xc X T Sr K)) X)
    ((Sr.opn (σS X T Sr K) (ρK X ρ T Sr K)).ctxJ (ruleFace a (Xc X T Sr K))
      (r₁ a (Xc X T Sr K)) ρ
      (Shape.names_mono (hSopn X ρ T Sr K h) (fun _ => face_of_param X T Sr K a)))

variable (a : Nat) (R : SShape sig m) (M : MShape sig m) (hM : M.s.Names (Xc X T Sr K) ρ)
  (e : Iso (T.opn (σT X T Sr K) (ρK X ρ T Sr K)) (plug a R M))

/-- **The canonical instance**: `ν^K (T | rest)` is the rule `R`, plugged
    with `M`, in the canonical context, by an explicit equivalence. -/
noncomputable def canonEquiv :=
  let J := ruleFace a (Xc X T Sr K)
  let hJ1 : ((Tc T Sr K).opn (σc X T Sr K) ρ).Names J.names ρ :=
    Shape.names_mono (hOpnX X ρ T Sr K h) (fun _ => face_of_param X T Sr K a)
  let hS := Shape.names_mono (hSopn X ρ T Sr K h) (fun _ => face_of_param X T Sr K a)
  let i1 := (Iso.opnResPar K T Sr (σc X T Sr K) ρ).trans (Iso.par e (Iso.refl _))
  let hPS := i1.names hJ1
  let hP := Shape.names_par_left hPS
  let inner :=
    (i1.equivR (J := J) (stop := fun _ => r₁ a _) (ttop := fun _ => r₁ a _) (fun _ => rfl) hJ1 hPS).trans
      ((parEquivJ J (r₁ a _) ρ (plug a R M) _ hP hS).trans
        (compCongr (SupportEquiv.refl _) (plugEquiv a R M (Xc X T Sr K) ρ hM hP).symm))
  (closeOpnEquiv (Tc T Sr K) X ρ h J (r₁ a _) (σc X T Sr K) (fresh_inj X _)
      (fresh_mem_face a X _) (fresh_not_mem X _) hJ1).trans
    ((leanCongrI (compCongr (SupportEquiv.refl (closeCtx J X)) inner).toSelfI).trans
      (leanCongrI (assoc (closeCtx J X) _ _).toSelfI))

/-- **It sends the rule's positions to the rule's nodes.** -/
theorem canonEquiv_rN {t : T.V} {r : R.V} (he : e.to t = .inr r) :
    (canonEquiv X ρ T Sr K h a R M hM e).nodeTo (.inl t) =
      rN R a (M.bg (Xc X T Sr K) ρ hM) (Dc X ρ T Sr K h a) r := by
  show PlaceGraph.sumAssoc (Sum.inl (Sum.inl ((plugEquiv a R M (Xc X T Sr K) ρ hM _).nodeFrom
    (e.to t)))) = _
  rw [he]
  rfl

end Canon

/-! ## The canonical reactum is the reduct -/

theorem mapN_innerN {E F : Type} (f : E → F) : ∀ (k : Nat) (x : E), mapN f k (innerN k x) = innerN k (f x)
  | 0, _ => rfl
  | k + 1, x => congrArg some (mapN_innerN f k x)

theorem mapN_inj {E F : Type} {f : E → F} (hf : ∀ x y, f x = f y → x = y) :
    ∀ (k : Nat) (x y : optN k E), mapN f k x = mapN f k y → x = y
  | 0, x, y, h => hf x y h
  | _ + 1, none, none, _ => rfl
  | k + 1, some x, some y, h => congrArg some (mapN_inj hf k x y (Option.some.inj h))
  | _ + 1, none, some _, h => by cases h
  | _ + 1, some _, none, h => by cases h

theorem envN_mapN {E F : Type} (f : E → F) : ∀ (k : Nat) (σ : optN k F → Nat) (ρ : Nat → Nat) (i : Nat),
    envN k (fun x => σ (mapN f k x)) ρ i = envN k σ ρ i
  | 0, _, _, _ => rfl
  | k + 1, σ, ρ, i => envN_mapN f k (fun y => σ (some y)) (consEnv (σ none) ρ) i

section CanonReactum

variable {m m' : Nat} (X : NameSet Nat) (ρ : Nat → Nat) (T Sr : Shape sig) (K : Nat)
  (h : (Tc T Sr K).Names X ρ) (a : Nat) (R' : SShape sig m') (ϱ : Fin m' → Fin m) (M : MShape sig m)
  (hM : M.s.Names (Xc X T Sr K) ρ) (hE : M.s.E → False) (T' : Shape sig) (emb : T'.E → T.E)
  (hemb : ∀ x y, emb x = emb y → x = y)
  (e' : Iso (T'.opn (fun x => σT X T Sr K (emb x)) (ρK X ρ T Sr K)) (plug a R' (M.copy ϱ)))
  (h' : (Tc T' Sr K).Names X ρ)

/-- The reduct's edges among the redex's. -/
abbrev embc : (Tc T' Sr K).E → (Tc T Sr K).E := mapN (Sum.map emb id) K

include hemb in
theorem embc_inj : ∀ x y, embc T Sr K T' emb x = embc T Sr K T' emb y → x = y :=
  mapN_inj (fun
    | .inl x, .inl y, hxy => congrArg Sum.inl (hemb x y (Sum.inl.inj hxy))
    | .inr _, .inr _, hxy => congrArg Sum.inr (Sum.inr.inj hxy)
    | .inl _, .inr _, hxy => by cases hxy
    | .inr _, .inl _, hxy => by cases hxy) K

include e' hemb in
/-- **The canonical reactum is the reduct.** -/
theorem canon_reactum :
    Abstract.mk ((Tc T' Sr K).bg X ρ h') =
      Abstract.mk (Gy R' ϱ a (M.bg (Xc X T Sr K) ρ hM) (fun e _ => hE e) (Dc X ρ T Sr K h a)) := by
  let J := ruleFace a (Xc X T Sr K)
  let σ'' : (Tc T' Sr K).E → Nat := fun x => σc X T Sr K (embc T Sr K T' emb x)
  have hσJ : ∀ x, σ'' x ∈ J.names.names := fun x => fresh_mem_face a X _ _
  have hJ1 : ((Tc T' Sr K).opn σ'' ρ).Names J.names ρ :=
    Shape.opn_names h' (fun _ => mem_face a X _) _ hσJ ρ
  have hEnv : ∀ i, envN K σ'' ρ i = ρK X ρ T Sr K i :=
    envN_mapN (Sum.map emb id) K (σc X T Sr K) ρ
  -- the flattened reduct, opened, and the same with the redex's names
  let i0 := Iso.opnResPar K T' Sr σ'' ρ
  let i1 := Iso.par
    (Iso.opnCongr T' (f := fun x => σ'' (innerN K (.inl x))) (g := fun x => σT X T Sr K (emb x))
      (fun x => congrArg (σc X T Sr K) (mapN_innerN (Sum.map emb id) K (.inl x))) hEnv)
    (Iso.opnCongr Sr (f := fun x => σ'' (innerN K (.inr x))) (g := σS X T Sr K)
      (fun x => congrArg (σc X T Sr K) (mapN_innerN (Sum.map emb id) K (.inr x))) hEnv)
  let i2 := Iso.par e' (Iso.refl (Sr.opn (σS X T Sr K) (ρK X ρ T Sr K)))
  let ifull := (i0.trans i1).trans i2
  have hPS := ifull.names hJ1
  have hP := Shape.names_par_left hPS
  have hS := Shape.names_par_right hPS
  refine (close_opn (Tc T' Sr K) X ρ h' J (r₁ a _) σ'' (fun x y hxy =>
    embc_inj T Sr K T' emb hemb x y (fresh_inj X _ _ _ hxy)) hσJ
    (fun x => fresh_not_mem X _ _) hJ1).trans ?_
  refine (Abstract.mk_comp_right _ (Abstract.sound (ifull.equivR (J := J)
    (stop := fun _ => r₁ a _) (ttop := fun _ => r₁ a _) (fun _ => rfl) hJ1 hPS))).trans ?_
  refine (Abstract.mk_comp_right _ (Abstract.sound
    (parEquivJ J (r₁ a _) ρ (plug a R' (M.copy ϱ)) _ hP hS))).trans ?_
  refine (Abstract.comp_assoc _ _ _).trans ?_
  refine Abstract.mk_comp_right _ ?_
  refine (plug_mk a R' (M.copy ϱ) (Xc X T Sr K) ρ (fun x i => hM x.2.val i) hP).symm.trans ?_
  exact Abstract.mk_comp_right _ (MShape.inst_mk ϱ M (Xc X T Sr K) ρ hM hE).symm

end CanonReactum

end Bigraph.CCSFull

/-! ## Axiom bounds -/

