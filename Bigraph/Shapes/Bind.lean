/-
  **Binding**, generic in the signature: which ports bind outward and a
  restriction control whose one port binds (`Binder S`); dangling indices
  named (`cls`); bound edges (`Shape.Bound`); parameters whose edges lie in
  regions, and their copies, edges too (`MShape.Loc`, `copyB`); the
  parameter bigraph binding-discrete; a binder sitting in a region (`TopNu`).
  Written for the CCS encoding with restriction as a node
  (`Bigraph/CCSBind.lean`, `Bigraph/CCSBindSound.lean`) and made generic for
  the π-calculus (`Pi/`).
-/
import Bigraph.Shapes.Agent

set_option autoImplicit false

namespace Bigraph.Shapes

open Bigraph Bg

/-- **A signature with binders**: which ports bind outward (`ob`), and a
    restriction control `nu` of one port, which binds. -/
class Binder {C : Type} (S : Sig C) where
  binds : OutBind S
  nu : C
  nu_ar : S.ar nu = 1
  binds_nu : ∀ i, binds nu i = true

variable {C : Type} {S : Sig C} [NoAtomic S] [Binder S]

/-- Which ports bind outward. -/
abbrev ob : OutBind S := Binder.binds

/-- The binder control. -/
abbrev nuC : C := Binder.nu S

omit [NoAtomic S] in
theorem nuC_ar : S.ar (nuC (S := S)) = 1 := Binder.nu_ar

/-- The one port of a binder. -/
def nuPort : Fin (S.ar (nuC (S := S))) := ⟨0, by rw [nuC_ar]; exact Nat.one_pos⟩

omit [NoAtomic S] in
theorem ob_nuC (i : Fin (S.ar (nuC (S := S)))) : ob (nuC (S := S)) i = true := Binder.binds_nu i

/-- The label of a binder on channel `c`. -/
def nuLab (c : Chan) : Lab S := ⟨nuC (S := S), fun _ => c⟩

def ssInst : Fin 2 → Fin 4 := fun s => match s.val with
  | 0 => 0
  | _ => 2

theorem ssInst_eq_zero {j : Fin 2} (h : (0 : Fin 4) = ssInst j) : j = 0 := by
  rcases fin2_cases j with rfl | rfl
  · rfl
  · cases h

theorem ssInst_eq_two {j : Fin 2} (h : (2 : Fin 4) = ssInst j) : j = 1 := by
  rcases fin2_cases j with rfl | rfl
  · cases h
  · rfl

theorem ssInst_ne_one {j : Fin 2} (h : (1 : Fin 4) = ssInst j) : False := by
  rcases fin2_cases j with rfl | rfl <;> cases h

theorem ssInst_ne_three {j : Fin 2} (h : (3 : Fin 4) = ssInst j) : False := by
  rcases fin2_cases j with rfl | rfl <;> cases h

/-- The binder of the innermost restriction: a `nu` node on index `0`. -/
def nuS : Shape S := Shape.empty.node (nuLab (.bound 0))

/-- Under one more binder, the binder node does not move. -/
def Iso.nuShift (k : Nat) : Iso (nuS (S := S)) ((nuS (S := S)).shift (k + 1)) :=
  (Iso.node' (nuLab (.bound 0)) (Iso.emptyShift (k + 1))).trans
    (Iso.nodeShift (k + 1) (nuLab (.bound 0)) Shape.empty)

omit [NoAtomic S] in
theorem nuS_fv {E : Type} (ρ : Nat → Nat) (k n : Nat) (f : (nuS (S := S)).E → E) (i : Fin (S.ar ((nuS (S := S)).ctl none))) :
    n ∉ ((((nuS (S := S)).port none i).mapE f).res).fv ρ k := by
  intro h
  exact absurd h List.not_mem_nil

/-- A dangling index, named by `ρ`; edges and free names stay. -/
def Ref.cls {E : Type} (ρ : Nat → Nat) : Ref E → Ref E
  | .edge e => .edge e
  | .free n => .free n
  | .dang i => .free (ρ i)

/-- A shape with its dangling indices named. -/
def Shape.cls (s : Shape S) (ρ : Nat → Nat) : Shape S where
  V := s.V
  E := s.E
  finV := s.finV
  finE := s.finE
  ctl := s.ctl
  up := s.up
  depth := s.depth
  up_depth := s.up_depth
  port := fun v i => (s.port v i).cls ρ

omit [NoAtomic S] [Binder S] in
theorem Shape.cls_names {s : Shape S} {X : NameSet Nat} {ρ : Nat → Nat} (h : s.Names X ρ)
    (ρ' : Nat → Nat) : (s.cls ρ).Names X ρ' := by
  intro v i n hn
  have key : ∀ r : Ref s.E, (∀ n ∈ r.fv ρ 0, n ∈ X.names) → n ∈ (r.cls ρ).fv ρ' 0 → n ∈ X.names
    | .edge _, _, hn => absurd hn List.not_mem_nil
    | .free m, h, hn => h n hn
    | .dang k, h, hn => by
        rw [List.mem_singleton.mp hn]
        exact h _ (Ref.mem_fv_dang ρ k)
  exact key _ (h v i) hn

omit [Binder S] in
/-- **Naming the dangling indices changes no link.** -/
theorem Shape.cls_mk (s : Shape S) (J : Iface Nat) (ρ ρ' : Nat → Nat) (top : s.V → Fin J.width)
    (h : s.Names J.names ρ) (h' : (s.cls ρ).Names J.names ρ') :
    Abstract.mk (s.bgR J ρ top h) = Abstract.mk ((s.cls ρ).bgR J ρ' top h') := by
  refine Abstract.sound (agentEquiv (G := s.bgR J ρ top h) (H := (s.cls ρ).bgR J ρ' top h')
    id id (fun _ => rfl) (fun _ => rfl) id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ ?_)
  · intro v
    show (s.cls ρ).prntR top (.inr v) = mapParentI _ id (s.prntR top (.inr v))
    simp only [Shape.prntR, Shape.cls]
    cases s.up v <;> rfl
  · intro v i j hij
    have : i = j := Fin.ext hij
    subst this
    show ((s.port v i).cls ρ).link J.names ρ' (h' v i) = mapLinkI _ id ((s.port v i).link J.names ρ (h v i))
    have key : ∀ (r : Ref s.E) hr hr', (r.cls ρ).link J.names ρ' hr' =
        mapLinkI (IfaceIso.ofMem (I := J) (J := J) rfl (fun _ => Iff.rfl)) id (r.link J.names ρ hr)
      | .edge _, _, _ => rfl
      | .free _, _, _ => rfl
      | .dang _, _, _ => rfl
    exact key _ _ _

omit [Binder S] in
/-- **A face that is the same set of names gives the same agent.** -/
theorem Shape.face_mk (s : Shape S) {J J' : Iface Nat} (hw : J.width = J'.width)
    (hn : ∀ a, a ∈ J.names.names ↔ a ∈ J'.names.names) (ρ : Nat → Nat)
    (top : s.V → Fin J.width) (h : s.Names J.names ρ) (h' : s.Names J'.names ρ) :
    Abstract.mk (s.bgR J ρ top h) = Abstract.mk (s.bgR J' ρ (fun v => Fin.cast hw (top v)) h') := by
  refine Abstract.soundM (hIw := rfl) (hIn := fun _ => Iff.rfl) (hJw := hw) (hJn := hn)
    { nodeTo := id, nodeFrom := id, edgeTo := id, edgeFrom := id
      node_left := fun _ => rfl, node_right := fun _ => rfl
      edge_left := fun _ => rfl, edge_right := fun _ => rfl
      ctrl_eq := fun _ => rfl
      prnt_eq := ?_, link_eq := ?_ }
  · intro w
    cases w with
    | inl x => exact x.elim0
    | inr v =>
        show s.prntR (fun v => Fin.cast hw (top v)) (.inr v) = mapParentI _ id (s.prntR top (.inr v))
        simp only [Shape.prntR]
        cases s.up v <;> rfl
  · intro p q hpq
    cases hpq with
    | name x _ _ => exact absurd x.property List.not_mem_nil
    | port v w hvw i j hij =>
        subst hvw
        have : i = j := Fin.ext hij
        subst this
        show (s.port v i).link J'.names ρ (h' v i) = mapLinkI _ id ((s.port v i).link J.names ρ (h v i))
        have key : ∀ (r : Ref s.E) hr hr', r.link J'.names ρ hr' =
            mapLinkI (IfaceIso.ofMem hw hn) id (r.link J.names ρ hr)
          | .edge _, _, _ => rfl
          | .free _, _, _ => rfl
          | .dang _, _, _ => rfl
        exact key _ _ _

/-- **Every edge is bound, and every binder binds an edge.** -/
def Shape.Bound (s : Shape S) : Prop :=
  (∀ e : s.E, ∃ v i, ob (s.ctl v) i = true ∧ s.port v i = .edge e) ∧
  (∀ v i, ob (s.ctl v) i = true → ∃ e, s.port v i = .edge e)

theorem Ref.mapE_edge {E F : Type} {f : E → F} {e' : F} :
    ∀ {r : Ref E}, r.mapE f = .edge e' → ∃ e, r = .edge e ∧ f e = e'
  | .edge e, h => ⟨e, rfl, Ref.edge.inj h⟩
  | .free _, h => by cases h
  | .dang _, h => by cases h

omit [NoAtomic S] in
theorem Shape.Bound.empty : (Shape.empty (S := S)).Bound :=
  ⟨fun e => (e : Empty).elim, fun v => (v : Empty).elim⟩

omit [NoAtomic S] in
theorem Shape.Bound.par {s t : Shape S} (hs : s.Bound) (ht : t.Bound) : (s.par t).Bound := by
  refine ⟨?_, ?_⟩
  · rintro (e | e)
    · obtain ⟨v, i, hb, hp⟩ := hs.1 e
      exact ⟨.inl v, i, hb, (congrArg (Ref.mapE Sum.inl) hp)⟩
    · obtain ⟨v, i, hb, hp⟩ := ht.1 e
      exact ⟨.inr v, i, hb, (congrArg (Ref.mapE Sum.inr) hp)⟩
  · rintro (v | v) i hb
    · obtain ⟨e, hp⟩ := hs.2 v i hb
      exact ⟨.inl e, congrArg (Ref.mapE Sum.inl) hp⟩
    · obtain ⟨e, hp⟩ := ht.2 v i hb
      exact ⟨.inr e, congrArg (Ref.mapE Sum.inr) hp⟩

omit [NoAtomic S] in
/-- A node of a label that binds nothing. -/
theorem Shape.Bound.node {s : Shape S} (l : Lab S) (hl : ∀ i, ob (S := S) l.ctl i = false) (hs : s.Bound) :
    (s.node l).Bound := by
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨v, i, hb, hp⟩ := hs.1 e
    exact ⟨some v, i, hb, hp⟩
  · rintro (_ | v) i hb
    · exact absurd ((hl i).symm.trans hb) Bool.false_ne_true
    · exact hs.2 v i hb

omit [NoAtomic S] in
/-- A restriction with its binder. -/
theorem Shape.Bound.nu {s : Shape S} (hs : s.Bound) : ((s.par nuS).res).Bound := by
  refine ⟨?_, ?_⟩
  · rintro (_ | (e | e))
    · exact ⟨.inr none, nuPort, ob_nuC _, rfl⟩
    · obtain ⟨v, i, hb, hp⟩ := hs.1 e
      refine ⟨.inl v, i, hb, ?_⟩
      show ((s.port v i).mapE Sum.inl).res = _
      rw [hp]; rfl
    · exact (e : Empty).elim
  · rintro (v | (_ | v)) i hb
    · obtain ⟨e, hp⟩ := hs.2 v i hb
      refine ⟨some (.inl e), ?_⟩
      show ((s.port v i).mapE Sum.inl).res = _
      rw [hp]; rfl
    · exact ⟨none, rfl⟩
    · exact (v : Empty).elim

omit [NoAtomic S] in
theorem Shape.Bound.cls {s : Shape S} (hs : s.Bound) (ρ : Nat → Nat) : (s.cls ρ).Bound := by
  refine ⟨fun e => ?_, fun v i hb => ?_⟩
  · obtain ⟨v, i, hb, hp⟩ := hs.1 e
    exact ⟨v, i, hb, show (s.port v i).cls ρ = _ by rw [hp]; rfl⟩
  · obtain ⟨e, hp⟩ := hs.2 v i hb
    exact ⟨e, show (s.port v i).cls ρ = _ by rw [hp]; rfl⟩

omit [NoAtomic S] in
/-- Whether a port binds depends on its control only. -/
theorem ob_congr {c c' : C} (h : c = c') (i : Fin (S.ar c)) (j : Fin (S.ar c'))
    (hij : i.val = j.val) : ob c i = ob c' j := by
  subst h
  cases Fin.ext hij
  rfl

omit [NoAtomic S] in
/-- An isomorphism keeps bound edges. -/
theorem Shape.Bound.iso {s t : Shape S} (e : Iso s t) (hs : s.Bound) : t.Bound := by
  refine ⟨fun x => ?_, fun w i hb => ?_⟩
  · obtain ⟨v, i, hb, hp⟩ := hs.1 (e.efro x)
    let j : Fin (S.ar (t.ctl (e.to v))) := Fin.cast (congrArg S.ar (e.ctl_eq v)).symm i
    refine ⟨e.to v, j, (ob_congr (e.ctl_eq v) j i rfl).trans hb, ?_⟩
    rw [e.port_eq v i j rfl, hp]
    exact congrArg Ref.edge (e.eright x)
  · obtain ⟨v, rfl⟩ : ∃ v, w = e.to v := ⟨e.fro w, (e.right w).symm⟩
    let i' : Fin (S.ar (s.ctl v)) := Fin.cast (congrArg S.ar (e.ctl_eq v)) i
    obtain ⟨x, hp⟩ := hs.2 v i' ((ob_congr (e.ctl_eq v) i i' rfl).symm.trans hb)
    exact ⟨e.eto x, by rw [e.port_eq v i' i rfl, hp]; rfl⟩

omit [NoAtomic S] in
theorem Shape.Bound.par_right {s t : Shape S} (h : (s.par t).Bound) : t.Bound := by
  refine ⟨fun e => ?_, fun v i hb => ?_⟩
  · obtain ⟨w, i, hb, hp⟩ := h.1 (.inr e)
    rcases w with v | v
    · obtain ⟨e', _, he⟩ := Ref.mapE_edge hp
      cases he
    · obtain ⟨e', h', he⟩ := Ref.mapE_edge hp
      cases he
      exact ⟨v, i, hb, h'⟩
  · obtain ⟨x, hp⟩ := h.2 (.inr v) i hb
    obtain ⟨e', h', _⟩ := Ref.mapE_edge hp
    exact ⟨e', h'⟩

namespace MShape
section
variable {m m' : Nat}

/-- **Every edge lies in one region**, the region of every port on it. -/
structure Loc (M : MShape S m) where
  ereg : M.s.E → Fin m
  eloc : ∀ v i e, M.s.port v i = .edge e → M.reg v = ereg e

def Loc.nil : (nil : MShape S 0).Loc where
  ereg := fun e => (e : Empty).elim
  eloc := fun v => (v : Empty).elim

def Loc.cons (s : Shape S) {M : MShape S m} (hM : M.Loc) : (cons s M).Loc where
  ereg := fun
    | .inl _ => 0
    | .inr e => (hM.ereg e).succ
  eloc := by
    rintro (v | v) i e hp
    · obtain ⟨e', _, he⟩ := Ref.mapE_edge hp
      subst he
      rfl
    · obtain ⟨e', h', he⟩ := Ref.mapE_edge hp
      subst he
      exact congrArg Fin.succ (hM.eloc v i e' h')

omit [NoAtomic S] in
theorem bound_cons {s : Shape S} {M : MShape S m} (hs : s.Bound) (hM : M.s.Bound) :
    (cons s M).s.Bound := hs.par hM

omit [NoAtomic S] in
theorem bound_nil : (nil : MShape S 0).s.Bound := Shape.Bound.empty

end
end MShape

section
variable {m m' : Nat}

/-- A reference whose edge, if any, is given a new name that may depend on
    the reference being that edge. -/
def Ref.bind {E F : Type} : (r : Ref E) → ((e : E) → r = .edge e → F) → Ref F
  | .edge e, f => .edge (f e rfl)
  | .free n, _ => .free n
  | .dang i, _ => .dang i

theorem Ref.mapE_bind {E F G : Type} (π : F → G) (g : E → G) :
    ∀ (r : Ref E) (f : (e : E) → r = .edge e → F), (∀ e h, π (f e h) = g e) →
      (r.bind f).mapE π = r.mapE g
  | .edge e, _, h => congrArg Ref.edge (h e rfl)
  | .free _, _, _ => rfl
  | .dang _, _, _ => rfl

theorem Ref.mapE_inj {E F : Type} {f : E → F}
    (hf : ∀ a b, f a = f b → a = b) : ∀ r r' : Ref E, r.mapE f = r'.mapE f → r = r'
  | .edge a, .edge b, h => congrArg Ref.edge (hf a b (Ref.edge.inj h))
  | .free _, .free _, h => congrArg Ref.free (Ref.free.inj h)
  | .dang _, .dang _, h => congrArg Ref.dang (Ref.dang.inj h)
  | .edge _, .free _, h => by cases h
  | .edge _, .dang _, h => by cases h
  | .free _, .edge _, h => by cases h
  | .free _, .dang _, h => by cases h
  | .dang _, .edge _, h => by cases h
  | .dang _, .free _, h => by cases h

end

namespace MShape
section
variable {m m' : Nat}

/-- **Copying a parameter, edges too**: region `j` holds a copy of region
    `ϱ j`, with its own copies of the edges in it. -/
def copyB (ϱ : Fin m' → Fin m) (M : MShape S m) (hL : M.Loc) : MShape S m' where
  s :=
    { (M.copy ϱ).s with
      E := (j : Fin m') × {e : M.s.E // hL.ereg e = ϱ j}
      finE := Bg.sigmaFin ϱ M.s.finE hL.ereg
      port := fun x i => (M.s.port x.2.val i).bind fun e h =>
        ⟨x.1, e, (hL.eloc _ _ _ h).symm.trans x.2.property⟩ }
  reg := (M.copy ϱ).reg
  reg_up := (M.copy ϱ).reg_up

/-- A copied edge: which copy, and of which edge. -/
def copyProj (ϱ : Fin m' → Fin m) (M : MShape S m) (hL : M.Loc) :
    (M.copyB ϱ hL).s.E → Fin m' × M.s.E := fun x => (x.1, x.2.val)

omit [NoAtomic S] [Binder S] in
theorem copyProj_inj (ϱ : Fin m' → Fin m) (M : MShape S m) (hL : M.Loc) :
    ∀ x y, copyProj ϱ M hL x = copyProj ϱ M hL y → x = y
  | ⟨j, e, _⟩, ⟨j', e', _⟩, h => by
      cases Prod.mk.inj h |>.1
      cases Prod.mk.inj h |>.2
      rfl

/-- The parameter bigraph of `M` is binding-discrete. -/
def bdiscrete (M : MShape S m) (hL : M.Loc) (hB : M.s.Bound) (X : NameSet Nat) (ρ : Nat → Nat)
    (h : M.s.Names X ρ) : BDiscrete ob (M.bg X ρ h) where
  reg := hL.ereg
  loc := fun v i e hl => by
    have hp : M.s.port v i = .edge e := by
      revert hl
      show (M.s.port v i).link _ ρ (h v i) = _ → _
      generalize h v i = hh
      revert hh
      cases M.s.port v i with
      | edge e' => intro _ hl; cases hl; rfl
      | free _ => intro _ hl; cases hl
      | dang _ => intro _ hl; cases hl
    exact (root_bg X ρ M h v).trans (hL.eloc v i e hp)
  bound := fun e _ => by
    obtain ⟨v, i, hb, hp⟩ := hB.1 e
    refine ⟨v, i, hb, ?_⟩
    show (M.s.port v i).link _ ρ (h v i) = _
    generalize h v i = hh
    revert hh
    rw [hp]
    intro _
    rfl
  binds := fun v i hb => by
    obtain ⟨e, hp⟩ := hB.2 v i hb
    refine ⟨e, ?_⟩
    show (M.s.port v i).link _ ρ (h v i) = _
    generalize h v i = hh
    revert hh
    rw [hp]
    intro _
    rfl

end
end MShape

theorem Ref.cls_ofChan_mapE2 {E F G H : Type} (ρ : Nat → Nat) (c : Chan) (f : E → F) (g : F → G)
    (h : G → H) : ((((Ref.ofChan c : Ref E).mapE f).mapE g).cls ρ).mapE h = .free (c.name ρ) := by
  cases c <;> rfl

section
variable (s₀ s₁ s₂ s₃ : Shape S)

/-- Its parameter: `p`, the rest of the first sum, `q`, the rest of the
    second, with their edges. -/
def ssParamB : MShape S 4 := .cons s₀ (.cons s₁ (.cons s₂ (.cons s₃ .nil)))

def ssLoc : (ssParamB s₀ s₁ s₂ s₃).Loc :=
  .cons s₀ (.cons s₁ (.cons s₂ (.cons s₃ .nil)))

end

section
variable (s₀ s₁ s₂ : Shape S)

def rsParamB : MShape S 3 := .cons s₀ (.cons s₁ (.cons s₂ .nil))

def rsLoc : (rsParamB s₀ s₁ s₂).Loc := .cons s₀ (.cons s₁ (.cons s₂ .nil))

end

omit [NoAtomic S] in
theorem nuS_names (X : NameSet Nat) (ρ : Nat → Nat) (y : Nat) :
    (nuS (S := S)).Names (NameSet.union X (NameSet.singleton y)) (consEnv y ρ) := by
  rintro (_ | v) i n hn
  · have h1 : n ∈ [y] := hn
    rw [List.mem_singleton.mp h1]
    exact NameSet.mem_union_right (List.mem_singleton_self y)
  · exact (v : Empty).elim

/-- Some binder sits directly in a region. -/
def TopNu {I J : Iface Nat} (G : Bg S I J) : Prop :=
  ∃ v, G.ctrl v = nuC (S := S) ∧ ∃ r, G.prnt (.inr v) = .inr r

omit [NoAtomic S] in
theorem TopNu.of_equiv {I J I' J' : Iface Nat} {ι : IfaceIso I I'} {κ : IfaceIso J J'}
    {G : Bg S I J} {H : Bg S I' J'} (e : SupportEquivI ι κ G H) (h : TopNu H) : TopNu G := by
  obtain ⟨w, hc, r, hr⟩ := h
  refine ⟨e.nodeFrom w, ?_, ?_⟩
  · rw [← e.ctrl_eq, e.node_right]; exact hc
  · have hp := e.prnt_eq (.inr (e.nodeFrom w))
    have hl : H.prnt (mapPlaceI ι e.nodeTo (.inr (e.nodeFrom w))) = H.prnt (.inr w) := by
      show H.prnt (.inr (e.nodeTo (e.nodeFrom w))) = _
      rw [e.node_right]
    rw [hl, hr] at hp
    cases hg : G.prnt (.inr (e.nodeFrom w)) with
    | inl u => rw [hg] at hp; cases hp
    | inr r' => exact ⟨r', rfl⟩

omit [NoAtomic S] in
/-- **Equal agents agree on `TopNu`.** -/
theorem TopNu.of_mk_eq {J J' : Iface Nat} {G : Bg S Iface.origin J}
    {H : Bg S Iface.origin J'} (h : Abstract.mk G = Abstract.mk H) (hH : TopNu H) : TopNu G := by
  have h' : LeanSetEquiv ⟨_, _, G⟩ ⟨_, _, H⟩ := Quotient.exact h
  cases h' with
  | mk hI hJ e =>
      obtain ⟨e⟩ := e
      exact TopNu.of_equiv (G := G.lean) (H := H.lean) e hH

/-! ## Further lemmas, used by the CCS encodings -/

theorem Ref.cls_mapE {E F : Type} (f : E → F) (ρ : Nat → Nat) :
    ∀ r : Ref E, (r.mapE f).cls ρ = (r.cls ρ).mapE f
  | .edge _ => rfl
  | .free _ => rfl
  | .dang _ => rfl

/-- Naming respects isomorphism. -/
def Iso.cls {s t : Shape S} (e : Iso s t) (ρ : Nat → Nat) : Iso (s.cls ρ) (t.cls ρ) where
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
    show (t.port (e.to v) j).cls ρ = ((s.port v i).cls ρ).mapE e.eto
    rw [e.port_eq v i j hij, Ref.cls_mapE]

section
variable {m m' : Nat}

theorem Ref.fv_bind {E F : Type} (ρ : Nat → Nat) (k : Nat) :
    ∀ (r : Ref E) (f : (e : E) → r = .edge e → F), (r.bind f).fv ρ k = r.fv ρ k
  | .edge _, _ => rfl
  | .free _, _ => rfl
  | .dang _, _ => rfl

theorem Ref.link_bind_edge {E F : Type} (X : NameSet Nat) (ρ : Nat → Nat)
    (r : Ref E) (f : (e : E) → r = .edge e → F) (e : E) (hr : r = .edge e) hh :
    (r.bind f).link X ρ hh = .inl (f e hr) := by
  subst hr; rfl

theorem Ref.link_bind_free {E F : Type} (X : NameSet Nat) (ρ : Nat → Nat)
    (r : Ref E) (f : (e : E) → r = .edge e → F) (n : Nat) (hr : r = .free n) hh :
    (r.bind f).link X ρ hh = .inr ⟨n, hh n (by subst hr; exact List.mem_singleton_self n)⟩ := by
  subst hr; rfl

theorem Ref.link_bind_dang {E F : Type} (X : NameSet Nat) (ρ : Nat → Nat)
    (r : Ref E) (f : (e : E) → r = .edge e → F) (k : Nat) (hr : r = .dang k) hh :
    (r.bind f).link X ρ hh = .inr ⟨ρ k, hh _ (by subst hr; exact Ref.mem_fv_dang ρ k)⟩ := by
  subst hr; rfl

end

namespace MShape
section
variable {m m' : Nat}

omit [NoAtomic S] [Binder S] in
theorem copyB_names (ϱ : Fin m' → Fin m) (M : MShape S m) (hL : M.Loc) {X : NameSet Nat}
    {ρ : Nat → Nat} (h : M.s.Names X ρ) : (M.copyB ϱ hL).s.Names X ρ := by
  rintro ⟨j, v, hv⟩ i n hn
  apply h v i n
  exact (Ref.fv_bind ρ 0 _ _) ▸ hn

/-- **Instantiation is copying, edges too.** -/
theorem instB_mk (ϱ : Fin m' → Fin m) (M : MShape S m) (hL : M.Loc) (hB : M.s.Bound)
    (X : NameSet Nat) (ρ : Nat → Nat) (h : M.s.Names X ρ) :
    Abstract.mk (instB ϱ (M.bg X ρ h) (M.bdiscrete hL hB X ρ h)) =
      Abstract.mk ((M.copyB ϱ hL).bg X ρ (copyB_names ϱ M hL h)) := by
  let to : InstV ϱ (M.bg X ρ h) → (M.copyB ϱ hL).s.V :=
    fun x => ⟨x.1, x.2.val, (root_bg X ρ M h x.2.val).symm.trans x.2.property⟩
  refine Abstract.sound (agentEquiv (G := instB ϱ (M.bg X ρ h) (M.bdiscrete hL hB X ρ h))
    (H := (M.copyB ϱ hL).bg X ρ (copyB_names ϱ M hL h)) to
    (fun x => ⟨x.1, x.2.val, (root_bg X ρ M h x.2.val).trans x.2.property⟩)
    (fun _ => rfl) (fun _ => rfl) id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ ?_)
  · rintro ⟨j, v, hv⟩
    have hv' : M.reg v = ϱ j := (root_bg X ρ M h v).symm.trans hv
    cases hu : M.s.up v with
    | none =>
        have h1 := instB_prnt_top ϱ (M.bg X ρ h) (M.bdiscrete hL hB X ρ h) hv (bg_prnt_top X ρ M h hu)
        have h2 := Shape.bgR_prnt_top ⟨m', X⟩ ρ (M.copyB ϱ hL).s (M.copyB ϱ hL).reg
          (copyB_names ϱ M hL h) (v := ⟨j, v, hv'⟩) (M.liftUp_none ϱ j hv' hu)
        exact h2.trans (congrArg (mapParentI (IfaceIso.ofMem (I := ⟨m', X⟩) (J := ⟨m', X⟩) rfl
          (fun _ => Iff.rfl)) to) h1).symm
    | some u =>
        have h1 := instB_prnt_node ϱ (M.bg X ρ h) (M.bdiscrete hL hB X ρ h) hv (bg_prnt_node X ρ M h hu)
        have h2 := Shape.bgR_prnt_node ⟨m', X⟩ ρ (M.copyB ϱ hL).s (M.copyB ϱ hL).reg
          (copyB_names ϱ M hL h) (v := ⟨j, v, hv'⟩) (M.liftUp_some ϱ j hv' hu)
        exact h2.trans (congrArg (mapParentI (IfaceIso.ofMem (I := ⟨m', X⟩) (J := ⟨m', X⟩) rfl
          (fun _ => Iff.rfl)) to) h1).symm
  · rintro ⟨j, v, hv⟩ i i' hii
    have : i = i' := Fin.ext hii
    subst this
    have hv' : M.reg v = ϱ j := (root_bg X ρ M h v).symm.trans hv
    have hlink : ∀ (r : Ref M.s.E) hh, (M.s.port v i = r) →
        (M.bg X ρ h).link (.inr ⟨v, i⟩) = r.link _ ρ hh := by
      intro r hh hr
      show (M.s.port v i).link _ ρ (h v i) = _
      subst hr
      rfl
    cases hp : M.s.port v i with
    | edge e =>
        rw [instB_link_edge ϱ (M.bg X ρ h) (M.bdiscrete hL hB X ρ h) hv i
          ((hlink _ (by rw [← hp]; exact h v i) hp).trans rfl)]
        exact Ref.link_bind_edge _ ρ _ _ e hp _
    | free n =>
        rw [instB_link_name ϱ (M.bg X ρ h) (M.bdiscrete hL hB X ρ h) hv i
          ((hlink _ (by rw [← hp]; exact h v i) hp).trans rfl)]
        exact Ref.link_bind_free _ ρ _ _ n hp _
    | dang k =>
        rw [instB_link_name ϱ (M.bg X ρ h) (M.bdiscrete hL hB X ρ h) hv i
          ((hlink _ (by rw [← hp]; exact h v i) hp).trans rfl)]
        exact Ref.link_bind_dang _ ρ _ _ k hp _

end
end MShape

end Bigraph.Shapes
