/-
  **Jensen's scope rule on shapes.**  `ScopeOK B s`: every binding port of
  the shape `s` (for the binding signature `B`, `Bigraph/Scope.lean`) is on
  an edge, and every other port on that edge lies strictly below the
  port's scope.  The bigraph of such a shape satisfies the scope rule
  (`ScopeOK.scopeRule`), and the shape formers an encoding uses keep it:
  side by side (`ScopeOK.par`), a restriction with its binder node
  (`ScopeOK.resNu`), a node none of whose ports binds (`ScopeOK.node`),
  and a node whose one binding port binds inward the restriction just
  made around it, as an input does (`ScopeOK.nodeRes`).
-/
import Bigraph.Shapes.Bind
import Bigraph.Scope

set_option autoImplicit false

namespace Bigraph.Shapes

open Bigraph Bg

variable {C : Type} {S : Sig C}

/-- `SBelow s w u`: in a shape of one region, `w` lies strictly above the
    node `u`; `w = none` is the region itself, above every node. -/
inductive SBelow (s : Shape S) : Option s.V → s.V → Prop
  | top {u : s.V} : SBelow s none u
  | parent {u w : s.V} : s.up u = some w → SBelow s (some w) u
  | up {u u' : s.V} {w : Option s.V} : s.up u = some u' → SBelow s w u' → SBelow s w u

/-- The scope of a binding port of a shape: its node if it binds inward,
    its node's parent if outward (`none`: the region). -/
def sscope (B : BindSig S) (s : Shape S) (v : s.V) (i : Fin (S.ar (s.ctl v))) : Option s.V :=
  if B.inward (s.ctl v) i = true then some v else s.up v

/-- **The scope rule on a shape**: a binding port is on an edge, and every
    other port on that edge lies strictly below its scope. -/
def ScopeOK (B : BindSig S) (s : Shape S) : Prop :=
  ∀ (v : s.V) (i : Fin (S.ar (s.ctl v))), B.binds (s.ctl v) i = true →
    ∃ e, s.port v i = .edge e ∧
      ∀ (u : s.V) (j : Fin (S.ar (s.ctl u))), s.port u j = .edge e →
        (⟨u, j⟩ : (w : s.V) × Fin (S.ar (s.ctl w))) ≠ ⟨v, i⟩ → SBelow s (sscope B s v i) u

/-! ## References -/

theorem Ref.res_edge {E : Type} {x : Option E} : ∀ {r : Ref E}, r.res = .edge x →
    (∃ e, r = .edge e ∧ x = some e) ∨ (r = .dang 0 ∧ x = none)
  | .edge e, h => .inl ⟨e, rfl, (Ref.edge.inj h).symm⟩
  | .free _, h => by cases h
  | .dang 0, h => .inr ⟨rfl, (Ref.edge.inj h).symm⟩
  | .dang (_ + 1), h => by cases h

theorem Ref.ofChan_ne_edge {E : Type} (c : Chan) (e : E) : (Ref.ofChan c : Ref E) ≠ .edge e := by
  cases c <;> intro h <;> cases h

theorem Ref.link_inl {E : Type} {X : NameSet Nat} {ρ : Nat → Nat} {e : E} :
    ∀ {r : Ref E} {h}, r.link X ρ h = .inl e → r = .edge e
  | .edge _, _, h => congrArg Ref.edge (Sum.inl.inj h)
  | .free _, _, h => by cases h
  | .dang _, _, h => by cases h

/-! ## Below, through the shape formers -/

theorem SBelow.par_left {s t : Shape S} {w : Option s.V} {u : s.V} (h : SBelow s w u) :
    SBelow (s.par t) (w.map .inl) (.inl u) := by
  induction h with
  | top => exact .top
  | parent hu => exact .parent (congrArg (Option.map Sum.inl) hu)
  | up hu _ ih => exact .up (congrArg (Option.map Sum.inl) hu) ih

theorem SBelow.par_right {s t : Shape S} {w : Option t.V} {u : t.V} (h : SBelow t w u) :
    SBelow (s.par t) (w.map .inr) (.inr u) := by
  induction h with
  | top => exact .top
  | parent hu => exact .parent (congrArg (Option.map Sum.inr) hu)
  | up hu _ ih => exact .up (congrArg (Option.map Sum.inr) hu) ih

theorem SBelow.res {s : Shape S} {w : Option s.V} {u : s.V} (h : SBelow s w u) :
    SBelow s.res w u :=
  SBelow.rec (s := s) (motive := fun w u _ => SBelow s.res w u)
    .top (fun hu => .parent hu) (fun hu _ ih => .up hu ih) h

/-- Every node of `s` lies below the new node of `s.node l`. -/
theorem SBelow.node_new (l : Lab S) (s : Shape S) : ∀ u : s.V, SBelow (s.node l) (some none) (some u) := by
  have key : ∀ n (u : s.V), s.depth u < n → SBelow (s.node l) (some none) (some u) := by
    intro n
    induction n with
    | zero => intro u h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
        intro u hu
        cases hup : s.up u with
        | none => exact .parent (congrArg some hup)
        | some u' =>
            exact .up (congrArg some hup)
              (ih u' (Nat.lt_of_lt_of_le (s.up_depth hup) (Nat.le_of_lt_succ hu)))
  exact fun u => key _ u (Nat.lt_succ_self _)

theorem SBelow.node {l : Lab S} {s : Shape S} {w : Option s.V} {u : s.V} (h : SBelow s w u) :
    SBelow (s.node l) (some w) (some u) := by
  induction h with
  | top => exact SBelow.node_new l s _
  | parent hu => exact .parent (congrArg some hu)
  | up hu _ ih => exact .up (congrArg some hu) ih

/-! ## Scopes, through the shape formers -/

theorem sscope_par_left (B : BindSig S) (s t : Shape S) (v : s.V) (i : Fin (S.ar (s.ctl v))) :
    sscope B (s.par t) (.inl v) i = (sscope B s v i).map Sum.inl := by
  show (if B.inward (s.ctl v) i = true then some (Sum.inl v) else (s.up v).map Sum.inl) =
    (if B.inward (s.ctl v) i = true then some v else s.up v).map Sum.inl
  split <;> rfl

theorem sscope_par_right (B : BindSig S) (s t : Shape S) (v : t.V) (i : Fin (S.ar (t.ctl v))) :
    sscope B (s.par t) (.inr v) i = (sscope B t v i).map Sum.inr := by
  show (if B.inward (t.ctl v) i = true then some (Sum.inr v) else (t.up v).map Sum.inr) =
    (if B.inward (t.ctl v) i = true then some v else t.up v).map Sum.inr
  split <;> rfl

theorem sscope_node (B : BindSig S) (l : Lab S) (s : Shape S) (v : s.V) (i : Fin (S.ar (s.ctl v))) :
    sscope B (s.node l) (some v) i = some (sscope B s v i) := by
  show (if B.inward (s.ctl v) i = true then some (some v) else some (s.up v)) =
    some (if B.inward (s.ctl v) i = true then some v else s.up v)
  split <;> rfl

/-! ## The shape formers keep the rule -/

theorem ScopeOK.empty (B : BindSig S) : ScopeOK B (Shape.empty (S := S)) :=
  fun v => v.elim

theorem ScopeOK.par {B : BindSig S} {s t : Shape S} (hs : ScopeOK B s) (ht : ScopeOK B t) :
    ScopeOK B (s.par t) := by
  rintro (v | v) i hb
  · obtain ⟨e, he, hp⟩ := hs v i hb
    refine ⟨.inl e, show (s.port v i).mapE Sum.inl = _ by rw [he]; rfl, ?_⟩
    rintro (u | u) j hu hne
    · obtain ⟨e', h1, h2⟩ := Ref.mapE_edge hu
      cases h2
      have := hp u j h1 (fun h => hne (by cases h; rfl))
      exact (congrArg (fun w => SBelow (s.par t) w (Sum.inl u)) (sscope_par_left B s t v i)).mpr
        this.par_left
    · obtain ⟨e', _, h2⟩ := Ref.mapE_edge hu
      cases h2
  · obtain ⟨e, he, hp⟩ := ht v i hb
    refine ⟨.inr e, show (t.port v i).mapE Sum.inr = _ by rw [he]; rfl, ?_⟩
    rintro (u | u) j hu hne
    · obtain ⟨e', _, h2⟩ := Ref.mapE_edge hu
      cases h2
    · obtain ⟨e', h1, h2⟩ := Ref.mapE_edge hu
      cases h2
      have := hp u j h1 (fun h => hne (by cases h; rfl))
      exact (congrArg (fun w => SBelow (s.par t) w (Sum.inr u)) (sscope_par_right B s t v i)).mpr
        this.par_right

/-- **A node none of whose ports binds** keeps the rule. -/
theorem ScopeOK.node {B : BindSig S} {s : Shape S} (hs : ScopeOK B s) (l : Lab S)
    (hl : ∀ i, B.binds l.ctl i = false) : ScopeOK B (s.node l) := by
  rintro (_ | v) i hb
  · exact absurd ((hl i).symm.trans hb) Bool.false_ne_true
  · obtain ⟨e, he, hp⟩ := hs v i hb
    refine ⟨e, he, ?_⟩
    rintro (_ | u) j hu hne
    · exact absurd hu (Ref.ofChan_ne_edge _ _)
    · have := (hp u j hu (fun h => hne (by cases h; rfl))).node (l := l)
      exact (congrArg (fun w => SBelow (s.node l) w (some u)) (sscope_node B l s v i)).mpr this

theorem Ref.ofChan_res_edge_none {E : Type} {c : Chan} (h : (Ref.ofChan c : Ref E).res = .edge none) :
    c = .bound 0 := by
  rcases Ref.res_edge h with ⟨e, h1, _⟩ | ⟨h1, _⟩
  · exact absurd h1 (Ref.ofChan_ne_edge _ _)
  · cases c with
    | free _ => cases h1
    | bound i => cases h1; rfl

/-- **An input node**: its one binding port binds inward the restriction
    made around it, every other port is on another channel, and the rule
    is kept. -/
theorem ScopeOK.nodeRes {B : BindSig S} {s : Shape S} (hs : ScopeOK B s) (l : Lab S)
    (hl1 : ∀ i, B.outward l.ctl i = false)
    (hl2 : ∀ i, B.inward l.ctl i = true → l.chan i = .bound 0)
    (hl3 : ∀ i, B.inward l.ctl i = false → l.chan i ≠ .bound 0)
    (hl4 : ∀ i j, B.inward l.ctl i = true → B.inward l.ctl j = true → i = j) :
    ScopeOK B ((s.node l).res) := by
  rintro (_ | v) i hb
  · have hin : B.inward l.ctl i = true := by
      have hb' : (B.inward l.ctl i || B.outward l.ctl i) = true := hb
      rw [hl1 i, Bool.or_false] at hb'
      exact hb'
    refine ⟨none, show (Ref.ofChan (l.chan i) : Ref s.E).res = _ by rw [hl2 i hin]; rfl, ?_⟩
    rintro (_ | u) j hu hne
    · have hc : l.chan j = .bound 0 := Ref.ofChan_res_edge_none hu
      cases hj : B.inward l.ctl j with
      | true => exact absurd (by rw [hl4 i j hin hj]) hne
      | false => exact absurd hc (hl3 j hj)
    · have hsc : sscope B ((s.node l).res) none i = some none := by
        show (if B.inward l.ctl i = true then some none else none) = some none
        rw [if_pos hin]
      rw [hsc]
      exact (SBelow.node_new l s u).res
  · obtain ⟨e, he, hp⟩ := hs v i hb
    refine ⟨some e, show (s.port v i).res = _ by rw [he]; rfl, ?_⟩
    rintro (_ | u) j hu hne
    · rcases Ref.res_edge hu with ⟨e', h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 (Ref.ofChan_ne_edge _ _)
      · cases h2
    · rcases Ref.res_edge hu with ⟨e', h1, h2⟩ | ⟨_, h2⟩
      · cases h2
        have := ((hp u j h1 (fun h => hne (by cases h; rfl))).node (l := l)).res
        exact (congrArg (fun w => SBelow ((s.node l).res) w (some u)) (sscope_node B l s v i)).mpr this
      · cases h2

variable [NoAtomic S] [Binder S]

omit [NoAtomic S] in
/-- **A restriction with its binder node** keeps the rule, provided the
    binder binds outward, its scope being its parent. -/
theorem ScopeOK.resNu {B : BindSig S} {s : Shape S} (hs : ScopeOK B s)
    (hnu : ∀ i, B.inward (nuC (S := S)) i = false) : ScopeOK B ((s.par nuS).res) := by
  rintro (v | (_ | v)) i hb
  · obtain ⟨e, he, hp⟩ := hs v i hb
    refine ⟨some (.inl e), show ((s.port v i).mapE Sum.inl).res = _ by rw [he]; rfl, ?_⟩
    rintro (u | (_ | u)) j hu hne
    · rcases Ref.res_edge hu with ⟨e', h1, h2⟩ | ⟨_, h2⟩
      · cases h2
        obtain ⟨e'', h3, h4⟩ := Ref.mapE_edge h1
        cases h4
        have := (hp u j h3 (fun h => hne (by cases h; rfl))).par_left (t := nuS)
        exact (congrArg (fun w => SBelow ((s.par nuS).res) w (Sum.inl u))
          (sscope_par_left B s nuS v i)).mpr this.res
      · cases h2
    · change ((Ref.dang 0 : Ref (s.E ⊕ (nuS (S := S)).E))).res = _ at hu
      cases hu
    · exact (u : Empty).elim
  · refine ⟨none, rfl, fun u j _ _ => ?_⟩
    have hsc : sscope B ((s.par nuS).res) (.inr none) i = none := by
      show (if B.inward (nuC (S := S)) i = true then some (Sum.inr none) else none) = none
      rw [hnu i]
      rfl
    rw [hsc]
    exact .top
  · exact (v : Empty).elim

theorem Ref.link_of_edge {E : Type} {X : NameSet Nat} {ρ : Nat → Nat} {e : E} :
    ∀ {r : Ref E} (h : ∀ n ∈ r.fv ρ 0, n ∈ X.names), r = .edge e → r.link X ρ h = .inl e
  | .edge _, _, he => by cases he; rfl
  | .free _, _, he => by cases he
  | .dang _, _, he => by cases he

omit [Binder S] in
/-- Every node of the bigraph of a shape lies below its one root. -/
theorem below_root (X : NameSet Nat) (ρ : Nat → Nat) (s : Shape S) (h : s.Names X ρ) :
    ∀ u, Below (s.bg X ρ h) (.inr 0) u := by
  have key : ∀ n (u : s.V), s.depth u < n → Below (s.bg X ρ h) (.inr 0) u := by
    intro n
    induction n with
    | zero => intro u hu; exact absurd hu (Nat.not_lt_zero _)
    | succ n ih =>
        intro u hu
        cases hup : s.up u with
        | none => exact .parent (Shape.bgR_prnt_top ⟨1, X⟩ ρ s (fun _ => 0) h hup)
        | some u' =>
            exact .up (Shape.bgR_prnt_node ⟨1, X⟩ ρ s (fun _ => 0) h hup)
              (ih u' (Nat.lt_of_lt_of_le (s.up_depth hup) (Nat.le_of_lt_succ hu)))
  exact fun u => key _ u (Nat.lt_succ_self _)

/-- The region or node a shape scope names, as a parent of the bigraph. -/
def toParent (s : Shape S) : Option s.V → Parent s.V 1
  | none => .inr 0
  | some w => .inl w

omit [Binder S] in
theorem SBelow.bg {X : NameSet Nat} {ρ : Nat → Nat} {s : Shape S} {h : s.Names X ρ}
    {w : Option s.V} {u : s.V} (hb : SBelow s w u) : Below (s.bg X ρ h) (toParent s w) u := by
  induction hb with
  | top => exact below_root X ρ s h _
  | @parent u w hu => exact .parent (Shape.bgR_prnt_node ⟨1, X⟩ ρ s (fun _ => 0) h hu)
  | @up u u' w hu _ ih => exact .up (Shape.bgR_prnt_node ⟨1, X⟩ ρ s (fun _ => 0) h hu) ih

omit [Binder S] in
theorem scope_bg (B : BindSig S) (X : NameSet Nat) (ρ : Nat → Nat) (s : Shape S) (h : s.Names X ρ)
    (v : s.V) (i : Fin (S.ar (s.ctl v))) :
    scope B (s.bg X ρ h) v i = toParent s (sscope B s v i) := by
  by_cases hi : B.inward (s.ctl v) i = true
  · have h1 : scope B (s.bg X ρ h) v i = .inl v := if_pos hi
    have h2 : sscope B s v i = some v := if_pos hi
    rw [h1, h2]; rfl
  · have h1 : scope B (s.bg X ρ h) v i = (s.bg X ρ h).prnt (.inr v) := if_neg hi
    have h2 : sscope B s v i = s.up v := if_neg hi
    rw [h1, h2]
    cases hu : s.up v with
    | none => exact Shape.bgR_prnt_top ⟨1, X⟩ ρ s (fun _ => 0) h hu
    | some u => exact Shape.bgR_prnt_node ⟨1, X⟩ ρ s (fun _ => 0) h hu

omit [Binder S] in
/-- **The bigraph of a shape that keeps the rule satisfies Jensen's scope
    rule.** -/
theorem ScopeOK.scopeRule {B : BindSig S} {s : Shape S} (hs : ScopeOK B s) (X : NameSet Nat)
    (ρ : Nat → Nat) (h : s.Names X ρ) : ScopeRule B (s.bg X ρ h) := by
  intro v i hb
  obtain ⟨e, he, hp⟩ := hs v i hb
  refine ⟨fun x => absurd x.property List.not_mem_nil, fun u j hu hne => ?_⟩
  have hv : (s.bg X ρ h).link (.inr ⟨v, i⟩) = .inl e := Ref.link_of_edge (h v i) he
  have hu' : s.port u j = .edge e := Ref.link_inl (hu.trans hv)
  exact (congrArg (fun w => Below (s.bg X ρ h) w u) (scope_bg B X ρ s h v i)).mpr (hp u j hu' hne).bg

omit [Binder S] in
/-- …and its abstract class does. -/
theorem ScopeOK.abstract {B : BindSig S} {s : Shape S} (hs : ScopeOK B s) (X : NameSet Nat)
    (ρ : Nat → Nat) (h : s.Names X ρ) : Abstract.ScopeRule B (Abstract.mk (s.bg X ρ h)) :=
  (Abstract.scopeRule_mk B _).mpr (hs.scopeRule X ρ h)

omit [Binder S] in
/-- In such a bigraph every binder is on an edge: a bound link is closed. -/
theorem ScopeOK.binder_edge {B : BindSig S} {s : Shape S} (hs : ScopeOK B s) (X : NameSet Nat)
    (ρ : Nat → Nat) (h : s.Names X ρ) (v : s.V) (i : Fin (S.ar (s.ctl v)))
    (hb : B.binds (s.ctl v) i = true) : ∃ e, (s.bg X ρ h).link (.inr ⟨v, i⟩) = .inl e := by
  obtain ⟨e, he, _⟩ := hs v i hb
  exact ⟨e, Ref.link_of_edge (h v i) he⟩

end Bigraph.Shapes
