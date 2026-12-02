/-
  **Case 2 of TR-580 Theorem 13.7**: a transition whose redex misses the
  agent is replayed by any agent with the same label (TR-580 pp. 85–86, with
  Prop 13.3).

  The argument, here in ´BIG_h, for a ground agent `a : ε → I` and a ground
  redex `r : ε → K` with `|a| ∩ |r| = ∅`:

  * **the juxtaposition** `Q = face I K` (the places of `I`, then those of
    `K`; the names of `I`, and those of `K` shifted past them) carries two
    legs, `inL r : I → Q` (`r` beside the identity on `I`) and
    `inR a : K → Q` (`a` beside the identity on `K`), and
    `inL r ∘ a = inR a ∘ r` (`jux_comm`);
  * **it is a pushout** for `(a, r)` when `r` is open and has no idle names
    (`isPushout`, the hypotheses of Prop 13.3): the mediator to a bound
    `(B₀, B₁)` places a root of `I` as `B₀` places that site, a root of `K`
    as `B₁` does, and is `B₀` off the nodes of `r`; no idle names is what
    stops `B₁` from linking a name of `K` to an edge of `a`
    (`Bnd.name_edge`), and openness what stops `r` from owning an edge;
  * **Case 2** (`disjoint_match`): an IPO `(L, D₀)` for `(a₀, r₀)` is the
    pushout followed by an iso `ι` (`iso_of_pushout_ipo`); since `L ∘ a₁`
    is defined, `a₁` misses `ι` and `r₀`, so `(L, ι ∘ inR a₁)` is an IPO
    for `(a₁, r₀)` with the same roots and activity, and the residuals are
    `G ∘ a₀ ≏ a₀'` and `G ∘ a₁`, for `G = ι ∘ inL r'` and `r'` a fresh
    copy of the reactum.

  Without the hypotheses on `r` the statement is REFUTED
  (`DisjointIPOCounter.disjoint_match_refuted`).
-/
import Bigraph.Concrete.Hard
import Bigraph.Concrete.Example6Unloc
import Bigraph.Concrete.Parametric

set_option autoImplicit false

namespace Bigraph.Concrete

namespace Jux

variable {Ctrl : Type} {S : Sig Ctrl}

/-! ## Names shifted past a bound -/

/-- **`Y` shifted by `N`**: the names `y + N`. -/
def shiftSet (N : Nat) (Y : NSet) : NSet :=
  NSet.ofTest (fun z => decide (N ≤ z) && Y.mem (z - N)) (N + Y.bound) (fun z hz => by
    have h : Y.bound ≤ z - N := by omega
    show (decide (N ≤ z) && Y.mem (z - N)) = false
    rw [Y.bound_spec _ h, Bool.and_false])

theorem mem_shiftSet (N : Nat) (Y : NSet) (z : Nat) :
    (shiftSet N Y).mem z = (decide (N ≤ z) && Y.mem (z - N)) := rfl

theorem mem_shiftSet_add (N : Nat) (Y : NSet) (y : Nat) : (shiftSet N Y).mem (y + N) = Y.mem y := by
  rw [mem_shiftSet, Nat.add_sub_cancel, decide_eq_true (Nat.le_add_left N y), Bool.true_and]

/-- A shifted name is at least `N`. -/
theorem le_of_mem_shiftSet {N : Nat} {Y : NSet} {z : Nat} (h : (shiftSet N Y).mem z = true) :
    N ≤ z := by
  rw [mem_shiftSet] at h
  cases hz : decide (N ≤ z) with
  | true => exact of_decide_eq_true hz
  | false => rw [hz, Bool.false_and] at h; exact nomatch h

/-- A name of `X` is below `X.bound`. -/
theorem lt_bound_of_mem {X : NSet} {x : Nat} (h : X.mem x = true) : x < X.bound := by
  cases Nat.lt_or_ge x X.bound with
  | inl hl => exact hl
  | inr hge => rw [X.bound_spec x hge] at h; exact nomatch h

/-- **The juxtaposed face** `Q`: the places of `I`, then those of `K`; the
    names of `I`, and those of `K` shifted past them. -/
def face (I K : Face) : Face :=
  ⟨I.width + K.width, I.names.union (shiftSet I.names.bound K.names)⟩

/-- The name `y` of `K`, in `Q`. -/
def sh (I : Face) (y : Nat) : Nat := y + I.names.bound

/-- A link of `K`'s side, read in `Q`: names shifted, edges kept. -/
def shL (I : Face) : Lk → Lk
  | .edge e => .edge e
  | .name y => .name (sh I y)


theorem isSome_map' {α β : Type} (f : α → β) (o : Option α) : (o.map f).isSome = o.isSome := by
  cases o <;> rfl

/-- A name of the left face is a name of `Q`. -/
theorem mem_face_left {I K : Face} {x : Nat} (h : I.names.mem x = true) :
    (face I K).names.mem x = true := by
  show (I.names.mem x || _) = true
  rw [h]; rfl

/-- A shifted name of the right face is a name of `Q`. -/
theorem mem_face_right {I K : Face} {y : Nat} (h : K.names.mem y = true) :
    (face I K).names.mem (sh I y) = true := by
  show (_ || (shiftSet I.names.bound K.names).mem (y + I.names.bound)) = true
  rw [mem_shiftSet_add, h, Bool.or_true]

/-! ## The left leg `inL r : I → Q`: `r` beside a hole for the agent -/

/-- The parents of `inL r`: a site of `I` in its own root; a node of `r` as
    in `r`, its roots moved past those of `I`. -/
def inLPrnt (m : Nat) {n : Nat} (P : PlG S 0 n) : Fin m ⊕ Nat → Nat ⊕ Fin (m + n)
  | .inl s => .inr (Fin.castAdd n s)
  | .inr v => match P.ctrl v with
    | some _ => PlG.embR m (P.prnt (.inr v))
    | none => .inl v

theorem inLPrnt_node (m : Nat) {n : Nat} {P : PlG S 0 n} {v : Nat} {c : Ctrl}
    (h : P.ctrl v = some c) : inLPrnt m P (.inr v) = PlG.embR m (P.prnt (.inr v)) := by
  show (match P.ctrl v with | some _ => _ | none => _) = _
  rw [h]

theorem inLPrnt_none (m : Nat) {n : Nat} {P : PlG S 0 n} {v : Nat} (h : P.ctrl v = none) :
    inLPrnt m P (.inr v) = .inl v := by
  show (match P.ctrl v with | some _ => _ | none => _) = _
  rw [h]

/-- A node parent of `inL` is a node parent of `r`. -/
theorem inLPrnt_inl (m : Nat) {n : Nat} {P : PlG S 0 n} {w : Fin m ⊕ Nat} {u : Nat}
    (hw : ∀ v, w = .inr v → P.ctrl v ≠ none) (h : inLPrnt m P w = .inl u) :
    ∃ v, w = .inr v ∧ P.prnt (.inr v) = .inl u := by
  cases w with
  | inl s => exact nomatch h
  | inr v =>
      obtain ⟨c, hc⟩ : ∃ c, P.ctrl v = some c := by
        cases h' : P.ctrl v with
        | none => exact absurd h' (hw v rfl)
        | some c => exact ⟨c, rfl⟩
      rw [inLPrnt_node m hc] at h
      exact ⟨v, rfl, PlG.embR_eq_inl h⟩

/-- **The place graph of `inL r`.** -/
def inLP (m : Nat) {n : Nat} (P : PlG S 0 n) : PlG S m (m + n) where
  ctrl := P.ctrl
  prnt := inLPrnt m P
  bound := P.bound
  bound_spec := P.bound_spec
  bound_tight := P.bound_tight
  junk := fun _ hv => inLPrnt_none m hv
  closed := fun w u hw h => by
    obtain ⟨v, rfl, hp⟩ := inLPrnt_inl m hw h
    exact P.closed (.inr v) u (fun x e => by cases e; exact hw v rfl) hp
  acyclic := by
    obtain ⟨d, hd⟩ := P.acyclic
    exact ⟨d, fun v u hv h => by
      obtain ⟨v', e, hp⟩ := inLPrnt_inl m (fun x e => by cases e; exact hv) h
      cases e
      exact hd v u hv hp⟩
  atomic := fun w u c hw h hc => by
    obtain ⟨v, rfl, hp⟩ := inLPrnt_inl m hw h
    exact P.atomic (.inr v) u c (fun x e => by cases e; exact hw v rfl) hp hc

/-- **The link graph of `inL r`**: the inner names of `I` kept, the ports of
    `r` linked as in `r` with its names shifted. -/
def inLL (I : Face) {K : Face} (L : LiG S NSet.empty K.names) : LiG S I.names (face I K).names where
  ctrl := L.ctrl
  edge := L.edge
  link := fun
    | .name x => if I.names.mem x = true then some (.name x) else none
    | .port v i => (L.link (.port v i)).map (shL I)
  bound := L.bound
  bound_spec := L.bound_spec
  bound_tight := L.bound_tight
  node_edge := L.node_edge
  dom_name := fun x => by
    show (if I.names.mem x = true then some (Lk.name x) else none).isSome = I.names.mem x
    cases I.names.mem x <;> rfl
  dom_port := fun v i => (isSome_map' _ _).trans (L.dom_port v i)
  cod_edge := fun p e h => by
    cases p with
    | name x => exact nomatch (LiG.ite_some h).2
    | port v i =>
        have h' : (L.link (.port v i)).map (shL I) = some (.edge e) := h
        cases hl : L.link (.port v i) with
        | none => rw [hl] at h'; exact nomatch h'
        | some l =>
            rw [hl] at h'
            cases l with
            | edge e' => cases h'; exact L.cod_edge _ _ hl
            | name y => exact nomatch h'
  cod_name := fun p y h => by
    cases p with
    | name x =>
        have h' := LiG.ite_some h
        cases h'.2
        exact mem_face_left h'.1
    | port v i =>
        have h' : (L.link (.port v i)).map (shL I) = some (.name y) := h
        cases hl : L.link (.port v i) with
        | none => rw [hl] at h'; exact nomatch h'
        | some l =>
            rw [hl] at h'
            cases l with
            | edge e' => exact nomatch h'
            | name y' =>
                cases h'
                exact mem_face_right (L.cod_name _ _ hl)

/-- **`inL r : I → Q`**, for a ground `r : ε → K`. -/
def inL (I : Face) {K : Face} (r : Big S Face.origin K) : Big S I (face I K) :=
  ⟨inLP I.width r.P, inLL I r.L, r.ctrl_eq⟩

/-! ## The right leg `inR a : K → Q`: the agent beside a hole for `r` -/

/-- The parents of `inR a`: a site of `K` in its own root, past those of
    `I`; a node of `a` as in `a`. -/
def inRPrnt {m : Nat} (n : Nat) (P : PlG S 0 m) : Fin n ⊕ Nat → Nat ⊕ Fin (m + n)
  | .inl s => .inr (Fin.natAdd m s)
  | .inr v => match P.ctrl v with
    | some _ => PlG.embL n (P.prnt (.inr v))
    | none => .inl v

theorem inRPrnt_node {m : Nat} (n : Nat) {P : PlG S 0 m} {v : Nat} {c : Ctrl}
    (h : P.ctrl v = some c) : inRPrnt n P (.inr v) = PlG.embL n (P.prnt (.inr v)) := by
  show (match P.ctrl v with | some _ => _ | none => _) = _
  rw [h]

theorem inRPrnt_none {m : Nat} (n : Nat) {P : PlG S 0 m} {v : Nat} (h : P.ctrl v = none) :
    inRPrnt n P (.inr v) = .inl v := by
  show (match P.ctrl v with | some _ => _ | none => _) = _
  rw [h]

theorem inRPrnt_inl {m : Nat} (n : Nat) {P : PlG S 0 m} {w : Fin n ⊕ Nat} {u : Nat}
    (hw : ∀ v, w = .inr v → P.ctrl v ≠ none) (h : inRPrnt n P w = .inl u) :
    ∃ v, w = .inr v ∧ P.prnt (.inr v) = .inl u := by
  cases w with
  | inl s => exact nomatch h
  | inr v =>
      obtain ⟨c, hc⟩ : ∃ c, P.ctrl v = some c := by
        cases h' : P.ctrl v with
        | none => exact absurd h' (hw v rfl)
        | some c => exact ⟨c, rfl⟩
      rw [inRPrnt_node n hc] at h
      exact ⟨v, rfl, PlG.embL_eq_inl h⟩

/-- **The place graph of `inR a`.** -/
def inRP {m : Nat} (n : Nat) (P : PlG S 0 m) : PlG S n (m + n) where
  ctrl := P.ctrl
  prnt := inRPrnt n P
  bound := P.bound
  bound_spec := P.bound_spec
  bound_tight := P.bound_tight
  junk := fun _ hv => inRPrnt_none n hv
  closed := fun w u hw h => by
    obtain ⟨v, rfl, hp⟩ := inRPrnt_inl n hw h
    exact P.closed (.inr v) u (fun x e => by cases e; exact hw v rfl) hp
  acyclic := by
    obtain ⟨d, hd⟩ := P.acyclic
    exact ⟨d, fun v u hv h => by
      obtain ⟨v', e, hp⟩ := inRPrnt_inl n (fun x e => by cases e; exact hv) h
      cases e
      exact hd v u hv hp⟩
  atomic := fun w u c hw h hc => by
    obtain ⟨v, rfl, hp⟩ := inRPrnt_inl n hw h
    exact P.atomic (.inr v) u c (fun x e => by cases e; exact hw v rfl) hp hc

/-- **The link graph of `inR a`**: the inner names of `K` shifted, the ports
    of `a` linked as in `a`. -/
def inRL (I : Face) {K : Face} (L : LiG S NSet.empty I.names) : LiG S K.names (face I K).names where
  ctrl := L.ctrl
  edge := L.edge
  link := fun
    | .name y => if K.names.mem y = true then some (.name (sh I y)) else none
    | .port v i => L.link (.port v i)
  bound := L.bound
  bound_spec := L.bound_spec
  bound_tight := L.bound_tight
  node_edge := L.node_edge
  dom_name := fun y => by
    show (if K.names.mem y = true then some (Lk.name (sh I y)) else none).isSome = K.names.mem y
    cases K.names.mem y <;> rfl
  dom_port := fun v i => L.dom_port v i
  cod_edge := fun p e h => by
    cases p with
    | name y => exact nomatch (LiG.ite_some h).2
    | port v i => exact L.cod_edge _ _ h
  cod_name := fun p y h => by
    cases p with
    | name y' =>
        have h' := LiG.ite_some h
        cases h'.2
        exact mem_face_right h'.1
    | port v i => exact mem_face_left (L.cod_name _ _ h)

/-- **`inR a : K → Q`**, for a ground `a : ε → I`. -/
def inR {I : Face} (K : Face) (a : Big S Face.origin I) : Big S K (face I K) :=
  ⟨inRP K.width a.P, inRL I a.L, a.ctrl_eq⟩


/-! ## Hardness of the legs -/

/-- `inL r` is hard when `r` is: a root of `I` holds its site, a root of `K`
    the nodes `r` puts in it. -/
theorem inLP_hard {m n : Nat} {P : PlG S 0 n} (h : P.Hard) : (inLP m P).Hard := by
  refine ⟨fun q hb => ?_, fun v c hc ha hb => ?_⟩
  · rcases fin_add_split q with ⟨s, rfl⟩ | ⟨k, rfl⟩
    · exact hb (.inl s) (fun _ e => nomatch e) rfl
    · refine h.1 k (fun w hw hp => ?_)
      cases w with
      | inl s => exact s.elim0
      | inr v =>
          obtain ⟨c, hc⟩ : ∃ c, P.ctrl v = some c := by
            cases h' : P.ctrl v with
            | none => exact absurd h' (hw v rfl)
            | some c => exact ⟨c, rfl⟩
          refine hb (.inr v) (fun x e => by cases e; exact hw v rfl) ?_
          show inLPrnt m P (.inr v) = _
          rw [inLPrnt_node m hc, hp]; rfl
  · refine h.2 v c hc ha (fun w hw hp => ?_)
    cases w with
    | inl s => exact s.elim0
    | inr u =>
        obtain ⟨c', hc'⟩ : ∃ c, P.ctrl u = some c := by
          cases h' : P.ctrl u with
          | none => exact absurd h' (hw u rfl)
          | some c => exact ⟨c, rfl⟩
        refine hb (.inr u) (fun x e => by cases e; exact hw u rfl) ?_
        show inLPrnt m P (.inr u) = _
        rw [inLPrnt_node m hc', hp]; rfl

/-- `inR a` is hard when `a` is. -/
theorem inRP_hard {m n : Nat} {P : PlG S 0 m} (h : P.Hard) : (inRP n P).Hard := by
  refine ⟨fun q hb => ?_, fun v c hc ha hb => ?_⟩
  · rcases fin_add_split q with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · refine h.1 j (fun w hw hp => ?_)
      cases w with
      | inl s => exact s.elim0
      | inr v =>
          obtain ⟨c, hc⟩ : ∃ c, P.ctrl v = some c := by
            cases h' : P.ctrl v with
            | none => exact absurd h' (hw v rfl)
            | some c => exact ⟨c, rfl⟩
          refine hb (.inr v) (fun x e => by cases e; exact hw v rfl) ?_
          show inRPrnt n P (.inr v) = _
          rw [inRPrnt_node n hc, hp]; rfl
    · exact hb (.inl k) (fun _ e => nomatch e) rfl
  · refine h.2 v c hc ha (fun w hw hp => ?_)
    cases w with
    | inl s => exact s.elim0
    | inr u =>
        obtain ⟨c', hc'⟩ : ∃ c, P.ctrl u = some c := by
          cases h' : P.ctrl u with
          | none => exact absurd h' (hw u rfl)
          | some c => exact ⟨c, rfl⟩
        refine hb (.inr u) (fun x e => by cases e; exact hw u rfl) ?_
        show inRPrnt n P (.inr u) = _
        rw [inRPrnt_node n hc', hp]; rfl

/-- **`inL r`, hard.** -/
def inLH (I : Face) {K : Face} (r : BigH S Face.origin K) : BigH S I (face I K) :=
  ⟨inL I r.big, inLP_hard r.hard⟩

/-- **`inR a`, hard.** -/
def inRH {I : Face} (K : Face) (a : BigH S Face.origin I) : BigH S K (face I K) :=
  ⟨inR K a.big, inRP_hard a.hard⟩

/-! ## The square commutes -/

section Square

variable {I K : Face} (a : Big S Face.origin I) (r : Big S Face.origin K)

/-- `a` and `inL r` share nothing. -/
theorem disj_a_inL (hdisj : ∀ v, a.L.supp v = true → r.L.supp v = true → False) : a.L.Disjoint (inL I r).L := fun v ⟨h1, h2⟩ => hdisj v h1 h2

/-- `r` and `inR a` share nothing. -/
theorem disj_r_inR (hdisj : ∀ v, a.L.supp v = true → r.L.supp v = true → False) : r.L.Disjoint (inR K a).L := fun v ⟨h1, h2⟩ => hdisj v h2 h1

/-- **The juxtaposition** `a ⊕ r : ε → Q`. -/
def jux (hdisj : ∀ v, a.L.supp v = true → r.L.supp v = true → False) : Big S Face.origin (face I K) := (inL I r).comp a (disj_a_inL a r hdisj)

/-- **`inR a ∘ r = inL r ∘ a`**: both put `a` in the roots of `I` and `r` in
    those of `K`, and link `r`'s names shifted. -/
theorem jux_comm (hdisj : ∀ v, a.L.supp v = true → r.L.supp v = true → False) :
    (inR K a).comp r (disj_r_inR a r hdisj) = jux a r hdisj := by
  have nodeA : ∀ v c, a.P.ctrl v = some c → r.P.ctrl v = none := by
    intro v c hc
    cases hr : r.P.ctrl v with
    | none => rfl
    | some c' =>
        exact (hdisj v (a.L.supp_of_node (a.node_L (by rw [hc]; exact fun e => nomatch e)))
          (r.L.supp_of_node (r.node_L (by rw [hr]; exact fun e => nomatch e)))).elim
  have hcP : ((inR K a).comp r (disj_r_inR a r hdisj)).P.ctrl = (jux a r hdisj).P.ctrl := by
    funext v
    show PlG.compCtrl (inRP K.width a.P) r.P v = PlG.compCtrl (inLP I.width r.P) a.P v
    cases ha : a.P.ctrl v with
    | some c =>
        rw [PlG.compCtrl_of_none _ _ (nodeA v c ha), PlG.compCtrl_of_some _ _ ha]
        exact ha
    | none =>
        rw [PlG.compCtrl_of_none _ _ ha]
        cases hr : r.P.ctrl v with
        | some c => rw [PlG.compCtrl_of_some _ _ hr]; exact hr.symm
        | none => rw [PlG.compCtrl_of_none _ _ hr]; exact ha.trans hr.symm
  refine Big.ext (PlG.ext hcP ?_) (LiG.ext ?_ ?_ ?_)
  · funext w
    cases w with
    | inl s => exact s.elim0
    | inr v =>
        show PlG.compPrnt (inRP K.width a.P) r.P (.inr v) =
          PlG.compPrnt (inLP I.width r.P) a.P (.inr v)
        cases ha : a.P.ctrl v with
        | some c =>
            rw [PlG.compPrnt_of_none _ _ (nodeA v c ha), PlG.compPrnt_of_some _ _ ha]
            show inRPrnt K.width a.P (.inr v) = _
            rw [inRPrnt_node K.width ha]
            exact (fun x => by cases x <;> rfl : ∀ x : Nat ⊕ Fin I.width,
              PlG.embL K.width x = (inLP I.width r.P).lift x) _
        | none =>
            rw [PlG.compPrnt_of_none _ _ ha]
            show _ = inLPrnt I.width r.P (.inr v)
            cases hr : r.P.ctrl v with
            | some c =>
                rw [PlG.compPrnt_of_some _ _ hr, inLPrnt_node I.width hr]
                exact (fun x => by cases x <;> rfl : ∀ x : Nat ⊕ Fin K.width,
                  (inRP K.width a.P).lift x = PlG.embR I.width x) _
            | none =>
                rw [PlG.compPrnt_of_none _ _ hr, inLPrnt_none I.width hr]
                exact inRPrnt_none K.width ha
  · rw [← ((inR K a).comp r (disj_r_inR a r hdisj)).ctrl_eq, ← (jux a r hdisj).ctrl_eq]
    exact hcP
  · funext e
    show (r.L.edge e || a.L.edge e) = (a.L.edge e || r.L.edge e)
    exact Bool.or_comm _ _
  · funext p
    cases p with
    | name x =>
        show (r.L.link (.name x)).bind (LiG.liftL (inRL I a.L)) =
          (a.L.link (.name x)).bind (LiG.liftL (inLL I r.L))
        rw [r.L.link_name_none rfl, a.L.link_name_none rfl]; rfl
    | port v i =>
        show LiG.compLink (inRL I a.L) r.L (.port v i) = LiG.compLink (inLL I r.L) a.L (.port v i)
        cases ha : a.L.ctrl v with
        | some c =>
            have hr : r.L.ctrl v = none := by
              rw [← r.ctrl_eq]; exact nodeA v c (by rw [a.ctrl_eq]; exact ha)
            rw [LiG.compLink_port_of_none _ _ hr, LiG.compLink_port_of_some _ _ ha]
            show a.L.link (.port v i) = _
            cases hl : a.L.link (.port v i) with
            | none => rfl
            | some l =>
                cases l with
                | edge e => rfl
                | name x =>
                    show _ = (if I.names.mem x = true then some (Lk.name x) else none)
                    rw [if_pos (a.L.cod_name _ _ hl)]
        | none =>
            rw [LiG.compLink_port_of_none _ _ ha]
            show _ = (r.L.link (.port v i)).map (shL I)
            cases hr : r.L.ctrl v with
            | some c =>
                rw [LiG.compLink_port_of_some _ _ hr]
                cases hl : r.L.link (.port v i) with
                | none => rfl
                | some l =>
                    cases l with
                    | edge e => rfl
                    | name y =>
                        show (if K.names.mem y = true then some (Lk.name (sh I y)) else none) = _
                        rw [if_pos (r.L.cod_name _ _ hl)]
                        rfl
            | none =>
                rw [LiG.compLink_port_of_none _ _ hr, r.L.link_port_none hr i]
                exact a.L.link_port_none ha i

end Square


/-! ## A bound of a disjoint pair -/

/-- **A bound `B₀ ∘ a = z = B₁ ∘ r`** of an agent and a disjoint redex that is
    open and has no idle names (TR-580 Prop 13.3's hypotheses). -/
structure Bnd {I K M : Face} (a : BigH S Face.origin I) (r : BigH S Face.origin K)
    (B₀ : BigH S I M) (B₁ : BigH S K M) where
  z : BigH S Face.origin M
  hz₀ : (BIGH S).Comp B₀ a z
  hz₁ : (BIGH S).Comp B₁ r z
  disj : ∀ v, a.big.L.supp v = true → r.big.L.supp v = true → False
  opn : r.big.IsOpen
  idle : r.big.NoIdleNames

namespace Bnd

variable {I K M : Face} {a : BigH S Face.origin I} {r : BigH S Face.origin K}
  {B₀ : BigH S I M} {B₁ : BigH S K M} (h : Bnd a r B₀ B₁)

include h

theorem zP₀ : h.z.big.P = B₀.big.P.comp a.big.P (Big.disjointP h.hz₀.1) :=
  congrArg Big.P h.hz₀.2
theorem zP₁ : h.z.big.P = B₁.big.P.comp r.big.P (Big.disjointP h.hz₁.1) :=
  congrArg Big.P h.hz₁.2
theorem zL₀ : h.z.big.L = B₀.big.L.comp a.big.L h.hz₀.1 := congrArg Big.L h.hz₀.2
theorem zL₁ : h.z.big.L = B₁.big.L.comp r.big.L h.hz₁.1 := congrArg Big.L h.hz₁.2

/-- Controls in the two readings of `z`. -/
theorem ctrl_eq₀₁ (v : Nat) :
    PlG.compCtrl B₀.big.P a.big.P v = PlG.compCtrl B₁.big.P r.big.P v := by
  have e := congrArg (fun P => PlG.ctrl P v) (h.zP₀.symm.trans h.zP₁)
  exact e

/-- Parents in the two readings of `z`. -/
theorem prnt_eq₀₁ (v : Nat) :
    PlG.compPrnt B₀.big.P a.big.P (.inr v) = PlG.compPrnt B₁.big.P r.big.P (.inr v) := by
  have e := congrArg (fun P => PlG.prnt P (.inr v)) (h.zP₀.symm.trans h.zP₁)
  exact e

/-- Links in the two readings of `z`. -/
theorem link_eq₀₁ (p : Pt) :
    LiG.compLink B₀.big.L a.big.L p = LiG.compLink B₁.big.L r.big.L p := by
  have e := congrArg (fun L => LiG.link L p) (h.zL₀.symm.trans h.zL₁)
  exact e

/-- Edges in the two readings of `z`. -/
theorem edge_eq₀₁ (e : Nat) :
    (a.big.L.edge e || B₀.big.L.edge e) = (r.big.L.edge e || B₁.big.L.edge e) := by
  have e' := congrArg (fun L => LiG.edge L e) (h.zL₀.symm.trans h.zL₁)
  exact e'

/-- A node of `a` is not a node of `r`. -/
theorem r_of_a {v : Nat} {c : Ctrl} (hv : a.big.P.ctrl v = some c) : r.big.P.ctrl v = none := by
  cases hr : r.big.P.ctrl v with
  | none => rfl
  | some c' =>
      exact (h.disj v (a.big.L.supp_of_node (a.big.node_L (by rw [hv]; exact fun e => nomatch e)))
        (r.big.L.supp_of_node (r.big.node_L (by rw [hr]; exact fun e => nomatch e)))).elim

/-- A node of `a` is not a node of `B₀`. -/
theorem B₀_of_a {v : Nat} {c : Ctrl} (hv : a.big.P.ctrl v = some c) : B₀.big.P.ctrl v = none := by
  cases hb : B₀.big.P.ctrl v with
  | none => rfl
  | some c' =>
      exact (h.hz₀.1 v ⟨a.big.L.supp_of_node (a.big.node_L (by rw [hv]; exact fun e => nomatch e)),
        B₀.big.L.supp_of_node (B₀.big.node_L (by rw [hb]; exact fun e => nomatch e))⟩).elim

/-- A node of `r` is not a node of `B₁`. -/
theorem B₁_of_r {v : Nat} {c : Ctrl} (hv : r.big.P.ctrl v = some c) : B₁.big.P.ctrl v = none := by
  cases hb : B₁.big.P.ctrl v with
  | none => rfl
  | some c' =>
      exact (h.hz₁.1 v ⟨r.big.L.supp_of_node (r.big.node_L (by rw [hv]; exact fun e => nomatch e)),
        B₁.big.L.supp_of_node (B₁.big.node_L (by rw [hb]; exact fun e => nomatch e))⟩).elim

/-- A node of `r` is not a node of `a`. -/
theorem a_of_r {v : Nat} {c : Ctrl} (hv : r.big.P.ctrl v = some c) : a.big.P.ctrl v = none := by
  cases ha : a.big.P.ctrl v with
  | none => rfl
  | some c' => rw [h.r_of_a ha] at hv; exact nomatch hv

/-- **A node of `r` is a node of `B₀`**, with its control. -/
theorem B₀_of_r {v : Nat} {c : Ctrl} (hv : r.big.P.ctrl v = some c) : B₀.big.P.ctrl v = some c := by
  have e := h.ctrl_eq₀₁ v
  rw [PlG.compCtrl_of_some _ _ hv, PlG.compCtrl_of_none _ _ (h.a_of_r hv)] at e
  exact e

/-- **A node of `a` is a node of `B₁`**, with its control. -/
theorem B₁_of_a {v : Nat} {c : Ctrl} (hv : a.big.P.ctrl v = some c) : B₁.big.P.ctrl v = some c := by
  have e := h.ctrl_eq₀₁ v
  rw [PlG.compCtrl_of_some _ _ hv, PlG.compCtrl_of_none _ _ (h.r_of_a hv)] at e
  exact e.symm

/-- Off `a` and `r`, `B₀` and `B₁` have the same controls. -/
theorem B₀_B₁ {v : Nat} (ha : a.big.P.ctrl v = none) (hr : r.big.P.ctrl v = none) :
    B₀.big.P.ctrl v = B₁.big.P.ctrl v := by
  have e := h.ctrl_eq₀₁ v
  rwa [PlG.compCtrl_of_none _ _ ha, PlG.compCtrl_of_none _ _ hr] at e


/-- Off `a` and `r`, `B₀` and `B₁` give a node the same parent. -/
theorem prnt_nonar {v : Nat} (ha : a.big.P.ctrl v = none) (hr : r.big.P.ctrl v = none) :
    B₀.big.P.prnt (.inr v) = B₁.big.P.prnt (.inr v) := by
  have e := h.prnt_eq₀₁ v
  rwa [PlG.compPrnt_of_none _ _ ha, PlG.compPrnt_of_none _ _ hr] at e

/-- A node of `r` has, in `B₀`, its `r`-parent read through `B₁`. -/
theorem prnt_r {v : Nat} {c : Ctrl} (hr : r.big.P.ctrl v = some c) :
    B₀.big.P.prnt (.inr v) = PlG.lift B₁.big.P (r.big.P.prnt (.inr v)) := by
  have e := h.prnt_eq₀₁ v
  rwa [PlG.compPrnt_of_none _ _ (h.a_of_r hr), PlG.compPrnt_of_some _ _ hr] at e

/-- A node of `a` has, in `B₁`, its `a`-parent read through `B₀`. -/
theorem prnt_a {v : Nat} {c : Ctrl} (ha : a.big.P.ctrl v = some c) :
    B₁.big.P.prnt (.inr v) = PlG.lift B₀.big.P (a.big.P.prnt (.inr v)) := by
  have e := h.prnt_eq₀₁ v
  rw [PlG.compPrnt_of_some _ _ ha, PlG.compPrnt_of_none _ _ (h.r_of_a ha)] at e
  exact e.symm

/-- **`B₀` puts a site of `I` in no node of `r`**: `a`'s region there has a
    node, which `B₁` would then put in a node of `r`. -/
theorem site_not_r {s : Fin I.width} {u : Nat} (hs : B₀.big.P.prnt (.inl s) = .inl u) :
    r.big.P.ctrl u = none := by
  cases hr : r.big.P.ctrl u with
  | none => rfl
  | some c =>
      refine (a.hard.1 s (fun w hw hp => ?_)).elim
      cases w with
      | inl t => exact t.elim0
      | inr x =>
          obtain ⟨cx, hcx⟩ : ∃ c, a.big.P.ctrl x = some c := by
            cases h' : a.big.P.ctrl x with
            | none => exact absurd h' (hw x rfl)
            | some c => exact ⟨c, rfl⟩
          have e := h.prnt_a hcx
          rw [hp] at e
          have hB : B₁.big.P.ctrl u ≠ none :=
            B₁.big.P.closed (.inr x) u (fun y e' => by
              cases e'; rw [h.B₁_of_a hcx]; exact fun e => nomatch e) (e.trans hs)
          exact hB (h.B₁_of_r hr)

/-- **`B₁` puts a site of `K` in no node of `a`**, symmetrically. -/
theorem site_not_a {k : Fin K.width} {u : Nat} (hk : B₁.big.P.prnt (.inl k) = .inl u) :
    a.big.P.ctrl u = none := by
  cases ha : a.big.P.ctrl u with
  | none => rfl
  | some c =>
      refine (r.hard.1 k (fun w hw hp => ?_)).elim
      cases w with
      | inl t => exact t.elim0
      | inr x =>
          obtain ⟨cx, hcx⟩ : ∃ c, r.big.P.ctrl x = some c := by
            cases h' : r.big.P.ctrl x with
            | none => exact absurd h' (hw x rfl)
            | some c => exact ⟨c, rfl⟩
          have e := h.prnt_r hcx
          rw [hp] at e
          have hB : B₀.big.P.ctrl u ≠ none :=
            B₀.big.P.closed (.inr x) u (fun y e' => by
              cases e'; rw [h.B₀_of_r hcx]; exact fun e => nomatch e) (e.trans hk)
          exact hB (h.B₀_of_a ha)

/-- A node of `B₀` off `r` has its parent off `r`. -/
theorem node_not_r {v u : Nat} (hr : r.big.P.ctrl v = none) (hv : B₀.big.P.ctrl v ≠ none)
    (hp : B₀.big.P.prnt (.inr v) = .inl u) : r.big.P.ctrl u = none := by
  cases hru : r.big.P.ctrl u with
  | none => rfl
  | some c =>
      have ha : a.big.P.ctrl v = none := by
        cases ha : a.big.P.ctrl v with
        | none => rfl
        | some c' => exact absurd (h.B₀_of_a ha) hv
      have hB : B₁.big.P.ctrl u ≠ none :=
        B₁.big.P.closed (.inr v) u (fun y e' => by
          cases e'; rw [← h.B₀_B₁ ha hr]; exact hv) ((h.prnt_nonar ha hr).symm.trans hp)
      exact (hB (h.B₁_of_r hru)).elim

/-- Off `a` and `r`, `B₀` and `B₁` link a port alike. -/
theorem link_nonar {v : Nat} (ha : a.big.L.ctrl v = none) (hr : r.big.L.ctrl v = none) (i : Nat) :
    B₀.big.L.link (.port v i) = B₁.big.L.link (.port v i) := by
  have e := h.link_eq₀₁ (.port v i)
  rwa [LiG.compLink_port_of_none _ _ ha, LiG.compLink_port_of_none _ _ hr] at e

/-- A port of `r` is linked, in `B₀`, as `r` links it read through `B₁`. -/
theorem link_r {v : Nat} {c : Ctrl} (hr : r.big.L.ctrl v = some c) (i : Nat) :
    B₀.big.L.link (.port v i) = (r.big.L.link (.port v i)).bind (LiG.liftL B₁.big.L) := by
  have ha : a.big.L.ctrl v = none := by
    rw [← a.big.ctrl_eq]; exact h.a_of_r (by rw [r.big.ctrl_eq]; exact hr)
  have e := h.link_eq₀₁ (.port v i)
  rwa [LiG.compLink_port_of_none _ _ ha, LiG.compLink_port_of_some _ _ hr] at e

/-- A port of `a` is linked, in `B₁`, as `a` links it read through `B₀`. -/
theorem link_a {v : Nat} {c : Ctrl} (ha : a.big.L.ctrl v = some c) (i : Nat) :
    B₁.big.L.link (.port v i) = (a.big.L.link (.port v i)).bind (LiG.liftL B₀.big.L) := by
  have hr : r.big.L.ctrl v = none := by
    rw [← r.big.ctrl_eq]; exact h.r_of_a (by rw [a.big.ctrl_eq]; exact ha)
  have e := h.link_eq₀₁ (.port v i)
  rw [LiG.compLink_port_of_some _ _ ha, LiG.compLink_port_of_none _ _ hr] at e
  exact e.symm

/-- **`B₁` links a name of `K` to no edge of `a`**: some port of `r` is linked
    to it (no idle names), and `B₀` links that port. -/
theorem name_edge {y e : Nat} (hy : K.names.mem y = true)
    (he : B₁.big.L.link (.name y) = some (.edge e)) : B₀.big.L.edge e = true := by
  obtain ⟨p, hp⟩ := h.idle y hy
  cases p with
  | name x =>
      have := r.big.L.dom_name x
      rw [hp] at this
      exact nomatch this
  | port v i =>
      obtain ⟨c, hc⟩ : ∃ c, r.big.L.ctrl v = some c := by
        cases h' : r.big.L.ctrl v with
        | none => rw [r.big.L.link_port_none h' i] at hp; exact nomatch hp
        | some c => exact ⟨c, rfl⟩
      have e' := h.link_r hc i
      rw [hp] at e'
      exact B₀.big.L.cod_edge _ _ (e'.trans he)

/-- `B₀` has the edges of `z` off `a`, `B₁` all of them (`r` is open). -/
theorem edge_B₀ (e : Nat) : (a.big.L.edge e || B₀.big.L.edge e) = B₁.big.L.edge e := by
  have := h.edge_eq₀₁ e
  rwa [h.opn e, Bool.false_or] at this

end Bnd


/-! ## The mediator `H : Q → M` -/

section Mediator

variable {I K M : Face} (r : BigH S Face.origin K) (B₀ : BigH S I M) (B₁ : BigH S K M)

/-- The controls of the mediator: `B₀`'s, off `r`. -/
def mCtrl (v : Nat) : Option Ctrl :=
  match r.big.P.ctrl v with
  | some _ => none
  | none => B₀.big.P.ctrl v

/-- The parents of the mediator: a root of `I` placed as `B₀` places that
    site, a root of `K` as `B₁` does; a node as in `B₀`. -/
def mPrnt : Fin (I.width + K.width) ⊕ Nat → Nat ⊕ Fin M.width
  | .inl q => match splitFin q with
    | .inl s => B₀.big.P.prnt (.inl s)
    | .inr k => B₁.big.P.prnt (.inl k)
  | .inr v => match r.big.P.ctrl v with
    | some _ => .inl v
    | none => B₀.big.P.prnt (.inr v)

/-- The links of the mediator: a name of `I` as in `B₀`, a shifted name of
    `K` as in `B₁`, a port as in `B₀`. -/
def mLink : Pt → Option Lk
  | .name q => if I.names.mem q = true then B₀.big.L.link (.name q)
      else if (shiftSet I.names.bound K.names).mem q = true then
        B₁.big.L.link (.name (q - I.names.bound))
      else none
  | .port v i => match r.big.P.ctrl v with
    | some _ => none
    | none => B₀.big.L.link (.port v i)

variable {r B₀ B₁}

theorem mCtrl_r {v : Nat} {c : Ctrl} (h : r.big.P.ctrl v = some c) : mCtrl r B₀ v = none := by
  unfold mCtrl; rw [h]
theorem mCtrl_off {v : Nat} (h : r.big.P.ctrl v = none) : mCtrl r B₀ v = B₀.big.P.ctrl v := by
  unfold mCtrl; rw [h]
theorem mCtrl_ne {v : Nat} (h : mCtrl r B₀ v ≠ none) :
    r.big.P.ctrl v = none ∧ B₀.big.P.ctrl v ≠ none := by
  cases hr : r.big.P.ctrl v with
  | some c => exact absurd (mCtrl_r hr) h
  | none => exact ⟨rfl, by rwa [mCtrl_off hr] at h⟩
theorem mPrnt_left (s : Fin I.width) :
    mPrnt r B₀ B₁ (.inl (Fin.castAdd K.width s)) = B₀.big.P.prnt (.inl s) := by
  show (match splitFin (Fin.castAdd K.width s) with | .inl s => _ | .inr k => _) = _
  rw [splitFin_castAdd]
theorem mPrnt_right (k : Fin K.width) :
    mPrnt r B₀ B₁ (.inl (Fin.natAdd I.width k)) = B₁.big.P.prnt (.inl k) := by
  show (match splitFin (Fin.natAdd I.width k : Fin (I.width + K.width)) with
    | .inl s => _ | .inr k => _) = _
  rw [splitFin_natAdd]
theorem mPrnt_r {v : Nat} {c : Ctrl} (h : r.big.P.ctrl v = some c) :
    mPrnt r B₀ B₁ (.inr v) = .inl v := by
  show (match r.big.P.ctrl v with | some _ => _ | none => _) = _
  rw [h]
theorem mPrnt_off {v : Nat} (h : r.big.P.ctrl v = none) :
    mPrnt r B₀ B₁ (.inr v) = B₀.big.P.prnt (.inr v) := by
  show (match r.big.P.ctrl v with | some _ => _ | none => _) = _
  rw [h]
theorem mLink_left {x : Nat} (hx : I.names.mem x = true) :
    mLink r B₀ B₁ (.name x) = B₀.big.L.link (.name x) := by
  show (if I.names.mem x = true then _ else _) = _
  rw [if_pos hx]
theorem mLink_right {y : Nat} (hy : K.names.mem y = true) :
    mLink r B₀ B₁ (.name (sh I y)) = B₁.big.L.link (.name y) := by
  have hI : I.names.mem (sh I y) = false := by
    cases hm : I.names.mem (sh I y) with
    | false => rfl
    | true =>
        have := lt_bound_of_mem hm
        unfold sh at this
        omega
  show (if I.names.mem (sh I y) = true then _ else _) = _
  rw [if_neg (by rw [hI]; exact fun e => nomatch e),
    if_pos (show (shiftSet I.names.bound K.names).mem (sh I y) = true by
      unfold sh; rw [mem_shiftSet_add]; exact hy)]
  show B₁.big.L.link (.name (y + I.names.bound - I.names.bound)) = _
  rw [Nat.add_sub_cancel]
theorem mLink_r {v : Nat} {c : Ctrl} (h : r.big.P.ctrl v = some c) (i : Nat) :
    mLink r B₀ B₁ (.port v i) = none := by
  show (match r.big.P.ctrl v with | some _ => _ | none => _) = _
  rw [h]
theorem mLink_off {v : Nat} (h : r.big.P.ctrl v = none) (i : Nat) :
    mLink r B₀ B₁ (.port v i) = B₀.big.L.link (.port v i) := by
  show (match r.big.P.ctrl v with | some _ => _ | none => _) = _
  rw [h]

end Mediator

namespace Bnd

variable {I K M : Face} {a : BigH S Face.origin I} {r : BigH S Face.origin K}
  {B₀ : BigH S I M} {B₁ : BigH S K M} (h : Bnd a r B₀ B₁)

/-- **The place graph of the mediator.** -/
def mP : PlG S (I.width + K.width) M.width where
  ctrl := mCtrl r B₀
  prnt := mPrnt r B₀ B₁
  bound := tightBound (mCtrl r B₀) B₀.big.P.bound
  bound_spec := tightBound_spec _ _ (fun v hv => by
    unfold mCtrl
    cases r.big.P.ctrl v with
    | some _ => rfl
    | none => exact B₀.big.P.bound_spec v hv)
  bound_tight := tightBound_tight _ _
  junk := fun v hv => by
    cases hr : r.big.P.ctrl v with
    | some c => exact mPrnt_r hr
    | none =>
        rw [mPrnt_off hr]
        exact B₀.big.P.junk v (by rwa [mCtrl_off hr] at hv)
  closed := fun w u hw hp => by
    cases w with
    | inl q =>
        rcases fin_add_split q with ⟨s, rfl⟩ | ⟨k, rfl⟩
        · rw [mPrnt_left] at hp
          rw [mCtrl_off (h.site_not_r hp)]
          exact B₀.big.P.closed (.inl s) u (fun _ e => nomatch e) hp
        · rw [mPrnt_right] at hp
          have hB : B₁.big.P.ctrl u ≠ none :=
            B₁.big.P.closed (.inl k) u (fun _ e => nomatch e) hp
          have hr : r.big.P.ctrl u = none := by
            cases hr : r.big.P.ctrl u with
            | none => rfl
            | some c => exact absurd (h.B₁_of_r hr) hB
          rw [mCtrl_off hr, h.B₀_B₁ (h.site_not_a hp) hr]
          exact hB
    | inr v =>
        obtain ⟨hr, hv⟩ := mCtrl_ne (hw v rfl)
        rw [mPrnt_off hr] at hp
        rw [mCtrl_off (h.node_not_r hr hv hp)]
        exact B₀.big.P.closed (.inr v) u (fun x e => by cases e; exact hv) hp
  acyclic := by
    obtain ⟨d, hd⟩ := B₀.big.P.acyclic
    exact ⟨d, fun v u hv hp => by
      obtain ⟨hr, hv'⟩ := mCtrl_ne hv
      rw [mPrnt_off hr] at hp
      exact hd v u hv' hp⟩
  atomic := fun w u c hw hp hc => by
    have hc' : r.big.P.ctrl u = none ∧ B₀.big.P.ctrl u = some c := by
      cases hr : r.big.P.ctrl u with
      | some c' => rw [mCtrl_r hr] at hc; exact nomatch hc
      | none => exact ⟨rfl, by rwa [mCtrl_off hr] at hc⟩
    cases w with
    | inl q =>
        rcases fin_add_split q with ⟨s, rfl⟩ | ⟨k, rfl⟩
        · rw [mPrnt_left] at hp
          exact B₀.big.P.atomic (.inl s) u c (fun _ e => nomatch e) hp hc'.2
        · rw [mPrnt_right] at hp
          exact B₁.big.P.atomic (.inl k) u c (fun _ e => nomatch e) hp
            (by rw [← h.B₀_B₁ (h.site_not_a hp) hc'.1]; exact hc'.2)
    | inr v =>
        obtain ⟨hr, hv⟩ := mCtrl_ne (hw v rfl)
        rw [mPrnt_off hr] at hp
        exact B₀.big.P.atomic (.inr v) u c (fun x e => by cases e; exact hv) hp hc'.2

/-- **The link graph of the mediator.** -/
def mL : LiG S (face I K).names M.names where
  ctrl := mCtrl r B₀
  edge := B₀.big.L.edge
  link := mLink r B₀ B₁
  bound := tightB (fun v => (mCtrl r B₀ v).isSome || B₀.big.L.edge v) B₀.big.L.bound
  bound_spec := tightB_spec _ _ (fun v hv => by
    have hB := B₀.big.L.bound_spec v hv
    obtain ⟨hc, he⟩ := bor_false hB
    show ((mCtrl r B₀ v).isSome || B₀.big.L.edge v) = false
    rw [he, Bool.or_false]
    unfold mCtrl
    cases r.big.P.ctrl v with
    | some _ => rfl
    | none => rw [B₀.big.ctrl_eq]; exact hc)
  bound_tight := tightB_tight _ _
  node_edge := fun v hv => by
    obtain ⟨-, hv'⟩ := mCtrl_ne hv
    exact B₀.big.L.node_edge v (by rw [← B₀.big.ctrl_eq]; exact hv')
  dom_name := fun q => by
    show (mLink r B₀ B₁ (.name q)).isSome = (I.names.mem q || (shiftSet I.names.bound K.names).mem q)
    cases hI : I.names.mem q with
    | true => rw [mLink_left hI, B₀.big.L.dom_name q, hI]; rfl
    | false =>
        have hm : mLink r B₀ B₁ (.name q) =
            (if (shiftSet I.names.bound K.names).mem q = true then
              B₁.big.L.link (.name (q - I.names.bound)) else none) := by
          show (if I.names.mem q = true then _ else _) = _
          rw [if_neg (by rw [hI]; exact fun e => nomatch e)]
        rw [hm, Bool.false_or]
        cases hs : (shiftSet I.names.bound K.names).mem q with
        | false => rfl
        | true =>
            rw [if_pos rfl, B₁.big.L.dom_name]
            rw [mem_shiftSet] at hs
            cases hd : decide (I.names.bound ≤ q) with
            | false => rw [hd, Bool.false_and] at hs; exact nomatch hs
            | true => rw [hd, Bool.true_and] at hs; exact hs
  dom_port := fun v i => by
    cases hr : r.big.P.ctrl v with
    | some c =>
        rw [show mLink r B₀ B₁ (.port v i) = none from mLink_r hr i]
        show false = portB S (mCtrl r B₀) v i
        unfold portB; rw [mCtrl_r hr]
    | none =>
        rw [show mLink r B₀ B₁ (.port v i) = B₀.big.L.link (.port v i) from mLink_off hr i,
          B₀.big.L.dom_port v i]
        exact LiG.portB_congr (by rw [mCtrl_off hr, B₀.big.ctrl_eq]) i
  cod_edge := fun p e hp => by
    cases p with
    | name q =>
        cases hI : I.names.mem q with
        | true => rw [mLink_left hI] at hp; exact B₀.big.L.cod_edge _ _ hp
        | false =>
            have hp' : (if I.names.mem q = true then B₀.big.L.link (.name q)
                else if (shiftSet I.names.bound K.names).mem q = true then
                  B₁.big.L.link (.name (q - I.names.bound)) else none) = some (.edge e) := hp
            rw [if_neg (by rw [hI]; exact fun e => nomatch e)] at hp'
            cases hs : (shiftSet I.names.bound K.names).mem q with
            | false => rw [if_neg (by rw [hs]; exact fun e => nomatch e)] at hp'; exact nomatch hp'
            | true =>
                rw [if_pos hs] at hp'
                rw [mem_shiftSet] at hs
                have hK : K.names.mem (q - I.names.bound) = true := by
                  cases hd : decide (I.names.bound ≤ q) with
                  | false => rw [hd, Bool.false_and] at hs; exact nomatch hs
                  | true => rw [hd, Bool.true_and] at hs; exact hs
                exact h.name_edge hK hp'
    | port v i =>
        cases hr : r.big.P.ctrl v with
        | some c => rw [mLink_r hr i] at hp; exact nomatch hp
        | none => rw [mLink_off hr i] at hp; exact B₀.big.L.cod_edge _ _ hp
  cod_name := fun p y hp => by
    cases p with
    | name q =>
        cases hI : I.names.mem q with
        | true => rw [mLink_left hI] at hp; exact B₀.big.L.cod_name _ _ hp
        | false =>
            have hp' : (if I.names.mem q = true then B₀.big.L.link (.name q)
                else if (shiftSet I.names.bound K.names).mem q = true then
                  B₁.big.L.link (.name (q - I.names.bound)) else none) = some (.name y) := hp
            rw [if_neg (by rw [hI]; exact fun e => nomatch e)] at hp'
            cases hs : (shiftSet I.names.bound K.names).mem q with
            | false => rw [if_neg (by rw [hs]; exact fun e => nomatch e)] at hp'; exact nomatch hp'
            | true => rw [if_pos hs] at hp'; exact B₁.big.L.cod_name _ _ hp'
    | port v i =>
        cases hr : r.big.P.ctrl v with
        | some c => rw [mLink_r hr i] at hp; exact nomatch hp
        | none => rw [mLink_off hr i] at hp; exact B₀.big.L.cod_name _ _ hp


/-- **The mediator is hard**: a root, or a non-atomic node, barren in `H` would
    be barren in `B₀` — a child `B₀` gives it is a site of `I`, a node off `r`,
    or a top node of `r`, whose region's site in `K` `H` places there. -/
theorem mP_hard : h.mP.Hard := by
  refine ⟨fun ρ hb => B₀.hard.1 ρ (fun w hw hp => ?_), fun v c hc ha hb => ?_⟩
  · cases w with
    | inl s =>
        exact hb (.inl (Fin.castAdd K.width s)) (fun _ e => nomatch e)
          ((mPrnt_left (r := r) (B₁ := B₁) s).trans hp)
    | inr x =>
        have hx : B₀.big.P.ctrl x ≠ none := hw x rfl
        cases hr : r.big.P.ctrl x with
        | none =>
            exact hb (.inr x) (fun y e => by
              cases e; show mCtrl r B₀ x ≠ none; rw [mCtrl_off hr]; exact hx)
              ((mPrnt_off (B₁ := B₁) hr).trans hp)
        | some c =>
            have e := h.prnt_r hr
            rw [hp] at e
            cases hrp : r.big.P.prnt (.inr x) with
            | inl u => rw [hrp] at e; cases e
            | inr k =>
                rw [hrp] at e
                exact hb (.inl (Fin.natAdd I.width k)) (fun _ e => nomatch e)
                  ((mPrnt_right (r := r) (B₀ := B₀) k).trans e.symm)
  · have hc' : r.big.P.ctrl v = none ∧ B₀.big.P.ctrl v = some c := by
      cases hr : r.big.P.ctrl v with
      | some c' => exact absurd hc (by show mCtrl r B₀ v ≠ some c; rw [mCtrl_r hr]; exact fun e => nomatch e)
      | none => exact ⟨rfl, by have := hc; change mCtrl r B₀ v = some c at this; rwa [mCtrl_off hr] at this⟩
    refine B₀.hard.2 v c hc'.2 ha (fun w hw hp => ?_)
    cases w with
    | inl s =>
        exact hb (.inl (Fin.castAdd K.width s)) (fun _ e => nomatch e)
          ((mPrnt_left (r := r) (B₁ := B₁) s).trans hp)
    | inr x =>
        have hx : B₀.big.P.ctrl x ≠ none := hw x rfl
        cases hr : r.big.P.ctrl x with
        | none =>
            exact hb (.inr x) (fun y e => by
              cases e; show mCtrl r B₀ x ≠ none; rw [mCtrl_off hr]; exact hx)
              ((mPrnt_off (B₁ := B₁) hr).trans hp)
        | some c₀ =>
            have e := h.prnt_r hr
            rw [hp] at e
            cases hrp : r.big.P.prnt (.inr x) with
            | inl u =>
                rw [hrp] at e
                cases e
                have hu : r.big.P.ctrl v ≠ none :=
                  r.big.P.closed (.inr x) v (fun y e' => by cases e'; rw [hr]; exact fun e => nomatch e) hrp
                exact hu hc'.1
            | inr k =>
                rw [hrp] at e
                exact hb (.inl (Fin.natAdd I.width k)) (fun _ e => nomatch e)
                  ((mPrnt_right (r := r) (B₀ := B₀) k).trans e.symm)

/-- **The mediator `H : Q → M`.** -/
def med : BigH S (face I K) M := ⟨⟨h.mP, h.mL, rfl⟩, h.mP_hard⟩

theorem med_ctrl (v : Nat) : h.med.big.P.ctrl v = mCtrl r B₀ v := rfl

/-- `inL r` and the mediator share nothing. -/
theorem disj_inL_med : (inLH I r).big.L.Disjoint h.med.big.L := fun v ⟨h1, h2⟩ => by
  change ((r.big.L.ctrl v).isSome || r.big.L.edge v) = true at h1
  change ((mCtrl r B₀ v).isSome || B₀.big.L.edge v) = true at h2
  rw [h.opn v, Bool.or_false] at h1
  obtain ⟨c, hc⟩ : ∃ c, r.big.P.ctrl v = some c := by
    rw [r.big.ctrl_eq]
    cases h' : r.big.L.ctrl v with
    | none => rw [h'] at h1; exact nomatch h1
    | some c => exact ⟨c, rfl⟩
  rw [mCtrl_r hc] at h2
  have h2 : B₀.big.L.edge v = true := h2
  have hn := B₀.big.L.node_edge v (by rw [← B₀.big.ctrl_eq, h.B₀_of_r hc]; exact fun e => nomatch e)
  rw [hn] at h2
  exact nomatch h2

/-- **`H ∘ inL r = B₀`.** -/
theorem med_left : (BIGH S).Comp h.med (inLH I r) B₀ := by
  refine ⟨h.disj_inL_med, ?_⟩
  have hcP : B₀.big.P.ctrl = (h.med.big.comp (inL I r.big) h.disj_inL_med).P.ctrl := by
    funext v
    show _ = PlG.compCtrl h.mP (inLP I.width r.big.P) v
    cases hr : r.big.P.ctrl v with
    | some c => rw [PlG.compCtrl_of_some _ _ (show (inLP I.width r.big.P).ctrl v = some c from hr)]; exact h.B₀_of_r hr
    | none => rw [PlG.compCtrl_of_none _ _ (show (inLP I.width r.big.P).ctrl v = none from hr)]; exact (mCtrl_off hr).symm
  refine Big.ext (PlG.ext hcP ?_) (LiG.ext ?_ ?_ ?_)
  · funext w
    cases w with
    | inl s =>
        show _ = PlG.lift h.mP (.inr (Fin.castAdd K.width s))
        exact (mPrnt_left (r := r) (B₁ := B₁) s).symm
    | inr v =>
        show _ = PlG.compPrnt h.mP (inLP I.width r.big.P) (.inr v)
        cases hr : r.big.P.ctrl v with
        | some c =>
            rw [PlG.compPrnt_of_some _ _ (show (inLP I.width r.big.P).ctrl v = some c from hr),
              h.prnt_r hr]
            show _ = PlG.lift h.mP (inLPrnt I.width r.big.P (.inr v))
            rw [inLPrnt_node I.width hr]
            have key : ∀ x : Nat ⊕ Fin K.width,
                PlG.lift B₁.big.P x = PlG.lift h.mP (PlG.embR I.width x) := fun x => by
              cases x with
              | inl u => rfl
              | inr k => exact (mPrnt_right (r := r) (B₀ := B₀) k).symm
            exact key _
        | none =>
            rw [PlG.compPrnt_of_none _ _ (show (inLP I.width r.big.P).ctrl v = none from hr)]
            exact (mPrnt_off (B₁ := B₁) hr).symm
  · exact B₀.big.ctrl_eq.symm.trans (hcP.trans (Big.ctrl_eq _))
  · funext e
    show _ = (r.big.L.edge e || B₀.big.L.edge e)
    rw [h.opn e, Bool.false_or]
  · funext p
    cases p with
    | name x =>
        show _ = ((inLL I r.big.L).link (.name x)).bind (LiG.liftL h.mL)
        cases hx : I.names.mem x with
        | true =>
            show _ = (if I.names.mem x = true then some (Lk.name x) else none).bind (LiG.liftL h.mL)
            rw [if_pos hx]
            exact (mLink_left (r := r) (B₁ := B₁) hx).symm
        | false =>
            show _ = (if I.names.mem x = true then some (Lk.name x) else none).bind (LiG.liftL h.mL)
            rw [if_neg (by rw [hx]; exact fun e => nomatch e), B₀.big.L.link_name_none hx]
            rfl
    | port v i =>
        show _ = LiG.compLink h.mL (inLL I r.big.L) (.port v i)
        cases hr : r.big.L.ctrl v with
        | some c =>
            rw [LiG.compLink_port_of_some _ _ (show (inLL I r.big.L).ctrl v = some c from hr),
              h.link_r hr]
            show _ = ((r.big.L.link (.port v i)).map (shL I)).bind (LiG.liftL h.mL)
            cases hl : r.big.L.link (.port v i) with
            | none => rfl
            | some l =>
                cases l with
                | edge e => rfl
                | name y =>
                    exact (mLink_right (r := r) (B₀ := B₀) (r.big.L.cod_name _ _ hl)).symm
        | none =>
            rw [LiG.compLink_port_of_none _ _ (show (inLL I r.big.L).ctrl v = none from hr)]
            exact (mLink_off (B₁ := B₁) (by rw [r.big.ctrl_eq]; exact hr) i).symm


/-- What the mediator holds, `B₀` holds. -/
theorem supp_med {v : Nat} (hv : h.med.big.L.supp v = true) : B₀.big.L.supp v = true := by
  change ((mCtrl r B₀ v).isSome || B₀.big.L.edge v) = true at hv
  change ((B₀.big.L.ctrl v).isSome || B₀.big.L.edge v) = true
  cases hr : r.big.P.ctrl v with
  | some c =>
      rw [mCtrl_r hr] at hv
      rw [show B₀.big.L.edge v = true from hv, Bool.or_true]
  | none => rw [mCtrl_off hr, B₀.big.ctrl_eq] at hv; exact hv

/-- `inR a` and the mediator share nothing. -/
theorem disj_inR_med : (inRH K a).big.L.Disjoint h.med.big.L := fun v ⟨h1, h2⟩ =>
  h.hz₀.1 v ⟨h1, h.supp_med h2⟩

/-- **`H ∘ inR a = B₁`.** -/
theorem med_right : (BIGH S).Comp h.med (inRH K a) B₁ := by
  refine ⟨h.disj_inR_med, ?_⟩
  have hcP : B₁.big.P.ctrl = (h.med.big.comp (inR K a.big) h.disj_inR_med).P.ctrl := by
    funext v
    show _ = PlG.compCtrl h.mP (inRP K.width a.big.P) v
    cases ha : a.big.P.ctrl v with
    | some c =>
        rw [PlG.compCtrl_of_some _ _ (show (inRP K.width a.big.P).ctrl v = some c from ha)]
        exact h.B₁_of_a ha
    | none =>
        rw [PlG.compCtrl_of_none _ _ (show (inRP K.width a.big.P).ctrl v = none from ha)]
        show _ = mCtrl r B₀ v
        cases hr : r.big.P.ctrl v with
        | some c => rw [mCtrl_r hr]; exact h.B₁_of_r hr
        | none => rw [mCtrl_off hr]; exact (h.B₀_B₁ ha hr).symm
  refine Big.ext (PlG.ext hcP ?_) (LiG.ext ?_ ?_ ?_)
  · funext w
    cases w with
    | inl k =>
        show _ = PlG.lift h.mP (.inr (Fin.natAdd I.width k))
        exact (mPrnt_right (r := r) (B₀ := B₀) k).symm
    | inr v =>
        show _ = PlG.compPrnt h.mP (inRP K.width a.big.P) (.inr v)
        cases ha : a.big.P.ctrl v with
        | some c =>
            rw [PlG.compPrnt_of_some _ _ (show (inRP K.width a.big.P).ctrl v = some c from ha),
              h.prnt_a ha]
            show _ = PlG.lift h.mP (inRPrnt K.width a.big.P (.inr v))
            rw [inRPrnt_node K.width ha]
            have key : ∀ x : Nat ⊕ Fin I.width,
                PlG.lift B₀.big.P x = PlG.lift h.mP (PlG.embL K.width x) := fun x => by
              cases x with
              | inl u => rfl
              | inr s => exact (mPrnt_left (r := r) (B₁ := B₁) s).symm
            exact key _
        | none =>
            rw [PlG.compPrnt_of_none _ _ (show (inRP K.width a.big.P).ctrl v = none from ha)]
            show _ = mPrnt r B₀ B₁ (.inr v)
            cases hr : r.big.P.ctrl v with
            | some c => rw [mPrnt_r hr]; exact B₁.big.P.junk v (h.B₁_of_r hr)
            | none => rw [mPrnt_off hr]; exact (h.prnt_nonar ha hr).symm
  · exact B₁.big.ctrl_eq.symm.trans (hcP.trans (Big.ctrl_eq _))
  · funext e
    show _ = (a.big.L.edge e || B₀.big.L.edge e)
    exact (h.edge_B₀ e).symm
  · funext p
    cases p with
    | name y =>
        cases hy : K.names.mem y with
        | true =>
            show _ = (if K.names.mem y = true then some (Lk.name (sh I y)) else none).bind
              (LiG.liftL h.mL)
            rw [if_pos hy]
            exact (mLink_right (r := r) (B₀ := B₀) hy).symm
        | false =>
            show _ = (if K.names.mem y = true then some (Lk.name (sh I y)) else none).bind
              (LiG.liftL h.mL)
            rw [if_neg (by rw [hy]; exact fun e => nomatch e), B₁.big.L.link_name_none hy]
            rfl
    | port v i =>
        show _ = LiG.compLink h.mL (inRL I a.big.L) (.port v i)
        cases ha : a.big.L.ctrl v with
        | some c =>
            rw [LiG.compLink_port_of_some _ _ (show (inRL I a.big.L).ctrl v = some c from ha),
              h.link_a ha]
            show _ = (a.big.L.link (.port v i)).bind (LiG.liftL h.mL)
            cases hl : a.big.L.link (.port v i) with
            | none => rfl
            | some l =>
                cases l with
                | edge e => rfl
                | name x =>
                    exact (mLink_left (r := r) (B₁ := B₁) (a.big.L.cod_name _ _ hl)).symm
        | none =>
            rw [LiG.compLink_port_of_none _ _ (show (inRL I a.big.L).ctrl v = none from ha)]
            show _ = mLink r B₀ B₁ (.port v i)
            cases hr : r.big.P.ctrl v with
            | some c =>
                rw [mLink_r hr]
                exact B₁.big.L.link_port_none
                  (by rw [← B₁.big.ctrl_eq]; exact h.B₁_of_r hr) i
            | none =>
                rw [mLink_off hr]
                exact (h.link_nonar ha (by rw [← r.big.ctrl_eq]; exact hr) i).symm

/-- **The mediator is unique**: a node of `r` is in no factor `H'` (disjoint
    from `inL r`); elsewhere `H' ∘ inL r = B₀` and `H' ∘ inR a = B₁` read off
    every place, port and name of `H'`. -/
theorem med_unique (H' : BigH S (face I K) M) (h₀ : (BIGH S).Comp H' (inLH I r) B₀)
    (h₁ : (BIGH S).Comp H' (inRH K a) B₁) : H' = h.med := by
  obtain ⟨d₀, e₀⟩ := h₀
  obtain ⟨d₁, e₁⟩ := h₁
  have hc : ∀ v, H'.big.P.ctrl v = mCtrl r B₀ v := fun v => by
    have e : B₀.big.P.ctrl v = PlG.compCtrl H'.big.P (inLP I.width r.big.P) v :=
      congrArg (fun B : Big S I M => B.P.ctrl v) e₀
    cases hr : r.big.P.ctrl v with
    | some c =>
        rw [mCtrl_r hr]
        cases hH : H'.big.P.ctrl v with
        | none => rfl
        | some c' =>
            exact (d₀ v ⟨by
              change ((r.big.L.ctrl v).isSome || r.big.L.edge v) = true
              rw [← r.big.ctrl_eq, hr]; rfl, by
              change ((H'.big.L.ctrl v).isSome || H'.big.L.edge v) = true
              rw [← H'.big.ctrl_eq, hH]; rfl⟩).elim
    | none =>
        rw [mCtrl_off hr]
        exact (PlG.compCtrl_of_none _ _
          (show (inLP I.width r.big.P).ctrl v = none from hr)).symm.trans e.symm
  have hp : ∀ w, H'.big.P.prnt w = mPrnt r B₀ B₁ w := fun w => by
    cases w with
    | inl q =>
        rcases fin_add_split q with ⟨s, rfl⟩ | ⟨k, rfl⟩
        · exact (congrArg (fun B : Big S I M => B.P.prnt (.inl s)) e₀).symm.trans
            (mPrnt_left (r := r) (B₁ := B₁) s).symm
        · exact (congrArg (fun B : Big S K M => B.P.prnt (.inl k)) e₁).symm.trans
            (mPrnt_right (r := r) (B₀ := B₀) k).symm
    | inr v =>
        cases hr : r.big.P.ctrl v with
        | some c =>
            exact (H'.big.P.junk v ((hc v).trans (mCtrl_r hr))).trans (mPrnt_r hr).symm
        | none =>
            have e : B₀.big.P.prnt (.inr v) =
                PlG.compPrnt H'.big.P (inLP I.width r.big.P) (.inr v) :=
              congrArg (fun B : Big S I M => B.P.prnt (.inr v)) e₀
            exact ((PlG.compPrnt_of_none _ _
              (show (inLP I.width r.big.P).ctrl v = none from hr)).symm.trans e.symm).trans
                (mPrnt_off hr).symm
  have he : ∀ x, H'.big.L.edge x = B₀.big.L.edge x := fun x => by
    have e : B₀.big.L.edge x = (r.big.L.edge x || H'.big.L.edge x) :=
      congrArg (fun B : Big S I M => B.L.edge x) e₀
    rw [e, h.opn x, Bool.false_or]
  have hl : ∀ p, H'.big.L.link p = mLink r B₀ B₁ p := fun p => by
    cases p with
    | name q =>
        cases hI : I.names.mem q with
        | true =>
            rw [mLink_left hI]
            have e : B₀.big.L.link (.name q) =
                ((inLL I r.big.L).link (.name q)).bind (LiG.liftL H'.big.L) :=
              congrArg (fun B : Big S I M => B.L.link (.name q)) e₀
            rw [e]
            show _ = (if I.names.mem q = true then some (Lk.name q) else none).bind
              (LiG.liftL H'.big.L)
            rw [if_pos hI]; rfl
        | false =>
            cases hK : (shiftSet I.names.bound K.names).mem q with
            | true =>
                have hle := le_of_mem_shiftSet hK
                have hy : K.names.mem (q - I.names.bound) = true := by
                  rw [mem_shiftSet, decide_eq_true hle, Bool.true_and] at hK; exact hK
                have hq : q = sh I (q - I.names.bound) := by unfold sh; omega
                rw [hq, mLink_right hy]
                have e : B₁.big.L.link (.name (q - I.names.bound)) =
                    ((inRL I a.big.L).link (.name (q - I.names.bound))).bind
                      (LiG.liftL H'.big.L) :=
                  congrArg (fun B : Big S K M => B.L.link (.name (q - I.names.bound))) e₁
                rw [e]
                show _ = (if K.names.mem (q - I.names.bound) = true then
                  some (Lk.name (sh I (q - I.names.bound))) else none).bind (LiG.liftL H'.big.L)
                rw [if_pos hy]; rfl
            | false =>
                have hm : mLink r B₀ B₁ (.name q) = none := by
                  show (if I.names.mem q = true then _ else
                    if (shiftSet I.names.bound K.names).mem q = true then _ else none) = none
                  rw [if_neg (by rw [hI]; exact fun e => nomatch e),
                    if_neg (by rw [hK]; exact fun e => nomatch e)]
                rw [hm]
                exact H'.big.L.link_name_none (show (face I K).names.mem q = false by
                  show (I.names.mem q || (shiftSet I.names.bound K.names).mem q) = false
                  rw [hI, hK]; rfl)
    | port v i =>
        cases hr : r.big.P.ctrl v with
        | some c =>
            rw [mLink_r hr]
            exact H'.big.L.link_port_none
              (by rw [← H'.big.ctrl_eq]; exact (hc v).trans (mCtrl_r hr)) i
        | none =>
            rw [mLink_off hr]
            have e : B₀.big.L.link (.port v i) =
                LiG.compLink H'.big.L (inLL I r.big.L) (.port v i) :=
              congrArg (fun B : Big S I M => B.L.link (.port v i)) e₀
            rw [e, LiG.compLink_port_of_none _ _
              (show (inLL I r.big.L).ctrl v = none from (congrFun r.big.ctrl_eq v).symm.trans hr)]
  refine BigH.ext (Big.ext (PlG.ext (funext hc) (funext hp)) (LiG.ext ?_ (funext he) (funext hl)))
  rw [← H'.big.ctrl_eq]
  exact funext hc

end Bnd

/-! ## The pushout -/

section Pushout

variable {I K : Face}

/-- **The juxtaposition, hard.** -/
def juxH (a : BigH S Face.origin I) (r : BigH S Face.origin K)
    (hdisj : ∀ v, a.big.L.supp v = true → r.big.L.supp v = true → False) :
    BigH S Face.origin (face I K) :=
  ⟨jux a.big r.big hdisj,
    PlG.hard_comp (Big.disjointP (disj_a_inL a.big r.big hdisj)) a.hard (inLH I r).hard⟩

/-- `inL r ∘ a` is the juxtaposition. -/
theorem jux_left (a : BigH S Face.origin I) (r : BigH S Face.origin K)
    (hdisj : ∀ v, a.big.L.supp v = true → r.big.L.supp v = true → False) :
    (BIGH S).Comp (inLH I r) a (juxH a r hdisj) :=
  ⟨disj_a_inL a.big r.big hdisj, rfl⟩

/-- `inR a ∘ r` is the juxtaposition. -/
theorem jux_right (a : BigH S Face.origin I) (r : BigH S Face.origin K)
    (hdisj : ∀ v, a.big.L.supp v = true → r.big.L.supp v = true → False) :
    (BIGH S).Comp (inRH K a) r (juxH a r hdisj) :=
  ⟨disj_r_inR a.big r.big hdisj, (jux_comm a.big r.big hdisj).symm⟩

/-- **A redex disjoint from an agent has the juxtaposition as pushout** in
    ´BIG_h, when the redex is open and has no idle names (the hypotheses of
    TR-580 Prop 13.3):
    $$\frac{a : \epsilon \to I \qquad r : \epsilon \to K \qquad
      |a| \cap |r| = \emptyset \qquad r\ \text{open, no idle names}}
      {(\mathrm{inL}\, r,\ \mathrm{inR}\, a)\ \text{is a pushout for}\ (a, r)}$$ -/
theorem isPushout (a : BigH S Face.origin I) (r : BigH S Face.origin K)
    (hdisj : ∀ v, a.big.L.supp v = true → r.big.L.supp v = true → False)
    (hopen : r.big.IsOpen) (hidle : r.big.NoIdleNames) :
    Example6.IsPushout (BIGH S) a r (inLH I r) (inRH K a) := by
  refine ⟨⟨juxH a r hdisj, jux_left a r hdisj, jux_right a r hdisj⟩, ?_⟩
  intro M B₀ B₁ ⟨z, hz₀, hz₁⟩
  let hb : Bnd a r B₀ B₁ := ⟨z, hz₀, hz₁, hdisj, hopen, hidle⟩
  exact ⟨hb.med, ⟨hb.med_left, hb.med_right⟩, fun H' e₀ e₁ => hb.med_unique H' e₀ e₁⟩


/-- The roots of `inR a`: site `k` of `K` lies in root `|I| + k`. -/
theorem wid_inRH (a : BigH S Face.origin I) (k : Fin K.width) :
    (inRH K a).big.P.root k = Fin.natAdd I.width k :=
  PlG.root_eq (.here rfl)

/-- `inR a` is active at every site: a site's parent is a root. -/
theorem act_inRH (a : BigH S Face.origin I) (k : Fin K.width) :
    (inRH K a).big.P.ActiveAt k := fun v c hv _ => by
  cases hv with
  | parent h => exact nomatch h
  | up h _ => exact nomatch h

end Pushout

/-! ## TR-580 Theorem 13.7, Case 2 -/

section Case2

variable (R : {J : Face} → BigH S Face.origin J → BigH S Face.origin J → Prop)
  (hR : ∀ {J : Face} {r r' : BigH S Face.origin J} (π σ : Perm), R r r' → R (r.tr π) (r'.tr σ))

/-- **A transition whose redex misses the agent is replayed by any agent**
    (TR-580 Thm 13.7, Case 2), for an open redex with no idle names (Prop
    13.3's hypotheses): the IPO is the juxtaposition followed by an iso `ι`
    (`isPushout`, `iso_of_pushout_ipo`), so `L ∘ a₁` puts the same redex
    beside `a₁`, and the residuals are `G ∘ a₀` and `G ∘ a₁`, up to `≏`,
    for `G = ι ∘ inL r'` with `r'` a fresh copy of the reactum.
    $$\frac{L \circ a_0 = D_0 \circ r_0\ \text{IPO} \qquad |a_0| \cap |r_0| =
      \emptyset \qquad r_0\ \text{open, no idle names} \qquad L \circ a_1\
      \text{defined}}{a_1 \xrightarrow{L}_\lambda G \circ a_1 \qquad
      a_0' \simeq G \circ a_0}$$ -/
theorem disjoint_match {I K₀ K : Face} {a₀ a₁ : BigH S Face.origin I} {L : BigH S I K}
    {r₀ r₀' : BigH S Face.origin K₀} {D₀ : BigH S K₀ K} {y₀ : BigH S Face.origin K}
    (hr : R r₀ r₀') (hD : (BIGHW S R hR).Active D₀) (hipo : (BIGH S).IsIPO a₀ r₀ L D₀)
    (hy : (BIGH S).Comp D₀ r₀' y₀)
    (hdisj : ∀ v, a₀.big.L.supp v = true → r₀.big.L.supp v = true → False)
    (hopen : r₀.big.IsOpen) (hidle : r₀.big.NoIdleNames)
    (hL : ∃ x, (BIGH S).Comp L a₁ x) :
    ∃ (G : BigH S I K) (a₁' : BigH S Face.origin K),
      (BIGHW S R hR).Trans a₁ L (fun j => ∃ i, (BIGHW S R hR).wid D₀ i = j) a₁' ∧
        (∃ y, (BIGHW S R hR).SuppEquiv y₀ y ∧ (BIGH S).Comp G a₀ y) ∧
          (BIGH S).Comp G a₁ a₁' := by
  -- (1) the IPO is the juxtaposition followed by an iso `ι`
  obtain ⟨ι, κ, hιL, hιD, hικ, hκι⟩ :=
    Example6.iso_of_pushout_ipo (isPushout a₀ r₀ hdisj hopen hidle) hipo
  obtain ⟨x₁, hx₁⟩ := hL
  -- (2) `L ∘ a₁` is defined, so `a₁` misses `ι` and `r₀`, both inside `L`
  have hιa₁ : ∀ v, ι.big.L.supp v = true → a₁.big.L.supp v = true → False := fun v h1 h2 =>
    WRS.disj_of_comp (W := BIGHW S R hR) hx₁ v
      (WRS.supp_of_comp_left (W := BIGHW S R hR) hιL h1) h2
  have hdisj₁ : ∀ v, a₁.big.L.supp v = true → r₀.big.L.supp v = true → False := fun v h1 h2 =>
    WRS.disj_of_comp (W := BIGHW S R hR) hx₁ v
      (WRS.supp_of_comp_right (W := BIGHW S R hR) hιL (show (inLH I r₀).big.L.supp v = true from h2)) h1
  -- (3) `D₁ = ι ∘ inR a₁`, and `(L, D₁)` is an IPO for `(a₁, r₀)`
  obtain ⟨D₁, hιD₁⟩ : ∃ D₁, (BIGH S).Comp ι (inRH K₀ a₁) D₁ :=
    WRS.comp_of_disj (W := BIGHW S R hR) fun v h1 h2 => hιa₁ v h1 h2
  have hιJ₁ : (BIGH S).Comp ι (juxH a₁ r₀ hdisj₁) x₁ :=
    PreCat.comp_assoc_right hιL hx₁ (jux_left a₁ r₀ hdisj₁)
  have hD₁r₀ : (BIGH S).Comp D₁ r₀ x₁ :=
    PreCat.comp_assoc_left (jux_right a₁ r₀ hdisj₁) hιJ₁ hιD₁
  have hipo₁ : (BIGH S).IsIPO a₁ r₀ L D₁ :=
    Example6.ipo_of_pushout (Example6.pushout_iso (isPushout a₁ r₀ hdisj₁ hopen hidle)
      hιL hιD₁ hικ hκι ⟨x₁, hx₁, hD₁r₀⟩)
  -- (4) `D₁` has the roots and the activity of `D₀`
  have hwid : ∀ i, (BIGHW S R hR).wid D₁ i = (BIGHW S R hR).wid D₀ i := fun i => by
    rw [(BIGHW S R hR).wid_comp hιD₁, (BIGHW S R hR).wid_comp hιD]
    exact congrArg ((BIGHW S R hR).wid ι) ((wid_inRH a₁ i).trans (wid_inRH a₀ i).symm)
  have hD₁ : (BIGHW S R hR).Active D₁ := fun i => by
    refine ((BIGHW S R hR).act_comp hιD₁ i).2 ⟨act_inRH a₁ i, ?_⟩
    have h0 := (((BIGHW S R hR).act_comp hιD i).1 (hD i)).2
    have e : (BIGHW S R hR).wid (inRH K₀ a₁) i = (BIGHW S R hR).wid (inRH K₀ a₀) i :=
      (wid_inRH a₁ i).trans (wid_inRH a₀ i).symm
    rw [e]
    exact h0
  -- (5) a fresh copy `r'` of the reactum, fixing `D₀` and missing `a₁`
  obtain ⟨F, hF⟩ := (BIGHW S R hR).supp_bound D₀
  obtain ⟨Nr, hNr⟩ := (BIGHW S R hR).supp_bound r₀'
  obtain ⟨Na, hNa⟩ := (BIGHW S R hR).supp_bound a₁
  obtain ⟨ρ, hρfix, hρfar⟩ :=
    SPreCat.exists_fresh ((BIGHW S R hR).supp D₀) F hF Nr Na
  have hu₀ : (BIGH S).Comp D₀ (r₀'.tr ρ) (y₀.tr ρ) := by
    have := (BIGHW S R hR).tr_comp ρ hy
    rwa [(BIGHW S R hR).tr_fix ρ D₀ hρfix] at this
  have hrule : R r₀ (r₀'.tr ρ) := by
    have := hR Perm.one ρ hr
    have e : r₀.tr Perm.one = r₀ := (BIGHW S R hR).tr_fix Perm.one r₀ (fun _ _ => rfl)
    rwa [e] at this
  have hfar : ∀ v, (r₀'.tr ρ).big.L.supp v = true → a₁.big.L.supp v = true → False := by
    intro v hv ha
    have hv' : (BIGHW S R hR).supp r₀' (ρ.g v) = true :=
      ((BIGHW S R hR).supp_tr ρ r₀' v).symm.trans hv
    have hD' : (BIGHW S R hR).supp D₀ (ρ.g v) = false := by
      cases hd : (BIGHW S R hR).supp D₀ (ρ.g v) with
      | false => rfl
      | true => exact (WRS.disj_of_comp (W := BIGHW S R hR) hy _ hd hv').elim
    have h1 := hρfar (ρ.g v) (hNr _ hv') hD'
    rw [ρ.fg] at h1
    have h2 := hNa v ha
    omega
  have hD₀r : ∀ v, (BIGHW S R hR).supp D₀ v = true → (r₀'.tr ρ).big.L.supp v = true → False :=
    fun v h1 h2 => WRS.disj_of_comp (W := BIGHW S R hR) hu₀ v h1 h2
  have hdisj₀' : ∀ v, a₀.big.L.supp v = true → (r₀'.tr ρ).big.L.supp v = true → False :=
    fun v h1 h2 => hD₀r v (WRS.supp_of_comp_right (W := BIGHW S R hR) hιD
      (show (inRH K₀ a₀).big.L.supp v = true from h1)) h2
  have hdisj₁' : ∀ v, a₁.big.L.supp v = true → (r₀'.tr ρ).big.L.supp v = true → False :=
    fun v h1 h2 => hfar v h2 h1
  have hιr : ∀ v, ι.big.L.supp v = true → (r₀'.tr ρ).big.L.supp v = true → False :=
    fun v h1 h2 => hD₀r v (WRS.supp_of_comp_left (W := BIGHW S R hR) hιD h1) h2
  -- (6) the context `G = ι ∘ inL r'`
  obtain ⟨G, hG⟩ : ∃ G, (BIGH S).Comp ι (inLH I (r₀'.tr ρ)) G :=
    WRS.comp_of_disj (W := BIGHW S R hR) fun v h1 h2 => hιr v h1 h2
  -- (7) `G ∘ a₀ = D₀ ∘ r' = ρ • y₀`
  have hιJ₀ : (BIGH S).Comp ι (juxH a₀ (r₀'.tr ρ) hdisj₀') (y₀.tr ρ) :=
    PreCat.comp_assoc_right hιD hu₀ (jux_right a₀ (r₀'.tr ρ) hdisj₀')
  have hGa₀ : (BIGH S).Comp G a₀ (y₀.tr ρ) :=
    PreCat.comp_assoc_left (jux_left a₀ (r₀'.tr ρ) hdisj₀') hιJ₀ hG
  -- (8) `a₁' = ι ∘ (a₁ ⊕ r') = D₁ ∘ r' = G ∘ a₁`
  obtain ⟨a₁', hιJ₁'⟩ : ∃ x, (BIGH S).Comp ι (juxH a₁ (r₀'.tr ρ) hdisj₁') x :=
    WRS.comp_of_disj (W := BIGHW S R hR) fun v h1 h2 => by
      rcases ((BIGHW S R hR).supp_comp (jux_left a₁ (r₀'.tr ρ) hdisj₁') v).1 h2 with h | h
      · exact hιr v h1 h
      · exact hιa₁ v h1 h
  have hD₁r : (BIGH S).Comp D₁ (r₀'.tr ρ) a₁' :=
    PreCat.comp_assoc_left (jux_right a₁ (r₀'.tr ρ) hdisj₁') hιJ₁' hιD₁
  have hGa₁ : (BIGH S).Comp G a₁ a₁' :=
    PreCat.comp_assoc_left (jux_left a₁ (r₀'.tr ρ) hdisj₁') hιJ₁' hG
  refine ⟨G, a₁', ⟨K₀, r₀, r₀'.tr ρ, D₁, a₁', hrule, hD₁, hipo₁, ?_, hD₁r,
    SPreCat.SuppEquiv.refl _⟩, ⟨y₀.tr ρ, ⟨ρ, rfl⟩, hGa₀⟩, hGa₁⟩
  funext j
  simp only [hwid]

end Case2


end Jux

end Bigraph.Concrete

