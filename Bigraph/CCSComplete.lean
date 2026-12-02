/-
  **Completeness of the CCS encoding** — Phase 2, step 3.

      React ccsRules (agent X p hp) b → ∃ q hq, Red p q ∧ b = agent X q hq

  The proof follows the occurrence of the rule.  An equality of abstract
  agents `⟦p⟧ = ⟪D ◦ (R ∥ id) ◦ d⟫` is a support equivalence of the leaned
  bigraphs; the rule's two nodes come back to two positions `u`, `v` of `p`.
  Every control is passive, so the active context `D` puts them at the top
  (`active_flat`); their controls make one a send and one a receive; and
  `D` links the rule's one name to one outer name, so they share a channel.

  On the process side, `p` is rearranged around `u` and `v`:
  `p ≡ (α.c₁ | β.c₂) | r`, by a bijection of positions sending `u` and `v`
  to the two prefixes.  That gives the CCS reduction to `(c₁ | c₂) | r`.

  On the bigraph side, the instantiated reactum is the instantiated redex
  with the rule's two nodes deleted and their children moved up to the
  nodes' own parent; the reduct is `p` with its two prefixes deleted in the
  same way.  The bijection survives both deletions, which is the last step.
-/
import Bigraph.CCS

namespace Bigraph.CCS

open Bigraph Bg
open Locus.CCS (Act Proc SC Red co)

/-! ## The process side: rearranging around top-level prefixes -/

theorem up_par_inl {p q : Proc} {u : Pos p} (h : up (.par p q) (.inl u) = none) :
    up p u = none := by
  have h' : (up p u).map Sum.inl = none := h
  cases hu : up p u with
  | none => rfl
  | some _ => rw [hu] at h'; cases h'

theorem up_par_inr {p q : Proc} {u : Pos q} (h : up (.par p q) (.inr u) = none) :
    up q u = none := by
  have h' : (up q u).map Sum.inr = none := h
  cases hu : up q u with
  | none => rfl
  | some _ => rw [hu] at h'; cases h'

/-- **A process split at a top-level prefix**: `p ≅ α.cont | rest`, with the
    position `u` sent to the prefix. -/
structure Split (p : Proc) (u : Pos p) where
  cont : Proc
  rest : Proc
  iso : PosIso p (.par (.pre (act p u) cont) rest)
  iso_u : iso.to u = .inl none
  sc : SC p (.par (.pre (act p u) cont) rest)

/-- Every top-level position splits its process. -/
def split : (p : Proc) → (u : Pos p) → up p u = none → Split p u
  | .nil, u, _ => u.elim
  | .pre α c, none, _ =>
      { cont := c, rest := .nil, iso := (PosIso.parNil (.pre α c)).symm, iso_u := rfl,
        sc := (SC.parNil _).symm }
  | .pre _ _, some _, h => nomatch h
  | .par p₁ p₂, .inl u, h =>
      let s := split p₁ u (up_par_inl h)
      { cont := s.cont, rest := .par s.rest p₂,
        iso := (PosIso.parCong s.iso (.refl p₂)).trans (PosIso.parAssoc _ _ _),
        iso_u := by
          show (PosIso.parAssoc _ _ _).to (.inl (s.iso.to u)) = _
          rw [s.iso_u]; rfl
        sc := .trans (.parCong s.sc (.refl _)) (.parAssoc _ _ _) }
  | .par p₁ p₂, .inr u, h =>
      let s := split p₂ u (up_par_inr h)
      { cont := s.cont, rest := .par p₁ s.rest,
        iso := (((PosIso.parCong (.refl p₁) s.iso).trans (PosIso.parAssoc _ _ _).symm).trans
          (PosIso.parCong (PosIso.parComm _ _) (.refl _))).trans (PosIso.parAssoc _ _ _),
        iso_u := by
          show (PosIso.parAssoc _ _ _).to (Sum.map (PosIso.parComm _ _).to id
            ((PosIso.parAssoc _ _ _).fro (.inr (s.iso.to u)))) = _
          rw [s.iso_u]; rfl
        sc := .trans (.trans (.trans (.parCong (.refl _) s.sc) (.symm (.parAssoc _ _ _)))
          (.parCong (.parComm _ _) (.refl _))) (.parAssoc _ _ _) }

/-- An isomorphism keeps positions at the top. -/
theorem PosIso.up_none {p q : Proc} (e : PosIso p q) {v : Pos p} (h : up p v = none) :
    up q (e.to v) = none := by
  rw [e.up_eq, h]; rfl

/-- A top-level position of `α.c | r` other than the prefix is in `r`, at
    its top. -/
theorem top_of_pre_par {α : Act} {c r : Proc} :
    ∀ (w : Pos (.par (.pre α c) r)), up _ w = none → w ≠ .inl none →
      ∃ w', w = .inr w' ∧ up r w' = none
  | .inl none, _, hne => absurd rfl hne
  | .inl (some _), h, _ => nomatch h
  | .inr w', h, _ => ⟨w', rfl, up_par_inr h⟩

/-- The position in `r` of a top-level position of `α.c | r` that is not
    the prefix. -/
def restOf {α : Act} {c r : Proc} :
    (w : Pos (.par (.pre α c) r)) → up _ w = none → w ≠ .inl none → Pos r
  | .inl none, _, hne => absurd rfl hne
  | .inl (some _), h, _ => nomatch h
  | .inr w', _, _ => w'

theorem restOf_spec {α : Act} {c r : Proc} :
    ∀ (w : Pos (.par (.pre α c) r)) (h : up _ w = none) (hne : w ≠ .inl none),
      w = .inr (restOf w h hne) ∧ up r (restOf w h hne) = none
  | .inl none, _, hne => absurd rfl hne
  | .inl (some _), h, _ => nomatch h
  | .inr _, h, _ => ⟨rfl, up_par_inr h⟩

/-- **A process split at two top-level prefixes**:
    `p ≅ (α.c₁ | β.c₂) | r`, with `u` and `v` sent to the two prefixes,
    `α` the action at `u` and `β` the action at `v`. -/
structure Split2 (p : Proc) (u v : Pos p) where
  α : Act
  β : Act
  c₁ : Proc
  c₂ : Proc
  r : Proc
  hα : act p u = α
  hβ : act p v = β
  iso : PosIso p (.par (.par (.pre α c₁) (.pre β c₂)) r)
  iso_u : iso.to u = .inl (.inl none)
  iso_v : iso.to v = .inl (.inr none)
  sc : SC p (.par (.par (.pre α c₁) (.pre β c₂)) r)

/-- Two distinct top-level positions split their process. -/
def split2 (p : Proc) (u v : Pos p) (hu : up p u = none) (hv : up p v = none) (hne : u ≠ v) :
    Split2 p u v :=
  let s := split p u hu
  have hv' : up _ (s.iso.to v) = none := s.iso.up_none hv
  have hne' : s.iso.to v ≠ .inl none := by
    intro h
    apply hne
    rw [← s.iso.left u, ← s.iso.left v, s.iso_u, h]
  let w := restOf _ hv' hne'
  have hw := restOf_spec _ hv' hne'
  let t := split s.rest w hw.2
  { α := act p u, β := act s.rest w, c₁ := s.cont, c₂ := t.cont, r := t.rest,
    hα := rfl
    hβ := by
      have := s.iso.act_eq v
      rw [hw.1] at this
      exact this.symm
    iso := s.iso.trans ((PosIso.parCong (.refl _) t.iso).trans (PosIso.parAssoc _ _ _).symm)
    iso_u := by
      show (PosIso.parAssoc _ _ _).fro (Sum.map id t.iso.to (s.iso.to u)) = _
      rw [s.iso_u]; rfl
    iso_v := by
      show (PosIso.parAssoc _ _ _).fro (Sum.map id t.iso.to (s.iso.to v)) = _
      rw [hw.1]
      show (PosIso.parAssoc _ _ _).fro (.inr (t.iso.to w)) = _
      rw [t.iso_u]; rfl
    sc := .trans s.sc (.trans (.parCong (.refl _) t.sc) (.symm (.parAssoc _ _ _))) }

/-- **The reduction the split gives**, when the two prefixes are a send
    and a receive on one channel. -/
theorem Split2.red {p : Proc} {u v : Pos p} (s : Split2 p u v) (y : Nat)
    (hu : act p u = .snd y) (hv : act p v = .rcv y) :
    Red p (.par (.par s.c₁ s.c₂) s.r) := by
  have hα : s.α = .snd y := s.hα.symm.trans hu
  have hβ : s.β = .rcv y := s.hβ.symm.trans hv
  have h := s.sc
  rw [hα, hβ] at h
  exact .struct h (.parL _ (.comm (.snd y) s.c₁ s.c₂ rfl)) (.refl _)

/-! ## The bigraph side: the reactum is the redex with the rule's nodes
deleted

`G` is the instantiated redex in context, `D ◦ (R ∥ id) ◦ d`, and `G'` the
instantiated reactum.  They share the nodes of `d` and of `D`; `G` has the
rule's two nodes besides.  `G'` is `G` with those two nodes deleted and
their children moved up to the nodes' own parent; ports keep their links. -/

section Contract

variable {a : Nat} {X' : NameSet Nat} (d : Bg sig Iface.origin ⟨2, X'⟩) {K : Iface Nat}
  (D : Bg sig (Iface.par ⟨1, NameSet.singleton a⟩ (Iface.ofNames X')) K)

/-- The rule instance `(R ∥ id) ◦ d`. -/
abbrev inst2 (R : Bg sig (Iface.ofWidth 2) ⟨1, NameSet.singleton a⟩) :
    Bg sig Iface.origin (Iface.par ⟨1, NameSet.singleton a⟩ (Iface.ofNames X')) :=
  comp (par R (id' sig (Iface.ofNames X')) (ruleITO a X')) d

/-- `G`: the instantiated redex in context. -/
abbrev Gx := comp D (inst2 d (redex a))

/-- `G'`: the instantiated reactum in context. -/
abbrev Gy := comp D (inst2 d (reactum a))

/-- A node of `G'` as a node of `G`. -/
def emb : (Gy d D).V → (Gx d D).V
  | .inl (.inl x) => .inl (.inl x)
  | .inl (.inr (.inl e)) => (e : Empty).elim
  | .inl (.inr (.inr e)) => (e : Empty).elim
  | .inr y => .inr y

/-- The rule's node `b` in `G` (`false` the send, `true` the receive). -/
def rN (b : Bool) : (Gx d D).V := .inl (.inr (.inl b))

/-- A parent in `G`, read in `G'`: the rule's nodes give way to their own
    parent, the context's site. -/
def contract : Parent (Gx d D).V K.width → Parent (Gy d D).V K.width
  | .inl (.inl (.inl x)) => .inl (.inl (.inl x))
  | .inl (.inl (.inr (.inl _))) => PlaceGraph.liftR _ (D.prnt (.inl ⟨0, Nat.one_pos⟩))
  | .inl (.inl (.inr (.inr e))) => (e : Empty).elim
  | .inl (.inr y) => .inl (.inr y)
  | .inr k => .inr k

/-- **Parents in `G'` are parents in `G`, contracted.** -/
theorem prnt_contract (w : (Gy d D).V) :
    (Gy d D).prnt (.inr w) = contract d D ((Gx d D).prnt (.inr (emb d D w))) := by
  rcases w with (x | e | e) | y
  · dsimp only [Gx, Gy, inst2, comp, Bg.toPlace, PlaceGraph.compPrnt, emb]
    cases hx : d.prnt (.inr x) with
    | inl x' => rfl
    | inr k =>
        rcases k with ⟨_ | _ | k, hk⟩
        · rfl
        · rfl
        · exact absurd hk (Nat.not_lt.mpr (Nat.le_add_left 2 k))
  · exact e.elim
  · exact e.elim
  · dsimp only [Gx, Gy, inst2, comp, Bg.toPlace, PlaceGraph.compPrnt, emb]
    cases D.prnt (.inr y) <;> rfl

/-- The rule's nodes sit where the context's site is. -/
theorem prnt_rN (b : Bool) :
    (Gx d D).prnt (.inr (rN d D b)) = PlaceGraph.liftR _ (D.prnt (.inl ⟨0, Nat.one_pos⟩)) := by
  cases b <;> rfl

/-- `emb` keeps controls. -/
theorem ctrl_emb (w : (Gy d D).V) : (Gx d D).ctrl (emb d D w) = (Gy d D).ctrl w := by
  rcases w with (x | e | e) | y
  · rfl
  · exact e.elim
  · exact e.elim
  · rfl

/-- **Ports keep their links**: a port of `G'` links where the same port
    of `G` does.  (Every arity of `sig` is 1, so a port index of one is a
    port index of the other.) -/
theorem link_emb (w : (Gy d D).V) (i : Fin 1) :
    (Gy d D).link (.inr ⟨w, i⟩) = (Gx d D).link (.inr ⟨emb d D w, i⟩) := by
  rcases w with (x | e | e) | y
  · dsimp only [Gx, Gy, inst2, comp, LinkGraph.comp, Bg.toLink, portElim, emb]
    cases d.link (.inr ⟨x, i⟩) <;> rfl
  · exact e.elim
  · exact e.elim
  · rfl

/-- The rule's two nodes link to the same place: the context's image of
    the rule's one name. -/
theorem link_rN (i j : Fin 1) :
    (Gx d D).link (.inr ⟨rN d D false, i⟩) = (Gx d D).link (.inr ⟨rN d D true, j⟩) := rfl

/-- A parent that is not one of the rule's nodes, read in `G'`. -/
theorem contract_emb (w : (Gy d D).V) : contract d D (.inl (emb d D w)) = .inl w := by
  rcases w with (x | e | e) | y
  · rfl
  · exact e.elim
  · exact e.elim
  · rfl

/-- A node of `G` that is not one of the rule's, as a node of `G'`. -/
def shrink : (w : (Gx d D).V) → (∀ b, w ≠ rN d D b) → (Gy d D).V
  | .inl (.inl x), _ => .inl (.inl x)
  | .inl (.inr (.inl b)), h => absurd rfl (h b)
  | .inl (.inr (.inr e)), _ => (e : Empty).elim
  | .inr y, _ => .inr y

theorem emb_shrink : ∀ (w : (Gx d D).V) (h : ∀ b, w ≠ rN d D b), emb d D (shrink d D w h) = w
  | .inl (.inl _), _ => rfl
  | .inl (.inr (.inl b)), h => absurd rfl (h b)
  | .inl (.inr (.inr e)), _ => (e : Empty).elim
  | .inr _, _ => rfl

theorem emb_ne_rN (w : (Gy d D).V) (b : Bool) : emb d D w ≠ rN d D b := by
  rcases w with (x | e | e) | y
  · intro h; cases h
  · exact e.elim
  · exact e.elim
  · intro h; cases h

theorem shrink_emb (w : (Gy d D).V) (h : ∀ b, emb d D w ≠ rN d D b) :
    shrink d D (emb d D w) h = w := by
  rcases w with (x | e | e) | y
  · rfl
  · exact e.elim
  · exact e.elim
  · rfl

end Contract

/-! ## The process side of the contraction -/

section Grow

variable {α β : Act} {c₁ c₂ r : Proc}

/-- The redex-shaped process and its reduct. -/
abbrev PP (α β : Act) (c₁ c₂ r : Proc) : Proc := .par (.par (.pre α c₁) (.pre β c₂)) r
abbrev QQ (c₁ c₂ r : Proc) : Proc := .par (.par c₁ c₂) r

/-- A position of the reduct, as a position of the redex-shaped process. -/
def grow : Pos (QQ c₁ c₂ r) → Pos (PP α β c₁ c₂ r)
  | .inl (.inl x) => .inl (.inl (some x))
  | .inl (.inr x) => .inl (.inr (some x))
  | .inr x => .inr x

/-- A position of the redex-shaped process other than the two prefixes, as
    a position of the reduct. -/
def ungrow : (g : Pos (PP α β c₁ c₂ r)) → g ≠ .inl (.inl none) → g ≠ .inl (.inr none) →
    Pos (QQ c₁ c₂ r)
  | .inl (.inl none), h, _ => absurd rfl h
  | .inl (.inl (some x)), _, _ => .inl (.inl x)
  | .inl (.inr none), _, h => absurd rfl h
  | .inl (.inr (some x)), _, _ => .inl (.inr x)
  | .inr x, _, _ => .inr x

theorem grow_ne_left (x : Pos (QQ c₁ c₂ r)) : grow (α := α) (β := β) x ≠ .inl (.inl none) := by
  rcases x with (x | x) | x <;> intro h <;> cases h

theorem grow_ne_right (x : Pos (QQ c₁ c₂ r)) : grow (α := α) (β := β) x ≠ .inl (.inr none) := by
  rcases x with (x | x) | x <;> intro h <;> cases h

theorem ungrow_grow (x : Pos (QQ c₁ c₂ r)) (h₁ h₂) :
    ungrow (grow (α := α) (β := β) x) h₁ h₂ = x := by
  rcases x with (x | x) | x <;> rfl

theorem grow_ungrow : ∀ (g : Pos (PP α β c₁ c₂ r)) (h₁ h₂), grow (ungrow g h₁ h₂) = g
  | .inl (.inl none), h, _ => absurd rfl h
  | .inl (.inl (some _)), _, _ => rfl
  | .inl (.inr none), _, h => absurd rfl h
  | .inl (.inr (some _)), _, _ => rfl
  | .inr _, _, _ => rfl

theorem act_grow (x : Pos (QQ c₁ c₂ r)) : act (PP α β c₁ c₂ r) (grow x) = act (QQ c₁ c₂ r) x := by
  rcases x with (x | x) | x <;> rfl

/-- **Parents in the reduct are parents in the redex-shaped process with
    the two prefixes contracted.** -/
theorem up_grow (x : Pos (QQ c₁ c₂ r)) :
    (up (PP α β c₁ c₂ r) (grow x) = some (.inl (.inl none)) ∧ up (QQ c₁ c₂ r) x = none) ∨
    (up (PP α β c₁ c₂ r) (grow x) = some (.inl (.inr none)) ∧ up (QQ c₁ c₂ r) x = none) ∨
    (up (PP α β c₁ c₂ r) (grow x) = none ∧ up (QQ c₁ c₂ r) x = none) ∨
    (∃ x', up (PP α β c₁ c₂ r) (grow x) = some (grow x') ∧ up (QQ c₁ c₂ r) x = some x') := by
  rcases x with (x | x) | x
  · cases h : up c₁ x with
    | none =>
        left
        refine ⟨?_, ?_⟩
        · show (((some (up c₁ x)).map Sum.inl).map Sum.inl) = _; rw [h]; rfl
        · show ((up c₁ x).map Sum.inl).map Sum.inl = _; rw [h]; rfl
    | some x' =>
        right; right; right
        refine ⟨.inl (.inl x'), ?_, ?_⟩
        · show (((some (up c₁ x)).map Sum.inl).map Sum.inl) = _; rw [h]; rfl
        · show ((up c₁ x).map Sum.inl).map Sum.inl = _; rw [h]; rfl
  · cases h : up c₂ x with
    | none =>
        right; left
        refine ⟨?_, ?_⟩
        · show (((some (up c₂ x)).map Sum.inr).map Sum.inl) = _; rw [h]; rfl
        · show ((up c₂ x).map Sum.inr).map Sum.inl = _; rw [h]; rfl
    | some x' =>
        right; right; right
        refine ⟨.inl (.inr x'), ?_, ?_⟩
        · show (((some (up c₂ x)).map Sum.inr).map Sum.inl) = _; rw [h]; rfl
        · show ((up c₂ x).map Sum.inr).map Sum.inl = _; rw [h]; rfl
  · cases h : up r x with
    | none =>
        right; right; left
        refine ⟨?_, ?_⟩
        · show (up r x).map Sum.inr = _; rw [h]; rfl
        · show (up r x).map Sum.inr = _; rw [h]; rfl
    | some x' =>
        right; right; right
        refine ⟨.inr x', ?_, ?_⟩
        · show (up r x).map Sum.inr = _; rw [h]; rfl
        · show (up r x).map Sum.inr = _; rw [h]; rfl

end Grow

/-! ## What the equivalence of the redex says -/

section Phi

variable {X : NameSet Nat} {p : Proc} {hp : NamesIn X p} {a : Nat} {X' : NameSet Nat}
  {d : Bg sig Iface.origin ⟨2, X'⟩} {K : Iface Nat}
  {D : Bg sig (Iface.par ⟨1, NameSet.singleton a⟩ (Iface.ofNames X')) K}
  {ι : IfaceIso (Iface.origin : Iface Nat) Iface.origin} {κ : IfaceIso ⟨1, X⟩ K}
  (φ : SupportEquivI ι κ (enc X p hp).lean (Gx d D).lean)

theorem φ_ctrl (x : Pos p) : (Gx d D).ctrl (φ.nodeTo x) = ctlOf (act p x) := φ.ctrl_eq x

theorem φ_prnt (x : Pos p) :
    (Gx d D).prnt (.inr (φ.nodeTo x))
      = mapParentI κ φ.nodeTo (encPrnt p (.inr x)) := φ.prnt_eq (.inr x)

theorem φ_link (x : Pos p) (j : Fin 1) :
    (Gx d D).link (.inr ⟨φ.nodeTo x, j⟩)
      = .inr (κ.nameTo ⟨chan (act p x), hp _ (chan_mem p x)⟩) := by
  have hs : SamePointI ι φ.nodeTo (.inr ⟨x, ⟨0, Nat.one_pos⟩⟩)
      (.inr ⟨φ.nodeTo x, j⟩) :=
    SamePointI.port (ι := ι) (f := φ.nodeTo) x (φ.nodeTo x) rfl
      ⟨0, Nat.one_pos⟩ j (Nat.lt_one_iff.mp j.isLt).symm
  have h := φ.link_eq _ _ hs
  rw [lean_link_of_inr (enc X p hp) (y := ⟨chan (act p x), hp _ (chan_mem p x)⟩) rfl] at h
  have h' := (Gx d D).lean_link_val (.inr ⟨φ.nodeTo x, j⟩)
  rw [h] at h'
  exact h'.symm

include φ in
/-- The context's site sits in the region the encoding's region maps to. -/
theorem site_root (hD : D.Active) :
    D.prnt (.inl ⟨0, Nat.one_pos⟩) = .inr (κ.siteTo ⟨0, Nat.one_pos⟩) := by
  obtain ⟨k, hk⟩ := active_flat D hD ⟨0, Nat.one_pos⟩
  have h := φ_prnt φ (φ.nodeFrom (rN d D false))
  rw [show φ.nodeTo (φ.nodeFrom (rN d D false)) = rN d D false from φ.node_right _,
    prnt_rN, hk] at h
  rw [hk]
  cases hu : encPrnt p (.inr (φ.nodeFrom (rN d D false))) with
  | inl w => rw [hu] at h; cases h
  | inr r =>
      rw [hu] at h
      have hr : r = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt)
      subst hr
      have h' : (Sum.inr k : Parent (Gx d D).V K.width)
          = .inr (κ.siteTo ⟨0, Nat.one_pos⟩) := h
      exact congrArg Sum.inr (Sum.inr.inj h')

/-- **The rule's nodes come from top-level prefixes.** -/
theorem top_of_rN (hD : D.Active) (x : Pos p) (b : Bool) (hx : φ.nodeTo x = rN d D b) :
    up p x = none := by
  have h := φ_prnt φ x
  rw [hx, prnt_rN, site_root φ hD] at h
  cases hu : up p x with
  | none => rfl
  | some w =>
      have : encPrnt p (.inr x) = .inl w := by simp only [encPrnt, hu]
      rw [this] at h
      cases h

end Phi

/-! ## The reduct's equivalence -/

section Reduct

variable {X : NameSet Nat} {p : Proc} {hp : NamesIn X p} {a : Nat} {X' : NameSet Nat}
  {d : Bg sig Iface.origin ⟨2, X'⟩} {K : Iface Nat}
  {D : Bg sig (Iface.par ⟨1, NameSet.singleton a⟩ (Iface.ofNames X')) K}
  {ι : IfaceIso (Iface.origin : Iface Nat) Iface.origin} {κ : IfaceIso ⟨1, X⟩ K}
  (φ : SupportEquivI ι κ (enc X p hp).lean (Gx d D).lean)
  {u v : Pos p} (sp : Split2 p u v)

/-- The redex-shaped process's positions, carried into `G`. -/
def Φ (g : Pos (PP sp.α sp.β sp.c₁ sp.c₂ sp.r)) : (Gx d D).V := φ.nodeTo (sp.iso.fro g)

theorem Φ_left (hu : φ.nodeTo u = rN d D false) : Φ φ sp (.inl (.inl none)) = rN d D false := by
  unfold Φ
  rw [← sp.iso_u, sp.iso.left]
  exact hu

theorem Φ_right (hv : φ.nodeTo v = rN d D true) : Φ φ sp (.inl (.inr none)) = rN d D true := by
  unfold Φ
  rw [← sp.iso_v, sp.iso.left]
  exact hv

theorem Φ_nonR (hu : φ.nodeTo u = rN d D false) (hv : φ.nodeTo v = rN d D true)
    (g : Pos (PP sp.α sp.β sp.c₁ sp.c₂ sp.r)) (h₁ : g ≠ .inl (.inl none))
    (h₂ : g ≠ .inl (.inr none)) (b : Bool) : Φ φ sp g ≠ rN d D b := by
  intro h
  have back : ∀ {x : Pos p}, φ.nodeTo (sp.iso.fro g) = φ.nodeTo x → sp.iso.fro g = x :=
    fun {x} e => ((φ.node_left _).symm.trans (congrArg φ.nodeFrom e)).trans (φ.node_left x)
  cases b with
  | false =>
      exact h₁ (((sp.iso.right g).symm.trans (congrArg sp.iso.to (back (h.trans hu.symm)))).trans
        sp.iso_u)
  | true =>
      exact h₂ (((sp.iso.right g).symm.trans (congrArg sp.iso.to (back (h.trans hv.symm)))).trans
        sp.iso_v)

theorem Φ_ctrl (g : Pos (PP sp.α sp.β sp.c₁ sp.c₂ sp.r)) :
    (Gx d D).ctrl (Φ φ sp g) = ctlOf (act _ g) := by
  unfold Φ
  rw [φ_ctrl φ, ← sp.iso.act_eq, sp.iso.right]

theorem up_fro (g : Pos (PP sp.α sp.β sp.c₁ sp.c₂ sp.r)) :
    up p (sp.iso.fro g) = (up _ g).map sp.iso.fro := sp.iso.symm.up_eq g

theorem Φ_prnt_none {g : Pos (PP sp.α sp.β sp.c₁ sp.c₂ sp.r)} (h : up _ g = none) :
    (Gx d D).prnt (.inr (Φ φ sp g))
      = .inr (κ.siteTo ⟨0, Nat.one_pos⟩) := by
  unfold Φ
  rw [φ_prnt φ]
  have : encPrnt p (.inr (sp.iso.fro g)) = .inr ⟨0, Nat.one_pos⟩ := by
    simp only [encPrnt, up_fro sp, h, Option.map_none]; rfl
  rw [this]
  rfl

theorem Φ_prnt_some {g g' : Pos (PP sp.α sp.β sp.c₁ sp.c₂ sp.r)} (h : up _ g = some g') :
    (Gx d D).prnt (.inr (Φ φ sp g)) = .inl (Φ φ sp g') := by
  unfold Φ
  rw [φ_prnt φ]
  have : encPrnt p (.inr (sp.iso.fro g)) = .inl (sp.iso.fro g') := by
    simp only [encPrnt, up_fro sp, h, Option.map_some]
  rw [this]
  rfl

theorem Φ_link (hP : NamesIn X (PP sp.α sp.β sp.c₁ sp.c₂ sp.r))
    (g : Pos (PP sp.α sp.β sp.c₁ sp.c₂ sp.r)) (j : Fin 1) :
    (Gx d D).link (.inr ⟨Φ φ sp g, j⟩) = .inr (κ.nameTo ⟨chan (act _ g), hP _ (chan_mem _ g)⟩) := by
  unfold Φ
  rw [φ_link φ (sp.iso.fro g) j]
  exact congrArg (fun z => Sum.inr (κ.nameTo z))
    (Subtype.ext (by show chan (act p (sp.iso.fro g)) = _; rw [← sp.iso.act_eq, sp.iso.right]))

theorem shrink_congr {w w' : (Gx d D).V} (h : w = w') (hw : ∀ b, w ≠ rN d D b)
    (hw' : ∀ b, w' ≠ rN d D b) : shrink d D w hw = shrink d D w' hw' := by
  subst h; rfl

theorem ungrow_congr {α β : Act} {c₁ c₂ r : Proc} {g g' : Pos (PP α β c₁ c₂ r)} (h : g = g')
    (h₁ : g ≠ .inl (.inl none)) (h₂ : g ≠ .inl (.inr none))
    (h₁' : g' ≠ .inl (.inl none)) (h₂' : g' ≠ .inl (.inr none)) :
    ungrow g h₁ h₂ = ungrow g' h₁' h₂' := by
  subst h; rfl

theorem back_left (hu : φ.nodeTo u = rN d D false) (w : (Gy d D).V) :
    sp.iso.to (φ.nodeFrom (emb d D w)) ≠ .inl (.inl none) := by
  intro h
  have e : φ.nodeFrom (emb d D w) = u :=
    ((sp.iso.left _).symm.trans (congrArg sp.iso.fro h)).trans
      ((congrArg sp.iso.fro sp.iso_u).symm.trans (sp.iso.left u))
  exact emb_ne_rN d D w false ((φ.node_right _).symm.trans ((congrArg φ.nodeTo e).trans hu))

theorem back_right (hv : φ.nodeTo v = rN d D true) (w : (Gy d D).V) :
    sp.iso.to (φ.nodeFrom (emb d D w)) ≠ .inl (.inr none) := by
  intro h
  have e : φ.nodeFrom (emb d D w) = v :=
    ((sp.iso.left _).symm.trans (congrArg sp.iso.fro h)).trans
      ((congrArg sp.iso.fro sp.iso_v).symm.trans (sp.iso.left v))
  exact emb_ne_rN d D w true ((φ.node_right _).symm.trans ((congrArg φ.nodeTo e).trans hv))

include φ in
/-- `G'` has no used edge: a used edge of `G'` would be one of `G`, and the
    encoding has none. -/
theorem no_used_Gy (e : (Gy d D).Used) : False := by
  obtain ⟨e, pt, hpt⟩ := e
  rcases pt with x | ⟨w, i⟩
  · exact absurd x.property List.not_mem_nil
  · have hpt' := (link_emb d D w i).symm.trans hpt
    exact (φ.edgeFrom ⟨e, _, hpt'⟩).val.elim

/-- **The reduct's equivalence**, built from the redex's. -/
def reductEquiv (hD : D.Active) (hu : φ.nodeTo u = rN d D false)
    (hv : φ.nodeTo v = rN d D true) (hP : NamesIn X (PP sp.α sp.β sp.c₁ sp.c₂ sp.r))
    (hQ : NamesIn X (QQ sp.c₁ sp.c₂ sp.r)) :
    SupportEquivI ι κ (enc X (QQ sp.c₁ sp.c₂ sp.r) hQ).lean (Gy d D).lean where
  nodeTo := fun x =>
    shrink d D (Φ φ sp (grow x)) (Φ_nonR φ sp hu hv _ (grow_ne_left x) (grow_ne_right x))
  nodeFrom := fun w =>
    ungrow (sp.iso.to (φ.nodeFrom (emb d D w))) (back_left φ sp hu w) (back_right φ sp hv w)
  edgeTo := fun e => e.val.elim
  edgeFrom := fun e => (no_used_Gy φ e).elim
  node_left := fun x =>
    (ungrow_congr (by
        rw [emb_shrink]; unfold Φ
        exact (congrArg sp.iso.to (φ.node_left _)).trans (sp.iso.right _)) _ _
      (grow_ne_left x) (grow_ne_right x)).trans (ungrow_grow x _ _)
  node_right := fun w =>
    (shrink_congr (by
        rw [grow_ungrow]; unfold Φ
        exact (congrArg φ.nodeTo (sp.iso.left _)).trans (φ.node_right _)) _
      (fun b => emb_ne_rN d D w b)).trans (shrink_emb d D w _)
  edge_left := fun e => e.val.elim
  edge_right := fun e => (no_used_Gy φ e).elim
  ctrl_eq := fun x => by
    show (Gy d D).ctrl _ = ctlOf (act _ x)
    rw [← ctrl_emb, emb_shrink, Φ_ctrl]
    exact congrArg ctlOf (act_grow (α := sp.α) (β := sp.β) x)
  prnt_eq := by
    intro w
    rcases w with s | x
    · exact s.elim0
    · show (Gy d D).prnt (.inr (shrink d D (Φ φ sp (grow x)) _))
        = mapParentI κ _ (encPrnt (QQ sp.c₁ sp.c₂ sp.r) (.inr x))
      rw [prnt_contract, emb_shrink]
      rcases up_grow (α := sp.α) (β := sp.β) x with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨x', h1, h2⟩
      · rw [Φ_prnt_some φ sp h1, Φ_left φ sp hu]
        have e : encPrnt (QQ sp.c₁ sp.c₂ sp.r) (.inr x) = .inr ⟨0, Nat.one_pos⟩ := by
          simp only [encPrnt, h2]; rfl
        rw [e]
        show PlaceGraph.liftR _ (D.prnt (.inl ⟨0, Nat.one_pos⟩)) = _
        rw [site_root φ hD]; rfl
      · rw [Φ_prnt_some φ sp h1, Φ_right φ sp hv]
        have e : encPrnt (QQ sp.c₁ sp.c₂ sp.r) (.inr x) = .inr ⟨0, Nat.one_pos⟩ := by
          simp only [encPrnt, h2]; rfl
        rw [e]
        show PlaceGraph.liftR _ (D.prnt (.inl ⟨0, Nat.one_pos⟩)) = _
        rw [site_root φ hD]; rfl
      · rw [Φ_prnt_none φ sp h1]
        have e : encPrnt (QQ sp.c₁ sp.c₂ sp.r) (.inr x) = .inr ⟨0, Nat.one_pos⟩ := by
          simp only [encPrnt, h2]; rfl
        rw [e]; rfl
      · rw [Φ_prnt_some φ sp h1]
        have e : encPrnt (QQ sp.c₁ sp.c₂ sp.r) (.inr x) = .inl x' := by
          simp only [encPrnt, h2]
        rw [e]
        exact (congrArg (fun z => contract d D (.inl z)) (emb_shrink d D _ _).symm).trans
          (contract_emb d D _)
  link_eq := by
    intro pt pt' h
    cases h with
    | name x _ _ => exact absurd x.property List.not_mem_nil
    | port x w hxw i j _ =>
        subst hxw
        rw [lean_link_of_inr (enc X (QQ sp.c₁ sp.c₂ sp.r) hQ)
          (y := ⟨chan (act _ x), hQ _ (chan_mem _ x)⟩) rfl]
        refine lean_link_of_inr (Gy d D) ((link_emb d D _ j).trans ?_)
        rw [emb_shrink]
        refine (Φ_link φ sp hP (grow x) j).trans ?_
        exact congrArg (fun z => Sum.inr (κ.nameTo z)) (Subtype.ext (congrArg chan (act_grow x)))

end Reduct

/-! ## Completeness -/

theorem eq_snd {α : Act} (h : ctlOf α = .snd) : α = .snd (chan α) := by
  cases α with
  | snd _ => rfl
  | rcv _ => cases h

theorem eq_rcv {α : Act} (h : ctlOf α = .rcv) : α = .rcv (chan α) := by
  cases α with
  | snd _ => cases h
  | rcv _ => rfl

/-- **Completeness: every reaction of an encoded process is an encoded
    CCS reduction.** -/
theorem react_complete {X : NameSet Nat} {p : Proc} (hp : NamesIn X p) {b : Abstract sig Nat}
    (h : React ccsRules (agent X p hp) b) :
    ∃ q, ∃ hq : NamesIn X q, Red p q ∧ b = agent X q hq := by
  obtain ⟨ρ, K, D, ⟨P, X', d, hd, ⟨a, rfl⟩, rfl⟩, hD, ha, hb⟩ := h
  have hl : LeanSetEquiv ⟨_, _, enc X p hp⟩ ⟨_, _, Gx d D⟩ := Quotient.exact ha
  cases hl with
  | mk hI hJ e =>
      obtain ⟨φ₀⟩ := e
      have φ : SupportEquivI (IfaceIso.ofMem (I := (Iface.origin : Iface Nat))
          (J := Iface.origin) hI.1 hI.2) (IfaceIso.ofMem (I := ⟨1, X⟩) (J := K) hJ.1 hJ.2)
          (enc X p hp).lean (Gx d D).lean := φ₀
      obtain ⟨u, hu⟩ : ∃ u : Pos p, φ.nodeTo u = rN d D false := ⟨_, φ.node_right _⟩
      obtain ⟨v, hv⟩ : ∃ v : Pos p, φ.nodeTo v = rN d D true := ⟨_, φ.node_right _⟩
      have hne : u ≠ v := fun h => by subst h; rw [hu] at hv; cases hv
      have cu : ctlOf (act p u) = .snd := (φ_ctrl φ u).symm.trans (by rw [hu]; rfl)
      have cv : ctlOf (act p v) = .rcv := (φ_ctrl φ v).symm.trans (by rw [hv]; rfl)
      have ch : chan (act p u) = chan (act p v) := by
        have h1 := φ_link φ u ⟨0, Nat.one_pos⟩
        have h2 := φ_link φ v ⟨0, Nat.one_pos⟩
        rw [hu] at h1
        rw [hv] at h2
        have h3 := Sum.inr.inj (h1.symm.trans ((link_rN d D _ _).trans h2))
        have h4 := congrArg (IfaceIso.ofMem hJ.1 hJ.2).nameFrom h3
        rw [(IfaceIso.ofMem hJ.1 hJ.2).name_left, (IfaceIso.ofMem hJ.1 hJ.2).name_left] at h4
        exact congrArg Subtype.val h4
      let sp := split2 p u v (top_of_rN φ hD u false hu) (top_of_rN φ hD v true hv) hne
      have hred : Red p (QQ sp.c₁ sp.c₂ sp.r) :=
        sp.red (chan (act p u)) (eq_snd cu) (by rw [ch]; exact eq_rcv cv)
      have hQ := red_names hred hp
      have hP : NamesIn X (PP sp.α sp.β sp.c₁ sp.c₂ sp.r) := hp.of_sc sp.sc
      refine ⟨_, hQ, hred, ?_⟩
      rw [hb]
      refine (Abstract.mk_comp_right D (Abstract.mk_comp_right _ (inst_id d hd))).trans ?_
      exact (Quotient.sound (SetEquiv.mk hI hJ ⟨reductEquiv φ sp hD hu hv hP hQ⟩)).symm


/-- **The encoding agrees with CCS**: an encoded process reacts exactly as
    it reduces, up to structural congruence of the result. -/
theorem react_iff {X : NameSet Nat} {p : Proc} (hp : NamesIn X p) (b : Abstract sig Nat) :
    React ccsRules (agent X p hp) b ↔ ∃ q, ∃ hq : NamesIn X q, Red p q ∧ b = agent X q hq :=
  ⟨react_complete hp, fun ⟨_, _, hr, hb⟩ => by rw [hb]; exact red_sound hr hp⟩

/-- Some node sits inside another. -/
def Nested {I J : Iface Nat} (G : Bg sig I J) : Prop :=
  ∃ v w, G.prnt (.inr v) = .inl w

theorem Nested.of_equiv {I J I' J' : Iface Nat} {ι : IfaceIso I I'} {κ : IfaceIso J J'}
    {G : Bg sig I J} {H : Bg sig I' J'} (e : SupportEquivI ι κ G H) (h : Nested H) :
    Nested G := by
  obtain ⟨v, w, hv⟩ := h
  refine ⟨e.nodeFrom v, ?_⟩
  have hp := e.prnt_eq (.inr (e.nodeFrom v))
  have hl : H.prnt (mapPlaceI ι e.nodeTo (.inr (e.nodeFrom v))) = H.prnt (.inr v) := by
    show H.prnt (.inr (e.nodeTo (e.nodeFrom v))) = _
    rw [e.node_right]
  rw [hl, hv] at hp
  cases hg : G.prnt (.inr (e.nodeFrom v)) with
  | inl u => exact ⟨u, rfl⟩
  | inr r => rw [hg] at hp; cases hp

/-- **Equal agents agree on `Nested`.** -/
theorem Nested.of_mk_eq {J J' : Iface Nat} {G : Bg sig Iface.origin J}
    {H : Bg sig Iface.origin J'} (h : Abstract.mk G = Abstract.mk H) (hH : Nested H) :
    Nested G := by
  have h' : LeanSetEquiv ⟨_, _, G⟩ ⟨_, _, H⟩ := Quotient.exact h
  cases h' with
  | mk hI hJ e =>
      obtain ⟨e⟩ := e
      exact Nested.of_equiv (G := G.lean) (H := H.lean) e hH

end Bigraph.CCS

/-! ## Axiom bounds -/

