/-
  **A lean redex with an idle name breaks the transfer of bisimilarity to
  abstract bigraphs** (TR-580 Prop 12.5, Cor 12.6;
  Milner, *The space and motion of communicating agents*, [Mil08,
  Def 8.5]).

  TR-580 transfers the congruence of wide bisimilarity from concrete to
  abstract bigraphs, the classes of lean-support equivalence `≎`, under one
  constraint on the rules: every redex is lean, that is, has no idle edges.  Its
  Proposition 12.5(2) says that transitions then respect `≎`, and its
  Corollary 12.6(1) that `a ∼ b` iff `⟦a⟧ ∼ ⟦b⟧`.  Milner's book (Def 8.5)
  asks more of a redex: none of its roots or names may be idle.  This file
  shows, by a kernel-checked counterexample, that some further condition is
  needed: with a lean redex that has an idle name, `≎` does not respect
  transitions, and two lean-support equivalent agents are not bisimilar.
  So TR-580's hypothesis is too weak, and the book's is the one needed. The
  book strengthens it without comment; we have found no record of the
  insufficiency.

  The signature has two atomic controls `K` and `L`, of arity 0.  The
  rules turn a `K`-atom into an `L`-atom, each alone in region 0 under the
  outer face `⟨1, {0}⟩`, with no edges: so the name `0` is idle in every
  redex, and every redex is lean (`redex_lean`, `redex_idle_name`).  The
  agents, of face `⟨1, ∅⟩`, are `b`, a single `K`-node `0`, and `a`, the
  same with one idle edge `1` added; so `a ≎ b` (`a_leanEquiv_b`).

  * `a` reacts with the identity as label (`a_trans`): its context
    `D : ⟨1, {0}⟩ → ⟨1, ∅⟩` holds the site in root 0 and links the inner
    name `0` to the edge `1`, and `D ∘ r = a` for the `K`-redex `r`, the
    edge `1` being idle in the composite because `r` never links `0`.  The
    square `(id, D)` is an IPO for `(a, r)` (`a_ipo`): a relative bound
    `(C₀, C₁, C)` has `C₁ ∘ r = C₀ ∘ D ∘ r`, and the two sides agree on the
    link of the inner name `0` because `C ∘ C₁ = D` and `C`, a factor of the
    identity, has no edge; that is all `r` cannot cancel (`cancel`).
  * `b` has no transition labelled by the identity, at any location
    (`b_stuck`): from `id ∘ b = E ∘ r` the context `E` must link the inner
    name `0` to an edge of its own, its outer face having no names, and that
    edge is then an edge of `E ∘ r = b`, which has none.

  So Proposition 12.5(2) fails here (`a ≎ b`, `id ≎ id`, `a —id▷_{0}` and
  `b` has no `id`-transition), and so does Corollary 12.6(1): `⟦a⟧ = ⟦b⟧`,
  so `⟦a⟧ ∼ ⟦b⟧`, yet `a ≁ b` (`leanEquiv_not_bisim`).  Lean redexes alone
  do not make transitions respect `≎`; the corollary needs a further
  hypothesis on redexes, and Milner's (no idle names) excludes this
  counterexample.  That it suffices is not claimed here.
-/
import Bigraph.Concrete.BigLean

set_option autoImplicit false

namespace Bigraph.Concrete

namespace IdleNameCounter

/-! ## The signature and the faces -/

/-- The controls: `K` and `L`. -/
inductive Ctl where
  | K
  | L

/-- `K` and `L` atomic, so passive, of arity 0. -/
def sig : Sig Ctl where
  ar := fun _ => 0
  atomic := fun _ => true
  active := fun _ _ => false

/-- The name set `{0}`. -/
def N0 : NSet where
  mem := fun
    | 0 => true
    | _ + 1 => false
  bound := 1
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | _ + 1, _ => rfl
  bound_tight := .inr rfl

/-- The edge set `{1}`. -/
def E1 : NSet where
  mem := fun
    | 0 => false
    | 1 => true
    | _ + 2 => false
  bound := 2
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | 1, h => absurd h (by decide)
    | _ + 2, _ => rfl
  bound_tight := .inr rfl

/-- The outer face of a redex, `⟨1, {0}⟩`. -/
def J0 : Face := ⟨1, N0⟩

/-- The outer face of an agent, `⟨1, ∅⟩`. -/
def J1 : Face := ⟨1, NSet.empty⟩

/-! ## Generic facts for this signature -/

/-- With every arity `0`, nothing is a port:
    $$\mathrm{portB}(c, v, i) = \mathsf{false}$$ -/
theorem portB_false (c : Nat → Option Ctl) (v i : Nat) : portB sig c v i = false := by
  unfold portB
  cases c v with
  | some k => exact decide_eq_false (Nat.not_lt_zero i)
  | none => rfl

/-- With every arity `0`, no port is linked:
    $$\mathrm{link}_A(v, i) = \bot$$ -/
theorem port_none {X Y : NSet} (A : LiG sig X Y) (v i : Nat) : A.link (.port v i) = none :=
  none_of_isSome_false ((A.dom_port v i).trans (portB_false A.ctrl v i))

/-- Disjointness of link graphs from a pointwise witness:
    $$\frac{\forall v.\ |A|(v) = \mathsf{false} \vee |B|(v) = \mathsf{false}}{A \mathbin{\#} B}$$ -/
theorem lig_disjoint_of {X Y X' Y' : NSet} {A : LiG sig X Y} {B : LiG sig X' Y'}
    (h : ∀ v, A.supp v = false ∨ B.supp v = false) : A.Disjoint B :=
  fun v ⟨hA, hB⟩ => (h v).elim (fun e => nomatch e.symm.trans hA) (fun e => nomatch e.symm.trans hB)

/-! ## Atoms -/

/-- The controls of an atom: `c` at node `0`. -/
def ctrlAt (c : Ctl) : Nat → Option Ctl
  | 0 => some c
  | _ + 1 => none

/-- The place graph of an atom: the node `0`, of control `c`, in region 0. -/
def atomP (c : Ctl) : PlG sig 0 1 where
  ctrl := ctrlAt c
  prnt := fun
    | .inl s => s.elim0
    | .inr 0 => .inr 0
    | .inr (u + 1) => .inl (u + 1)
  bound := 1
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | _ + 1, _ => rfl
  bound_tight := .inr (fun h => nomatch h)
  junk := fun
    | 0, h => nomatch h
    | _ + 1, _ => rfl
  closed := fun
    | .inl s, _, _, _ => s.elim0
    | .inr 0, _, _, h => nomatch h
    | .inr (_ + 1), _, hw, _ => (hw _ rfl rfl).elim
  acyclic := ⟨fun _ => 0, fun
    | 0, _, _, h => nomatch h
    | _ + 1, _, hv, _ => (hv rfl).elim⟩
  atomic := fun
    | .inl s, _, _, _, _, _ => s.elim0
    | .inr 0, _, _, _, h, _ => nomatch h
    | .inr (_ + 1), _, _, hw, _, _ => (hw _ rfl rfl).elim

/-- The link graph of an atom with outer names `Y`: the node `0`, no edges,
    nothing linked, every name of `Y` idle. -/
def atomL (c : Ctl) (Y : NSet) : LiG sig NSet.empty Y where
  ctrl := ctrlAt c
  edge := fun _ => false
  link := fun _ => none
  bound := 1
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | _ + 1, _ => rfl
  bound_tight := .inr rfl
  node_edge := fun _ _ => rfl
  dom_name := fun _ => rfl
  dom_port := fun v i => (portB_false (ctrlAt c) v i).symm
  cod_edge := fun _ _ h => nomatch h
  cod_name := fun _ _ h => nomatch h

/-- **The atom** `c` with outer face `⟨1, Y⟩`: the node `0` in region 0. -/
def atom (c : Ctl) (Y : NSet) : Big sig Face.origin ⟨1, Y⟩ := ⟨atomP c, atomL c Y, rfl⟩

/-- **`atomP c` is right-cancellable** in `´PLG`:
    $$\frac{f \circ \mathsf{atom}_c = g \circ \mathsf{atom}_c}{f = g}$$ -/
theorem atomP_rcancel {n : Nat} (c : Ctl) {f g : PlG sig 1 n}
    (hf : (atomP c).Disjoint f) (hg : (atomP c).Disjoint g)
    (h : f.comp (atomP c) hf = g.comp (atomP c) hg) : f = g := by
  have off : ∀ k : PlG sig 1 n, (atomP c).Disjoint k → k.ctrl 0 = none := by
    intro k hk
    cases e : k.ctrl 0 with
    | none => rfl
    | some _ =>
        exact absurd ⟨(fun h => nomatch h),
          (by show k.ctrl 0 ≠ none; rw [e]; exact fun h => nomatch h)⟩ (hk 0)
  have hf0 := off f hf
  have hg0 := off g hg
  apply PlG.ext
  · funext u
    cases u with
    | zero => rw [hf0, hg0]
    | succ u => exact congrArg (fun A : PlG sig 0 n => A.ctrl (u + 1)) h
  · funext w
    cases w with
    | inl s =>
        have e : s = 0 := Fin.ext (Nat.lt_one_iff.mp s.isLt)
        subst e
        exact congrArg (fun A : PlG sig 0 n => A.prnt (.inr 0)) h
    | inr u =>
        cases u with
        | zero => rw [f.junk 0 hf0, g.junk 0 hg0]
        | succ u => exact congrArg (fun A : PlG sig 0 n => A.prnt (.inr (u + 1))) h

/-! ## The rules -/

/-- `A` is a single `c`-node `v` in one region, with no edges, under the
    face `⟨1, {0}⟩`. -/
def IsAtom {J : Face} (A : Big sig Face.origin J) (c : Ctl) (v : Nat) : Prop :=
  J = J0 ∧ (∀ u, A.L.ctrl u = if u = v then some c else none) ∧ (∀ e, A.L.edge e = false) ∧
    ∃ ρ, A.P.prnt (.inr v) = .inr ρ

/-- **The rule `K —▷ L`**, all its ground instances: the redex a `K`-atom,
    the reactum an `L`-atom, each with the idle name `0`. -/
def R {J : Face} (r r' : Big sig Face.origin J) : Prop :=
  ∃ v w, IsAtom r .K v ∧ IsAtom r' .L w

/-- An atom translated is an atom, at the renamed node:
    $$\frac{\mathrm{IsAtom}(A, c, v)}{\mathrm{IsAtom}(\pi \bullet A, c, \pi(v))}$$ -/
theorem isAtom_tr {J : Face} {A : Big sig Face.origin J} {c : Ctl} {v : Nat} (π : Perm)
    (h : IsAtom A c v) : IsAtom (A.tr π) c (π.f v) := by
  obtain ⟨hJ, hc, he, ρ, hp⟩ := h
  refine ⟨hJ, ?_, fun e => he (π.g e), ρ, ?_⟩
  · intro u
    show A.L.ctrl (π.g u) = _
    rw [hc]
    if h : u = π.f v then
      rw [if_pos h, h, π.gf, if_pos rfl]
    else
      have h' : π.g u ≠ v := fun e => h (by rw [← e, π.fg])
      rw [if_neg h, if_neg h']
  · show PlG.rename π (A.P.prnt (.inr (π.g (π.f v)))) = _
    rw [π.gf, hp]
    rfl

/-- The rules are closed under translation:
    $$\frac{R(r, r')}{R(\pi \bullet r, \sigma \bullet r')}$$ -/
theorem rule_tr {J : Face} {r r' : Big sig Face.origin J} (π σ : Perm) (h : R r r') :
    R (r.tr π) (r'.tr σ) := by
  obtain ⟨v, w, hr, hr'⟩ := h
  exact ⟨π.f v, σ.f w, isAtom_tr π hr, isAtom_tr σ hr'⟩

/-- **The wide reactive system** of the counterexample. -/
def W : WRS.{0, 0} := BIGW sig R rule_tr

/-- `atom c {0}` is an atom at the node `0`. -/
theorem isAtom_atom (c : Ctl) : IsAtom (atom c N0) c 0 :=
  ⟨rfl, fun
    | 0 => (if_pos rfl).symm
    | u + 1 => (if_neg (Nat.succ_ne_zero u)).symm,
    fun _ => rfl, 0, rfl⟩

/-- The redex: the `K`-atom with the idle name `0`. -/
def r₀ : Big sig Face.origin J0 := atom .K N0

/-- The reactum: the `L`-atom with the idle name `0`. -/
def r₀' : Big sig Face.origin J0 := atom .L N0

/-- `(r₀, r₀')` is a rule. -/
theorem rule_r₀ : R r₀ r₀' := ⟨0, 0, isAtom_atom .K, isAtom_atom .L⟩

/-- **Every redex is lean**: it has no edges at all. -/
theorem redex_lean : ∀ {J : Face} {r r' : Big sig Face.origin J}, R r r' → r.IsLean := by
  rintro J r r' ⟨_, _, ⟨_, _, he, _⟩, _⟩ e h
  exact nomatch (he e).symm.trans h

/-- **A redex has an idle name**: nothing in `r₀` is linked to the name `0`. -/
theorem redex_idle_name :
    ∃ (r r' : Big sig Face.origin ⟨1, N0⟩), R r r' ∧ ¬ r.NoIdleNames :=
  ⟨r₀, r₀', rule_r₀, fun h => let ⟨_, hp⟩ := h 0 rfl; nomatch hp⟩

/-! ## The agents -/

/-- **`b`**: the `K`-node `0` alone in region 0, of face `⟨1, ∅⟩`. -/
def b : Big sig Face.origin J1 := atom .K NSet.empty

/-- The edge `1` is fresh for `b`. -/
theorem E1_fresh : ∀ v, E1.mem v = true → b.L.supp v = false
  | 0, h => nomatch h
  | 1, _ => rfl
  | _ + 2, h => nomatch h

/-- **`a`**: `b` with the idle edge `1` added. -/
def a : Big sig Face.origin J1 := b.addE E1 E1_fresh

/-- **`a ≎ b`**: they differ by an idle edge only. -/
theorem a_leanEquiv_b : Big.LeanEquiv a b := Big.leanEquiv_addE b E1 E1_fresh

/-! ## `a` reacts -/

/-- The link graph of `D`: the inner name `0` linked to the edge `1`. -/
def DL : LiG sig N0 NSet.empty where
  ctrl := fun _ => none
  edge := E1.mem
  link := fun
    | .name 0 => some (.edge 1)
    | .name (_ + 1) => none
    | .port _ _ => none
  bound := 2
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | 1, h => absurd h (by decide)
    | _ + 2, _ => rfl
  bound_tight := .inr rfl
  node_edge := fun _ h => (h rfl).elim
  dom_name := fun
    | 0 => rfl
    | _ + 1 => rfl
  dom_port := fun _ _ => rfl
  cod_edge := fun
    | .name 0, e, h => by
        have h' : Lk.edge 1 = Lk.edge e := Option.some.inj h
        cases h'
        rfl
    | .name (_ + 1), _, h => nomatch h
    | .port _ _, _, h => nomatch h
  cod_name := fun
    | .name 0, _, h => nomatch h
    | .name (_ + 1), _, h => nomatch h
    | .port _ _, _, h => nomatch h

/-- **`a`'s redex context** `D : ⟨1, {0}⟩ → ⟨1, ∅⟩`: the site in root 0, the
    edge `1`, the inner name `0` linked to it. -/
def D : Big sig J0 J1 := ⟨PlG.id 1, DL, rfl⟩

/-- An atom under `⟨1, {0}⟩` and `D` are disjoint. -/
theorem disj_atom (c : Ctl) : (atom c N0).L.Disjoint D.L :=
  lig_disjoint_of fun
    | 0 => .inr rfl
    | _ + 1 => .inl rfl

/-- **`a = D ∘ r₀`**: the edge `1`, linked from `D`'s inner name `0`, is idle
    in the composite since `r₀` links nothing to `0`. -/
theorem a_eq : a = D.comp r₀ (disj_atom .K) := by
  refine Big.ext (A := a) (B := D.comp r₀ (disj_atom .K))
    (PlG.comp_id_left (atomP .K) (Big.disjointP (disj_atom .K))).symm ?_
  refine LiG.ext (A := a.L) (B := (D.comp r₀ (disj_atom .K)).L) ?_ rfl ?_
  · funext u
    cases u <;> rfl
  · funext p
    cases p with
    | name x => rfl
    | port v i => cases v <;> rfl

/-- `D ∘ r₀ = a`, as a composite of `W`. -/
theorem a_comp : W.Comp D r₀ a := ⟨disj_atom .K, a_eq⟩

/-- **`r₀` is right-cancellable up to the link of its idle name**: two
    contexts agreeing on `r₀` and on the link of the inner name `0` are
    equal.
    $$\frac{f \circ r_0 = g \circ r_0 \qquad \mathrm{link}_f(0) = \mathrm{link}_g(0)}{f = g}$$ -/
theorem cancel {K : Face} {f g : Big sig J0 K} {x : Big sig Face.origin K}
    (hf : W.Comp f r₀ x) (hg : W.Comp g r₀ x)
    (hl : f.L.link (.name 0) = g.L.link (.name 0)) : f = g := by
  obtain ⟨hdf, rfl⟩ := hf
  obtain ⟨hdg, e⟩ := hg
  have hP : f.P = g.P :=
    atomP_rcancel .K (Big.disjointP hdf) (Big.disjointP hdg)
      (congrArg (fun B : Big sig Face.origin K => B.P) e)
  have hc : f.L.ctrl = g.L.ctrl := by rw [← f.ctrl_eq, ← g.ctrl_eq, hP]
  refine Big.ext hP (LiG.ext hc ?_ ?_)
  · funext v
    exact congrArg (fun B : Big sig Face.origin K => B.L.edge v) e
  · funext p
    cases p with
    | name x =>
        cases x with
        | zero => exact hl
        | succ x =>
            rw [f.L.link_name_none (x := x + 1) rfl, g.L.link_name_none (x := x + 1) rfl]
    | port v i => rw [port_none f.L, port_none g.L]

/-- **`(id, D)` is an IPO for `(a, r₀)`.**  The mediator to a relative bound
    `(C₀, C₁, C)` is `C₀`: `C₀ ∘ D` and `C₁` agree on `r₀`, and both link the
    inner name `0` to the edge `1`, since `C ∘ C₁ = D` and `C` has no edge. -/
theorem a_ipo : W.IsIPO a r₀ (Big.id J1) D := by
  refine ⟨⟨a, W.id_left a, a_comp⟩, ?_⟩
  intro k
  obtain ⟨K, k₀, k₁, kh, ⟨x, hx₀, hx₁⟩, kc₀, kc₁⟩ := k
  obtain ⟨g, hg, hgr⟩ := (W.assoc r₀ D k₀ x).mp ⟨a, a_comp, hx₀⟩
  have hg0 : (Big.L g).link (.name 0) = some (.edge 1) := by
    obtain ⟨_, rfl⟩ := hg
    rfl
  have hk0 : (Big.L k₁).link (.name 0) = some (.edge 1) := by
    obtain ⟨h₁, e₁⟩ := kc₁
    obtain ⟨h₀, e₀⟩ := kc₀
    have hD : ((Big.L k₁).link (.name 0)).bind (LiG.liftL (Big.L kh)) = some (.edge 1) :=
      (congrArg (fun B : Big sig J0 J1 => B.L.link (.name 0)) e₁).symm
    have hkh : (false : Bool) = ((Big.L k₀).edge 1 || (Big.L kh).edge 1) :=
      congrArg (fun B : Big sig J1 J1 => B.L.edge 1) e₀
    rcases LiG.bind_liftL_some (Big.L kh) hD with ⟨h, _⟩ | ⟨_, _, h⟩
    · exact h
    · exact nomatch (bor_false hkh.symm).2.symm.trans ((Big.L kh).cod_edge _ 1 h)
  have e : g = k₁ := cancel hgr hx₁ (hg0.trans hk0.symm)
  subst e
  refine ⟨k₀, ⟨W.id_right k₀, hg, kc₀⟩, ?_⟩
  intro j' ⟨hj₀, _, _⟩
  exact (W.comp_fun hj₀ (W.id_right j')).symm

/-- `D`'s site lies in root 0, so the location of a reaction in `D` is `{0}`. -/
theorem loc_D : (fun (j : Fin 1) => j = 0) = fun j => ∃ i, W.wid D i = j := by
  funext j
  have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
  subst hj
  refine propext ⟨fun _ => ?_, fun _ => rfl⟩
  show ∃ i : Fin 1, (PlG.id 1 : PlG sig 1 1).root i = 0
  exact ⟨0, PlG.root_eq (.here rfl)⟩

/-- **`a` reacts in region 0**, with the identity as label:
    `a —id▷_{0} D ∘ r₀'`. -/
theorem a_trans : ∃ a', W.Trans a (Big.id _) (fun (j : Fin 1) => j = 0) a' :=
  ⟨D.comp r₀' (disj_atom .L), J0, r₀, r₀', D, D.comp r₀' (disj_atom .L), rule_r₀,
    fun i => PlG.activeAt_id 1 i, a_ipo, loc_D, ⟨disj_atom .L, rfl⟩,
    SPreCat.SuppEquiv.refl _⟩

/-! ## `b` does not -/

/-- **`b` has no transition labelled by the identity**, at any location: a
    context `E` with `E ∘ r = b` links the redex's name `0` to an edge of its
    own, an edge of `b`, which has none. -/
theorem b_stuck (loc : Fin 1 → Prop) (b' : Big sig Face.origin J1) :
    ¬ W.Trans b (Big.id _) loc b' := by
  rintro ⟨K, r, r', E, y, ⟨_, _, ⟨hK, _⟩, _⟩, _, ⟨⟨x, hx₀, hx₁⟩, _⟩, _, _, _⟩
  subst hK
  have hxb : x = b := W.comp_fun hx₀ (W.id_left b)
  subst hxb
  obtain ⟨hd, he⟩ := hx₁
  have h0 : ((Big.L E).link (.name 0)).isSome = true := (Big.L E).dom_name 0
  cases hl : (Big.L E).link (.name 0) with
  | none => rw [hl] at h0; exact nomatch h0
  | some l =>
      cases l with
      | name y => exact nomatch (Big.L E).cod_name _ y hl
      | edge e =>
          have h2 : (false : Bool) = ((Big.L r).edge e || (Big.L E).edge e) :=
            congrArg (fun B : Big sig Face.origin J1 => B.L.edge e) he
          exact nomatch (bor_false h2.symm).2.symm.trans ((Big.L E).cod_edge _ e hl)

/-! ## The counterexample -/

/-- **The counterexample**: `a ≎ b` but `a ≁ b`, so lean-support equivalent
    agents need not be bisimilar when a lean redex has an idle name; TR-580
    Cor 12.6(1) needs Milner's further condition. -/
theorem leanEquiv_not_bisim : Big.LeanEquiv a b ∧ ¬ W.Bisim a b := by
  refine ⟨a_leanEquiv_b, ?_⟩
  rintro ⟨S, ⟨_, hS⟩, hab⟩
  obtain ⟨a', ha'⟩ := a_trans
  obtain ⟨b', hb', _⟩ := hS a b (Big.id _) _ a' hab ha' ⟨b, W.id_left b⟩
  exact b_stuck _ b' hb'

end IdleNameCounter

end Bigraph.Concrete

