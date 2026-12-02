/-
  **The scope rule as TR-580 states it is not preserved by composition**
  (TR-580 Def 11.3; Jensen's dissertation [Jen06, Def 4.20]).

  TR-580 Def 11.3 asserts, as an easy check, that composition and
  identities of binding bigraphs respect the scope rule.  Composition does
  not, by a kernel-checked counterexample.

  The signature has two controls of arity 1: `K`, non-atomic, whose port
  binds inward, and `M`, atomic, whose port is free.

  * `G : ε → ⟨1, {0}⟩`, the name `0` global, is a `K`-node `0` alone in
    root 0, its binding port linked to the outer name `0`.  The binder has
    no peer, so `G` obeys the scope rule (`scope_G`).
  * `C : ⟨1, {0}⟩ → ⟨1, ∅⟩` has the site and an `M`-node `1` in root 0, and
    one edge `2` linking the inner name `0` and the port of `1`.  `C` has no
    binder at all, so it obeys the scope rule (`scope_C`).
  * In `C ∘ G` the binding port of `0` and the port of `1` share the edge
    `2`, and the node `1` is not inside the node `0`: the scope rule fails
    (`not_scope_comp`).

  The repair of `Binding.lean`, `PortsClosed` (a binding port's link is an
  edge), excludes `G` (`G_not_portsClosed`) and not `C` (`C_portsClosed`);
  with it, composition does preserve the scope rule (`BindingCat.lean`,
  `scopeRule_comp`).

  **Related, not the same.** Milner's *Corrections and Commentary* ([Mil09c],
  Commentary 1 and Corrections 5–6) withdraws his
  book's scope discipline (Def 11.19) for names with several locations and
  re-proves that composition preserves the corrected one. It says the
  earlier discipline, with each name at most at one location, works. This
  countermodel is against that earlier rule (TR-580 Def 11.3, Jensen Def
  4.20). We have found no record of it.
-/
import Bigraph.Concrete.Binding

set_option autoImplicit false

namespace Bigraph.Concrete

namespace ScopeRuleCounter

/-! ## The signature and the interfaces -/

/-- The controls: `K`, whose port binds, and `M`, whose port is free. -/
inductive Ctl where
  | K
  | M

/-- Both of arity 1; `K` non-atomic (and active), `M` atomic. -/
def sig : Sig Ctl where
  ar := fun _ => 1
  atomic := fun
    | .K => false
    | .M => true
  active := fun _ _ => true

/-- The binding signature: `K`'s port binds inward, `M`'s is free. -/
def bsig : Bg.BindSig sig where
  inward := fun
    | .K, _ => true
    | .M, _ => false
  outward := fun _ _ => false
  exclusive := fun _ _ _ => rfl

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

/-- The middle interface `⟨1, {0}⟩`, the name `0` global. -/
def Jm : BFace := BFace.global ⟨1, N0⟩

/-- The outer interface `⟨1, ∅⟩`. -/
def Ko : BFace := BFace.global ⟨1, NSet.empty⟩

/-- Below the arity 1 there is only the port `0`:
    $$i + 1 \not< 1$$ -/
theorem succ_not_lt_one (i : Nat) : ¬ i + 1 < 1 :=
  fun h => Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ h)

/-! ## `G`: a binder linked to a global outer name -/

/-- The controls of `G`: the `K`-node `0`. -/
def ctrlG : Nat → Option Ctl
  | 0 => some .K
  | _ + 1 => none

/-- The place graph of `G`: the node `0` in root 0. -/
def GP : PlG sig 0 1 where
  ctrl := ctrlG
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

/-- The link graph of `G`: the binding port `(0, 0)` linked to the outer
    name `0`, no edges. -/
def GL : LiG sig NSet.empty N0 where
  ctrl := ctrlG
  edge := fun _ => false
  link := fun
    | .name _ => none
    | .port 0 0 => some (.name 0)
    | .port 0 (_ + 1) => none
    | .port (_ + 1) _ => none
  bound := 1
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | _ + 1, _ => rfl
  bound_tight := .inr rfl
  node_edge := fun _ _ => rfl
  dom_name := fun _ => rfl
  dom_port := fun
    | 0, 0 => rfl
    | 0, i + 1 => (decide_eq_false (succ_not_lt_one i)).symm
    | _ + 1, _ => rfl
  cod_edge := fun
    | .name _, _, h => nomatch h
    | .port 0 0, _, h => nomatch h
    | .port 0 (_ + 1), _, h => nomatch h
    | .port (_ + 1) _, _, h => nomatch h
  cod_name := fun
    | .name _, _, h => nomatch h
    | .port 0 0, y, h => by
        have e : Lk.name 0 = Lk.name y := Option.some.inj h
        cases e
        rfl
    | .port 0 (_ + 1), _, h => nomatch h
    | .port (_ + 1) _, _, h => nomatch h

/-- **`G : ε → ⟨1, {0}⟩`**: a `K`-node in root 0, its binding port linked to
    the global outer name `0`. -/
def G : Big sig Face.origin ⟨1, N0⟩ := ⟨GP, GL, rfl⟩

/-- `G`'s only linked point is its binding port:
    $$\mathrm{link}_G(p) = l \implies p = (0, 0)$$ -/
theorem G_link {p : Pt} {l : Lk} (h : G.L.link p = some l) : p = .port 0 0 := by
  match p, h with
  | .name _, h => exact nomatch h
  | .port 0 0, _ => rfl
  | .port 0 (_ + 1), h => exact nomatch h
  | .port (_ + 1) _, h => exact nomatch h

/-- **`G` obeys the scope rule**: its binder has no peer, and its outer face
    has no local name. -/
theorem scope_G : ScopeRule bsig (I := BFace.origin) (J := Jm) G :=
  ⟨fun _ _ _ _ hl _ hp hpl => absurd ((G_link hpl).trans (G_link hl).symm) hp,
    fun _ _ _ hy => nomatch hy⟩

/-- **`G` violates the repair**: its binding port is linked to a name. -/
theorem G_not_portsClosed : ¬ PortsClosed bsig G :=
  fun h => h 0 0 0 rfl rfl

/-! ## `C`: a context closing the name into an edge -/

/-- The controls of `C`: the `M`-node `1`. -/
def ctrlC : Nat → Option Ctl
  | 0 => none
  | 1 => some .M
  | _ + 2 => none

/-- The edges of `C`: the edge `2`. -/
def edgeC : Nat → Bool
  | 0 => false
  | 1 => false
  | 2 => true
  | _ + 3 => false

/-- The place graph of `C`: the site and the node `1` in root 0. -/
def CP : PlG sig 1 1 where
  ctrl := ctrlC
  prnt := fun
    | .inl _ => .inr 0
    | .inr 0 => .inl 0
    | .inr 1 => .inr 0
    | .inr (u + 2) => .inl (u + 2)
  bound := 2
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | 1, h => absurd h (by decide)
    | _ + 2, _ => rfl
  bound_tight := .inr (fun h => nomatch h)
  junk := fun
    | 0, _ => rfl
    | 1, h => nomatch h
    | _ + 2, _ => rfl
  closed := fun
    | .inl _, _, _, h => nomatch h
    | .inr 0, _, hw, _ => (hw 0 rfl rfl).elim
    | .inr 1, _, _, h => nomatch h
    | .inr (_ + 2), _, hw, _ => (hw _ rfl rfl).elim
  acyclic := ⟨fun _ => 0, fun
    | 0, _, hv, _ => (hv rfl).elim
    | 1, _, _, h => nomatch h
    | _ + 2, _, hv, _ => (hv rfl).elim⟩
  atomic := fun
    | .inl _, _, _, _, h, _ => nomatch h
    | .inr 0, _, _, hw, _, _ => (hw 0 rfl rfl).elim
    | .inr 1, _, _, _, h, _ => nomatch h
    | .inr (_ + 2), _, _, hw, _, _ => (hw _ rfl rfl).elim

/-- The link graph of `C`: the inner name `0` and the port `(1, 0)` linked
    to the edge `2`. -/
def CL : LiG sig N0 NSet.empty where
  ctrl := ctrlC
  edge := edgeC
  link := fun
    | .name 0 => some (.edge 2)
    | .name (_ + 1) => none
    | .port 1 0 => some (.edge 2)
    | .port 1 (_ + 1) => none
    | .port 0 _ => none
    | .port (_ + 2) _ => none
  bound := 3
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | 1, h => absurd h (by decide)
    | 2, h => absurd h (by decide)
    | _ + 3, _ => rfl
  bound_tight := .inr rfl
  node_edge := fun
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, h => (h rfl).elim
    | _ + 3, _ => rfl
  dom_name := fun
    | 0 => rfl
    | _ + 1 => rfl
  dom_port := fun
    | 0, _ => rfl
    | 1, 0 => rfl
    | 1, i + 1 => (decide_eq_false (succ_not_lt_one i)).symm
    | _ + 2, _ => rfl
  cod_edge := fun
    | .name 0, e, h => by
        have e' : Lk.edge 2 = Lk.edge e := Option.some.inj h
        cases e'
        rfl
    | .name (_ + 1), _, h => nomatch h
    | .port 1 0, e, h => by
        have e' : Lk.edge 2 = Lk.edge e := Option.some.inj h
        cases e'
        rfl
    | .port 1 (_ + 1), _, h => nomatch h
    | .port 0 _, _, h => nomatch h
    | .port (_ + 2) _, _, h => nomatch h
  cod_name := fun
    | .name 0, _, h => nomatch h
    | .name (_ + 1), _, h => nomatch h
    | .port 1 0, _, h => nomatch h
    | .port 1 (_ + 1), _, h => nomatch h
    | .port 0 _, _, h => nomatch h
    | .port (_ + 2) _, _, h => nomatch h

/-- **`C : ⟨1, {0}⟩ → ⟨1, ∅⟩`**: the site and an `M`-node in root 0, the
    inner name `0` and the node's port linked to one edge. -/
def C : Big sig ⟨1, N0⟩ ⟨1, NSet.empty⟩ := ⟨CP, CL, rfl⟩

/-- `C` has no binding port:
    $$\mathrm{bindB}(\mathrm{ctrl}_C, v, i) = \mathsf{false}$$ -/
theorem bindB_C (v i : Nat) : bindB bsig ctrlC v i = false := by
  match v with
  | 0 => rfl
  | 1 =>
      show (if h : i < 1 then bsig.inward .M ⟨i, h⟩ else false) = false
      by_cases hi : i < 1
      · rw [dif_pos hi]; rfl
      · rw [dif_neg hi]
  | _ + 2 => rfl

/-- **`C` obeys the scope rule**: it has no binder at all. -/
theorem scope_C : ScopeRule bsig (I := Jm) (J := Ko) C :=
  ⟨fun v i _ hb => (nomatch (bindB_C v i).symm.trans hb), fun _ _ _ hy => nomatch hy⟩

/-- `C` obeys the repair, vacuously. -/
theorem C_portsClosed : PortsClosed bsig C :=
  fun v i _ hb => nomatch (bindB_C v i).symm.trans hb

/-! ## The composite -/

/-- `G` and `C` share no node or edge. -/
theorem disj : G.L.Disjoint C.L := fun v ⟨hG, hC⟩ =>
  match v, hG, hC with
  | 0, _, hC => nomatch hC
  | _ + 1, hG, _ => nomatch hG

/-- **`C ∘ G` violates the scope rule**: the binding port `(0, 0)` and the
    port `(1, 0)` share the edge `2`, and the node `1` lies in root 0, not
    inside the node `0`. -/
theorem not_scope_comp : ¬ ScopeRule bsig (I := BFace.origin) (J := Ko) (C.comp G disj) := by
  intro ⟨h1, _⟩
  obtain ⟨w, hw, hab⟩ := h1 0 0 (.edge 2) rfl rfl (.port 1 0) (by decide) rfl
  have e : Sum.inr 1 = w := Option.some.inj hw
  subst e
  have hp : (C.comp G disj).P.prnt (.inr 1) = .inr 0 := rfl
  cases hab with
  | parent h => exact nomatch hp.symm.trans h
  | up h _ => exact nomatch hp.symm.trans h

/-- **The scope rule as TR-580 states it is not preserved by composition**
    (against TR-580 Def 11.3 and Jensen Def 4.20): `G` and `C` obey it,
    `C ∘ G` does not. -/
theorem scopeRule_not_comp : ∃ (Ctrl : Type) (S : Sig Ctrl) (B : Bg.BindSig S) (I J K : BFace)
    (G : Big S I.face J.face) (C : Big S J.face K.face) (h : G.L.Disjoint C.L),
    ScopeRule B G ∧ ScopeRule B C ∧ ¬ ScopeRule B (C.comp G h) :=
  ⟨Ctl, sig, bsig, BFace.origin, Jm, Ko, G, C, disj, scope_G, scope_C, not_scope_comp⟩

end ScopeRuleCounter

end Bigraph.Concrete

