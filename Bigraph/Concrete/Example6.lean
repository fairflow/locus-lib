/-
  **Why transitions carry locations** (TR-580 Example 6, p. 30,
  §5).  Controls `K` and `L`, atomic, and
  `M`, passive; one rule, `K —▷ L`, at any active place.  The agents
  `a = K ⊗ L` and `b = L ⊗ K` each have a transition labelled by the
  identity that turns their `K` into an `L`; the difference is only WHERE:
  in `a` the reaction is in region 0, in `b` in region 1.  Put both in the
  context `C = M | id₁`, which wraps region 0 in the passive `M` and merges
  the two regions: then `b`'s `K` can still react and `a`'s cannot.

  Wide bisimilarity sees this coming: it records the location, `a —id▷_{0}`
  but `b —id▷_{1}`, and tells `a` from `b` by it (`a_not_bisim`), as a
  congruence must, given that their contexts differ (`ctx_not_bisim`).  The
  congruence theorem turns the second fact into the first
  (`a_not_bisim_of_ctx`).  TR-580 adds that WITHOUT locations
  `a` and `b` would be bisimilar, so that unlocated bisimilarity is not a
  congruence.  Its second half holds: `C ∘ a` and `C ∘ b` are not bisimilar
  on unlocated transitions either (`ctx_not_ubisim`).  The first half,
  `a ∼̇ b`, is proved in `Example6Unloc.lean` (`a_ubisim_b`), by classifying
  the IPOs of these agents with a redex through pushouts; so unlocated
  bisimilarity is not a congruence (`ubisim_not_congr`).
-/
import Bigraph.Concrete.PlaceWide

set_option autoImplicit false

namespace Bigraph.Concrete

/-! ## A generic precategory fact -/

namespace PreCat

universe u v

/-- **Right cancellation gives the trivial IPO.**  If `r` is right-cancellable
    (`f ∘ r = g ∘ r` forces `f = g`) and `D ∘ r = a`, then `(id, D)` is an IPO
    for `(a, r)`: the mediator to a relative bound `(k₀, k₁, k)` is `k₀`.
    $$\frac{\forall f\,g\,x.\ f \circ r = x \wedge g \circ r = x \Rightarrow f = g
      \qquad D \circ r = a}{(\mathrm{id}_J, D)\ \text{is an IPO for}\ (a, r)}$$ -/
theorem ipo_id_of_rcancel (𝒞 : PreCat.{u, v}) {H I J : 𝒞.Obj} {a : 𝒞.Hom H J}
    {r : 𝒞.Hom H I} {D : 𝒞.Hom I J}
    (hr : ∀ {K : 𝒞.Obj} (f g : 𝒞.Hom I K) (x : 𝒞.Hom H K), 𝒞.Comp f r x → 𝒞.Comp g r x →
      f = g)
    (hD : 𝒞.Comp D r a) : 𝒞.IsIPO a r (𝒞.id J) D := by
  refine ⟨⟨a, 𝒞.id_left a, hD⟩, ?_⟩
  intro k
  obtain ⟨K, k₀, k₁, kh, ⟨x, hx₀, hx₁⟩, kc₀, _⟩ := k
  obtain ⟨g, hg, hgr⟩ := (𝒞.assoc r D k₀ x).mp ⟨a, hD, hx₀⟩
  have e : g = k₁ := hr g k₁ x hgr hx₁
  subst e
  refine ⟨k₀, ⟨𝒞.id_right k₀, hg, kc₀⟩, ?_⟩
  intro j' ⟨hj₀, _, _⟩
  exact (𝒞.comp_fun hj₀ (𝒞.id_right j')).symm

end PreCat

namespace Example6

/-! ## Generic facts about place graphs

Stated for any signature; kept in this namespace so that they cannot clash
with what `PlaceWide.lean` may come to declare in `PlG`. -/

section Generic

variable {Ctrl : Type} {S : Sig Ctrl}

/-- **The root above a place is unique.**
    $$\frac{\mathrm{RootOf}_A(w, r) \qquad \mathrm{RootOf}_A(w, r')}{r = r'}$$ -/
theorem rootOf_unique {m n : Nat} {A : PlG S m n} {w : Fin m ⊕ Nat} {r r' : Fin n}
    (h : A.RootOf w r) (h' : A.RootOf w r') : r = r' := by
  induction h generalizing r' with
  | here hp =>
      cases h' with
      | here hp' => rw [hp] at hp'; exact Sum.inr.inj hp'
      | up hp' _ => rw [hp] at hp'; exact nomatch hp'
  | up hp _ ih =>
      cases h' with
      | here hp' => rw [hp] at hp'; exact nomatch hp'
      | up hp' h'' =>
          rw [hp] at hp'
          cases hp'
          exact ih h''

/-- A site whose parent is a root lies in that root:
    $$\frac{\mathrm{prnt}_A(s) = r}{\mathrm{root}_A(s) = r}$$ -/
theorem root_eq_of_prnt {m n : Nat} {A : PlG S m n} {s : Fin m} {r : Fin n}
    (h : A.prnt (.inl s) = .inr r) : A.root s = r :=
  rootOf_unique (A.root_spec s) (.here h)

/-- A site whose parent is a root has no node above it, so it is active:
    $$\frac{\mathrm{prnt}_A(s) = r}{\mathrm{ActiveAt}_A(s)}$$ -/
theorem activeAt_of_prnt {m n : Nat} {A : PlG S m n} {s : Fin m} {r : Fin n}
    (h : A.prnt (.inl s) = .inr r) : A.ActiveAt s := by
  intro v c hv _
  cases hv with
  | parent hp => rw [h] at hp; exact nomatch hp
  | up hp _ => rw [h] at hp; exact nomatch hp

/-- The location of a place graph `1 → n` whose site lies in root `r` is `{r}`:
    $$\frac{\mathrm{prnt}_D(0) = r}{\{\, j \mid \exists i.\ \mathrm{root}_D(i) = j \,\} = \{r\}}$$ -/
theorem loc_of_prnt {n : Nat} {D : PlG S 1 n} {r : Fin n} (h : D.prnt (.inl 0) = .inr r) :
    (fun j => ∃ i, D.root i = j) = fun j => j = r := by
  funext j
  apply propext
  constructor
  · rintro ⟨i, rfl⟩
    have e : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst e
    exact root_eq_of_prnt h
  · rintro rfl
    exact ⟨0, root_eq_of_prnt h⟩

/-- Disjointness from a pointwise witness:
    $$\frac{\forall v.\ \mathrm{ctrl}_A(v) = \bot \vee \mathrm{ctrl}_B(v) = \bot}{A \mathbin{\#} B}$$ -/
theorem disjoint_of {m n n' p : Nat} {A : PlG S m n} {B : PlG S n' p}
    (h : ∀ v, A.ctrl v = none ∨ B.ctrl v = none) : A.Disjoint B :=
  fun v ⟨hA, hB⟩ => (h v).elim hA hB

end Generic

/-- The controls of Example 6. -/
inductive Ctl where
  | K
  | L
  | M
deriving DecidableEq, Repr

instance : ToString Ctl := ⟨fun | .K => "K" | .L => "L" | .M => "M"⟩

/-- `K`, `L` atomic; `M` passive.  No ports. -/
def sig : Sig Ctl where
  ar := fun _ => 0
  atomic := fun
    | .M => false
    | _ => true
  active := fun _ _ => false

/-- A single node `v` with control `c`, in one region. -/
def atom (c : Ctl) (v : Nat) : PlG sig 0 1 where
  ctrl := fun u => if u = v then some c else none
  prnt := fun
    | .inl s => s.elim0
    | .inr u => if u = v then .inr 0 else .inl u
  bound := v + 1
  bound_spec := by
    intro u hu
    show (if u = v then some c else none) = none
    rw [if_neg (Nat.ne_of_gt hu)]
  bound_tight := .inr (by
    show (if v + 1 - 1 = v then some c else none) ≠ none
    rw [if_pos (Nat.add_sub_cancel v 1)]
    exact fun h => nomatch h)
  junk := by
    intro u hu
    show (if u = v then (.inr 0 : Nat ⊕ Fin 1) else .inl u) = .inl u
    have hu' : (if u = v then some c else none) = none := hu
    if h : u = v then
      rw [if_pos h] at hu'; exact nomatch hu'
    else
      rw [if_neg h]
  closed := by
    intro w u hw hp
    cases w with
    | inl s => exact s.elim0
    | inr x =>
        have hx : (if x = v then some c else none) ≠ none := hw x rfl
        have hp' : (if x = v then (.inr 0 : Nat ⊕ Fin 1) else .inl x) = .inl u := hp
        if h : x = v then
          rw [if_pos h] at hp'; exact nomatch hp'
        else
          rw [if_neg h] at hx; exact absurd rfl hx
  acyclic := by
    refine ⟨fun _ => 0, ?_⟩
    intro x u hx hp
    have hx : (if x = v then some c else none) ≠ none := hx
    have hp' : (if x = v then (.inr 0 : Nat ⊕ Fin 1) else .inl x) = .inl u := hp
    if h : x = v then
      rw [if_pos h] at hp'; exact nomatch hp'
    else
      rw [if_neg h] at hx; exact absurd rfl hx
  atomic := by
    intro w u _ hw hp _
    cases w with
    | inl s => exact s.elim0
    | inr x =>
        have hx : (if x = v then some c else none) ≠ none := hw x rfl
        have hp' : (if x = v then (.inr 0 : Nat ⊕ Fin 1) else .inl x) = .inl u := hp
        if h : x = v then
          rw [if_pos h] at hp'; exact nomatch hp'
        else
          rw [if_neg h] at hx; exact absurd rfl hx

/-- Two nodes, `0` with control `c₀` in region 0 and `1` with `c₁` in
    region 1: `c₀ ⊗ c₁`. -/
def pair (c₀ c₁ : Ctl) : PlG sig 0 2 where
  ctrl := fun u => if u = 0 then some c₀ else if u = 1 then some c₁ else none
  prnt := fun
    | .inl s => s.elim0
    | .inr u => if u = 0 then .inr 0 else if u = 1 then .inr 1 else .inl u
  bound := 2
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | 1, h => absurd h (by decide)
    | _ + 2, _ => rfl
  bound_tight := .inr (fun h => nomatch h)
  junk := fun
    | 0, h => nomatch h
    | 1, h => nomatch h
    | _ + 2, _ => rfl
  closed := fun
    | .inl s, _, _, _ => s.elim0
    | .inr 0, _, _, h => nomatch h
    | .inr 1, _, _, h => nomatch h
    | .inr (_ + 2), _, hw, _ => (hw _ rfl rfl).elim
  acyclic := ⟨fun _ => 0, fun
    | 0, _, _, h => nomatch h
    | 1, _, _, h => nomatch h
    | _ + 2, _, hv, _ => (hv rfl).elim⟩
  atomic := fun
    | .inl s, _, _, _, _, _ => s.elim0
    | .inr 0, _, _, _, h, _ => nomatch h
    | .inr 1, _, _, _, h, _ => nomatch h
    | .inr (_ + 2), _, _, hw, _, _ => (hw _ rfl rfl).elim

/-- `a = K ⊗ L`. -/
def a : PlG sig 0 2 := pair .K .L

/-- `b = L ⊗ K`. -/
def b : PlG sig 0 2 := pair .L .K

/-- `C = M | id₁`: node `2`, an `M`, holding site 0, beside site 1, in one
    region. -/
def ctx : PlG sig 2 1 where
  ctrl := fun u => if u = 2 then some .M else none
  prnt := fun
    | .inl s => if s.val = 0 then .inl 2 else .inr 0
    | .inr u => if u = 2 then .inr 0 else .inl u
  bound := 3
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | 1, h => absurd h (by decide)
    | 2, h => absurd h (by decide)
    | _ + 3, _ => rfl
  bound_tight := .inr (fun h => nomatch h)
  junk := fun
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, h => nomatch h
    | _ + 3, _ => rfl
  closed := fun
    | .inl ⟨0, _⟩, _, _, h => by cases h; exact fun h => nomatch h
    | .inl ⟨1, _⟩, _, _, h => nomatch h
    | .inl ⟨_ + 2, hs⟩, _, _, _ => absurd hs (Nat.not_lt.mpr (Nat.le_add_left 2 _))
    | .inr 0, _, hw, _ => (hw _ rfl rfl).elim
    | .inr 1, _, hw, _ => (hw _ rfl rfl).elim
    | .inr 2, _, _, h => nomatch h
    | .inr (_ + 3), _, hw, _ => (hw _ rfl rfl).elim
  acyclic := ⟨fun _ => 0, fun
    | 0, _, hv, _ => (hv rfl).elim
    | 1, _, hv, _ => (hv rfl).elim
    | 2, _, _, h => nomatch h
    | _ + 3, _, hv, _ => (hv rfl).elim⟩
  atomic := fun
    | .inl ⟨0, _⟩, _, _, _, h, hc => by cases h; cases hc; rfl
    | .inl ⟨1, _⟩, _, _, _, h, _ => nomatch h
    | .inl ⟨_ + 2, hs⟩, _, _, _, _, _ => absurd hs (Nat.not_lt.mpr (Nat.le_add_left 2 _))
    | .inr 0, _, _, hw, _, _ => (hw _ rfl rfl).elim
    | .inr 1, _, _, hw, _, _ => (hw _ rfl rfl).elim
    | .inr 2, _, _, _, h, _ => nomatch h
    | .inr (_ + 3), _, _, hw, _, _ => (hw _ rfl rfl).elim

/-- `A` is a single `c`-node `v` in one region. -/
def IsAtom {J : Nat} (A : PlG sig 0 J) (c : Ctl) (v : Nat) : Prop :=
  J = 1 ∧ (∀ u, A.ctrl u = if u = v then some c else none) ∧ ∃ r, A.prnt (.inr v) = .inr r

/-- **The rule `K —▷ L`**, all its ground instances. -/
def rule {J : Nat} (r r' : PlG sig 0 J) : Prop := ∃ v w, IsAtom r .K v ∧ IsAtom r' .L w

/-- An atom translated is an atom, at the renamed node:
    $$\frac{\mathrm{IsAtom}(A, c, v)}{\mathrm{IsAtom}(\pi \bullet A, c, \pi(v))}$$ -/
theorem isAtom_tr {J : Nat} {A : PlG sig 0 J} {c : Ctl} {v : Nat} (π : Perm)
    (h : IsAtom A c v) : IsAtom (A.tr π) c (π.f v) := by
  obtain ⟨hJ, hc, ρ, hp⟩ := h
  refine ⟨hJ, ?_, ρ, ?_⟩
  · intro u
    show A.ctrl (π.g u) = _
    rw [hc]
    if h : u = π.f v then
      rw [if_pos h, h, π.gf, if_pos rfl]
    else
      have h' : π.g u ≠ v := fun e => h (by rw [← e, π.fg])
      rw [if_neg h, if_neg h']
  · show PlG.rename π (A.prnt (.inr (π.g (π.f v)))) = _
    rw [π.gf, hp]
    rfl

theorem rule_tr {J : Nat} {r r' : PlG sig 0 J} (π σ : Perm) (h : rule r r') :
    rule (r.tr π) (r'.tr σ) := by
  obtain ⟨v, w, hr, hr'⟩ := h
  exact ⟨π.f v, σ.f w, isAtom_tr π hr, isAtom_tr σ hr'⟩

/-- The wide reactive system of Example 6. -/
def W : WRS.{0, 0} := PLGW sig rule rule_tr

/-! ## Atoms -/

/-- `atom c v` is an atom. -/
theorem isAtom_atom (c : Ctl) (v : Nat) : IsAtom (atom c v) c v :=
  ⟨rfl, fun _ => rfl, 0, if_pos rfl⟩

/-- **`atom c v` is right-cancellable** in `´PLG`: a place graph `f : 1 → n`
    with `v` not among its nodes is determined by `f ∘ atom c v`.
    $$\frac{f \circ \mathsf{atom}_c(v) = g \circ \mathsf{atom}_c(v)}{f = g}$$ -/
theorem atom_rcancel {n : Nat} (c : Ctl) (v : Nat) {f g : PlG sig 1 n}
    (hf : (atom c v).Disjoint f) (hg : (atom c v).Disjoint g)
    (h : f.comp (atom c v) hf = g.comp (atom c v) hg) : f = g := by
  have hav : (atom c v).ctrl v = some c := if_pos rfl
  have hnode : (atom c v).IsNode v := by
    show (atom c v).ctrl v ≠ none
    rw [hav]; exact fun h => nomatch h
  have off : ∀ k : PlG sig 1 n, (atom c v).Disjoint k → k.ctrl v = none := by
    intro k hk
    cases e : k.ctrl v with
    | none => rfl
    | some _ => exact absurd ⟨hnode, by show k.ctrl v ≠ none; rw [e]; exact fun h => nomatch h⟩ (hk v)
  have hfv := off f hf
  have hgv := off g hg
  apply PlG.ext
  · funext u
    if hu : u = v then
      rw [hu, hfv, hgv]
    else
      have hau : (atom c v).ctrl u = none := if_neg hu
      have h1 : PlG.compCtrl f (atom c v) u = PlG.compCtrl g (atom c v) u :=
        congrArg (fun A : PlG sig 0 n => A.ctrl u) h
      rwa [PlG.compCtrl_of_none f _ hau, PlG.compCtrl_of_none g _ hau] at h1
  · funext w
    cases w with
    | inl s =>
        have e : s = 0 := Fin.ext (Nat.lt_one_iff.mp s.isLt)
        subst e
        have h1 : PlG.compPrnt f (atom c v) (.inr v) = PlG.compPrnt g (atom c v) (.inr v) :=
          congrArg (fun A : PlG sig 0 n => A.prnt (.inr v)) h
        rw [PlG.compPrnt_of_some f _ hav, PlG.compPrnt_of_some g _ hav] at h1
        have hp : (atom c v).prnt (.inr v) = .inr 0 := if_pos rfl
        rw [hp] at h1
        exact h1
    | inr u =>
        if hu : u = v then
          subst hu
          rw [f.junk u hfv, g.junk u hgv]
        else
          have hau : (atom c v).ctrl u = none := if_neg hu
          have h1 : PlG.compPrnt f (atom c v) (.inr u) = PlG.compPrnt g (atom c v) (.inr u) :=
            congrArg (fun A : PlG sig 0 n => A.prnt (.inr u)) h
          rwa [PlG.compPrnt_of_none f _ hau, PlG.compPrnt_of_none g _ hau] at h1

/-- **`D ∘ atom K v = x` is an IPO with the identity**: in `W`, if
    `D ∘ atom c v = x` then `(id, D)` is an IPO for `(x, atom c v)`. -/
theorem atom_ipo {n : Nat} (c : Ctl) (v : Nat) {x : PlG sig 0 n} {D : PlG sig 1 n}
    (hD : W.Comp D (atom c v) x) : W.IsIPO x (atom c v) (PlG.id n) D :=
  PreCat.ipo_id_of_rcancel W.toPreCat
    (fun _ _ _ ⟨hf, ef⟩ ⟨hg, eg⟩ => atom_rcancel c v hf hg (ef.symm.trans eg)) hD

/-! ## The two transitions -/

/-- `a`'s redex context: site 0 in root 0, the `L`-node `1` in root 1. -/
def Da : PlG sig 1 2 where
  ctrl := fun u => if u = 1 then some .L else none
  prnt := fun
    | .inl _ => .inr 0
    | .inr u => if u = 1 then .inr 1 else .inl u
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
    | .inr 0, _, hw, _ => (hw _ rfl rfl).elim
    | .inr 1, _, _, h => nomatch h
    | .inr (_ + 2), _, hw, _ => (hw _ rfl rfl).elim
  acyclic := ⟨fun _ => 0, fun
    | 0, _, hv, _ => (hv rfl).elim
    | 1, _, _, h => nomatch h
    | _ + 2, _, hv, _ => (hv rfl).elim⟩
  atomic := fun
    | .inl _, _, _, _, h, _ => nomatch h
    | .inr 0, _, _, hw, _, _ => (hw _ rfl rfl).elim
    | .inr 1, _, _, _, h, _ => nomatch h
    | .inr (_ + 2), _, _, hw, _, _ => (hw _ rfl rfl).elim

/-- The redex `atom K 0` and `Da` are disjoint. -/
theorem disj_a : (atom .K 0).Disjoint Da :=
  disjoint_of fun
    | 0 => .inr rfl
    | _ + 1 => .inl rfl

/-- The reactum `atom L 5` and `Da` are disjoint. -/
theorem disj_a' : (atom .L 5).Disjoint Da :=
  disjoint_of fun
    | 0 => .inl rfl
    | 1 => .inl rfl
    | _ + 2 => .inr rfl

/-- `a = Da ∘ atom K 0`. -/
theorem a_eq : a = Da.comp (atom .K 0) disj_a := by
  apply PlG.ext
  · funext u
    match u with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  · funext w
    match w with
    | .inl s => exact s.elim0
    | .inr 0 => rfl
    | .inr 1 => rfl
    | .inr (_ + 2) => rfl

/-- `a` after its reaction: the new `L`, node `5`, in region 0, beside `a`'s
    own `L` in region 1. -/
def a₁ : PlG sig 0 2 := Da.comp (atom .L 5) disj_a'

/-- **`a` reacts in region 0**, with the identity as label:
    `a —id▷_{0} a₁`. -/
theorem a_trans : W.Trans a (PlG.id 2) (fun (j : Fin 2) => j = 0) a₁ :=
  ⟨(1 : Nat), atom .K 0, atom .L 5, Da, a₁,
    ⟨0, 5, isAtom_atom .K 0, isAtom_atom .L 5⟩,
    fun i => activeAt_of_prnt (s := i) (r := 0) rfl,
    atom_ipo .K 0 ⟨disj_a, a_eq⟩,
    (loc_of_prnt (D := Da) (r := 0) rfl).symm,
    ⟨disj_a', rfl⟩,
    SPreCat.SuppEquiv.refl _⟩

/-- `b`'s redex context: the `L`-node `0` in root 0, site 0 in root 1. -/
def Db : PlG sig 1 2 where
  ctrl := fun u => if u = 0 then some .L else none
  prnt := fun
    | .inl _ => .inr 1
    | .inr u => if u = 0 then .inr 0 else .inl u
  bound := 1
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | _ + 1, _ => rfl
  bound_tight := .inr (fun h => nomatch h)
  junk := fun
    | 0, h => nomatch h
    | _ + 1, _ => rfl
  closed := fun
    | .inl _, _, _, h => nomatch h
    | .inr 0, _, _, h => nomatch h
    | .inr (_ + 1), _, hw, _ => (hw _ rfl rfl).elim
  acyclic := ⟨fun _ => 0, fun
    | 0, _, _, h => nomatch h
    | _ + 1, _, hv, _ => (hv rfl).elim⟩
  atomic := fun
    | .inl _, _, _, _, h, _ => nomatch h
    | .inr 0, _, _, _, h, _ => nomatch h
    | .inr (_ + 1), _, _, hw, _, _ => (hw _ rfl rfl).elim

/-- The redex `atom K 1` and `Db` are disjoint. -/
theorem disj_b : (atom .K 1).Disjoint Db :=
  disjoint_of fun
    | 0 => .inl rfl
    | 1 => .inr rfl
    | _ + 2 => .inl rfl

/-- The reactum `atom L 5` and `Db` are disjoint. -/
theorem disj_b' : (atom .L 5).Disjoint Db :=
  disjoint_of fun
    | 0 => .inl rfl
    | _ + 1 => .inr rfl

/-- `b = Db ∘ atom K 1`. -/
theorem b_eq : b = Db.comp (atom .K 1) disj_b := by
  apply PlG.ext
  · funext u
    match u with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  · funext w
    match w with
    | .inl s => exact s.elim0
    | .inr 0 => rfl
    | .inr 1 => rfl
    | .inr (_ + 2) => rfl

/-- `b` after its reaction: `b`'s own `L` in region 0, the new `L`, node
    `5`, in region 1. -/
def b₁ : PlG sig 0 2 := Db.comp (atom .L 5) disj_b'

/-- **`b` reacts in region 1**, with the identity as label:
    `b —id▷_{1} b₁`. -/
theorem b_trans : W.Trans b (PlG.id 2) (fun (j : Fin 2) => j = 1) b₁ :=
  ⟨(1 : Nat), atom .K 1, atom .L 5, Db, b₁,
    ⟨1, 5, isAtom_atom .K 1, isAtom_atom .L 5⟩,
    fun i => activeAt_of_prnt (s := i) (r := 1) rfl,
    atom_ipo .K 1 ⟨disj_b, b_eq⟩,
    (loc_of_prnt (D := Db) (r := 1) rfl).symm,
    ⟨disj_b', rfl⟩,
    SPreCat.SuppEquiv.refl _⟩

/-- **`b` reacts only in region 1**, with the identity as label. -/
theorem b_trans_loc (loc : Fin 2 → Prop) (b' : PlG sig 0 2)
    (h : W.Trans b (PlG.id 2) loc b') : loc = fun j => j = 1 := by
  obtain ⟨K, r, r', D, y, ⟨v, w, ⟨hK, hc, ρ, hp⟩, _⟩, _, ⟨⟨x, hx₀, hx₁⟩, _⟩, hloc, _, _⟩ := h
  subst hK
  have hxb : x = b := W.comp_fun hx₀ (W.id_left b)
  subst hxb
  obtain ⟨hd, he⟩ := hx₁
  have hrv : r.ctrl v = some .K := by rw [hc v, if_pos rfl]
  have h1 : b.ctrl v = some .K := by
    rw [he]; exact PlG.compCtrl_of_some D r hrv
  have hv : v = 1 := by
    match v, h1 with
    | 0, h => exact nomatch h
    | 1, _ => rfl
    | _ + 2, h => exact nomatch h
  subst hv
  have e : ρ = 0 := Fin.ext (Nat.lt_one_iff.mp ρ.isLt)
  subst e
  have h2 : b.prnt (.inr 1) = D.prnt (.inl 0) := by
    rw [he]
    exact (PlG.compPrnt_of_some D r hrv).trans (congrArg (PlG.lift D) hp)
  rw [hloc]
  exact loc_of_prnt h2.symm

/-- **So `a` and `b` are not wide-bisimilar.** -/
theorem a_not_bisim : ¬ W.Bisim a b := by
  rintro ⟨S, ⟨_, hS⟩, hab⟩
  obtain ⟨b', hb, _⟩ := hS a b (PlG.id 2) _ a₁ hab a_trans ⟨b, W.id_left b⟩
  have h01 : (0 : Fin 2) = 1 := (congrFun (b_trans_loc _ b' hb) 0).mp rfl
  exact nomatch congrArg Fin.val h01

/-- `C ∘ b`'s redex context: the `L`-node `0` inside the `M`-node `2`, beside
    site 0, in one region. -/
def Dc : PlG sig 1 1 where
  ctrl := fun u => if u = 0 then some .L else if u = 2 then some .M else none
  prnt := fun
    | .inl _ => .inr 0
    | .inr u => if u = 0 then .inl 2 else if u = 2 then .inr 0 else .inl u
  bound := 3
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | 1, h => absurd h (by decide)
    | 2, h => absurd h (by decide)
    | _ + 3, _ => rfl
  bound_tight := .inr (fun h => nomatch h)
  junk := fun
    | 0, h => nomatch h
    | 1, _ => rfl
    | 2, h => nomatch h
    | _ + 3, _ => rfl
  closed := fun
    | .inl _, _, _, h => nomatch h
    | .inr 0, _, _, h => by cases h; exact fun h => nomatch h
    | .inr 1, _, hw, _ => (hw _ rfl rfl).elim
    | .inr 2, _, _, h => nomatch h
    | .inr (_ + 3), _, hw, _ => (hw _ rfl rfl).elim
  acyclic := ⟨fun u => if u = 2 then 0 else 1, fun
    | 0, _, _, h => by cases h; decide
    | 1, _, hv, _ => (hv rfl).elim
    | 2, _, _, h => nomatch h
    | _ + 3, _, hv, _ => (hv rfl).elim⟩
  atomic := fun
    | .inl _, _, _, _, h, _ => nomatch h
    | .inr 0, _, _, _, h, hc => by cases h; cases hc; rfl
    | .inr 1, _, _, hw, _, _ => (hw _ rfl rfl).elim
    | .inr 2, _, _, _, h, _ => nomatch h
    | .inr (_ + 3), _, _, hw, _, _ => (hw _ rfl rfl).elim

/-- `a` and `C` are disjoint. -/
theorem disj_ca : a.Disjoint ctx :=
  disjoint_of fun
    | 0 => .inr rfl
    | 1 => .inr rfl
    | _ + 2 => .inl rfl

/-- `b` and `C` are disjoint. -/
theorem disj_cb : b.Disjoint ctx :=
  disjoint_of fun
    | 0 => .inr rfl
    | 1 => .inr rfl
    | _ + 2 => .inl rfl

/-- `C ∘ a`: `a`'s `K` inside the `M`, its `L` beside it. -/
def ca : PlG sig 0 1 := ctx.comp a disj_ca

/-- `C ∘ b`: `b`'s `L` inside the `M`, its `K` beside it. -/
def cb : PlG sig 0 1 := ctx.comp b disj_cb

/-- The redex `atom K 1` and `Dc` are disjoint. -/
theorem disj_c : (atom .K 1).Disjoint Dc :=
  disjoint_of fun
    | 0 => .inl rfl
    | 1 => .inr rfl
    | _ + 2 => .inl rfl

/-- The reactum `atom L 5` and `Dc` are disjoint. -/
theorem disj_c' : (atom .L 5).Disjoint Dc :=
  disjoint_of fun
    | 0 => .inl rfl
    | 1 => .inl rfl
    | 2 => .inl rfl
    | _ + 3 => .inr rfl

/-- `C ∘ b = Dc ∘ atom K 1`. -/
theorem ctx_b_eq : cb = Dc.comp (atom .K 1) disj_c := by
  apply PlG.ext
  · funext u
    match u with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl
  · funext w
    match w with
    | .inl s => exact s.elim0
    | .inr 0 => rfl
    | .inr 1 => rfl
    | .inr 2 => rfl
    | .inr (_ + 3) => rfl

/-- `C ∘ b` after its reaction. -/
def cb₁ : PlG sig 0 1 := Dc.comp (atom .L 5) disj_c'

/-- **In the context `C`, `b`'s `K` still reacts…**: `C ∘ b —id▷_{0} cb₁`. -/
theorem ctx_b_trans : W.Trans cb (PlG.id 1) (fun (j : Fin 1) => j = 0) cb₁ :=
  ⟨(1 : Nat), atom .K 1, atom .L 5, Dc, cb₁,
    ⟨1, 5, isAtom_atom .K 1, isAtom_atom .L 5⟩,
    fun i => activeAt_of_prnt (s := i) (r := 0) rfl,
    atom_ipo .K 1 ⟨disj_c, ctx_b_eq⟩,
    (loc_of_prnt (D := Dc) (r := 0) rfl).symm,
    ⟨disj_c', rfl⟩,
    SPreCat.SuppEquiv.refl _⟩

/-- **…and `a`'s cannot: it lies under the passive `M`.**  `C ∘ a` has no
    transition labelled by the identity, at any location. -/
theorem ctx_a_stuck (loc : Fin 1 → Prop) (y : PlG sig 0 1) : ¬ W.Trans ca (PlG.id 1) loc y := by
  rintro ⟨K, r, r', D, y', ⟨v, w, ⟨hK, hc, ρ, hp⟩, _⟩, hact, ⟨⟨z, hz₀, hz₁⟩, _⟩, _, _, _⟩
  subst hK
  have hzx : z = ca := W.comp_fun hz₀ (W.id_left ca)
  subst hzx
  obtain ⟨hd', he⟩ := hz₁
  have hrv : r.ctrl v = some .K := by rw [hc v, if_pos rfl]
  have h1 : PlG.compCtrl ctx a v = some .K := by
    show ca.ctrl v = _
    rw [he]; exact PlG.compCtrl_of_some D r hrv
  have hv : v = 0 := by
    match v, h1 with
    | 0, _ => rfl
    | 1, h => exact nomatch h
    | 2, h => exact nomatch h
    | _ + 3, h => exact nomatch h
  subst hv
  have e : ρ = 0 := Fin.ext (Nat.lt_one_iff.mp ρ.isLt)
  subst e
  have h2 : ca.prnt (.inr 0) = D.prnt (.inl 0) := by
    rw [he]
    exact (PlG.compPrnt_of_some D r hrv).trans (congrArg (PlG.lift D) hp)
  have hr2 : r.ctrl 2 = none := by rw [hc 2]; rfl
  have h3 : ca.ctrl 2 = D.ctrl 2 := by
    rw [he]; exact PlG.compCtrl_of_none D r hr2
  have hpar : D.prnt (.inl 0) = .inl 2 := h2.symm
  have hM : D.ctrl 2 = some .M := h3.symm
  have hpas := hact (0 : Fin 1) 2 .M (.parent hpar) hM
  exact nomatch hpas

/-- **So `C ∘ a` and `C ∘ b` are not wide-bisimilar.** -/
theorem ctx_not_bisim : ¬ W.Bisim ca cb := by
  rintro ⟨S, ⟨hsymm, hS⟩, h01⟩
  obtain ⟨b', hb', _⟩ := hS cb ca (PlG.id 1) _ cb₁ (hsymm _ _ h01) ctx_b_trans ⟨ca, W.id_left ca⟩
  exact ctx_a_stuck _ b' hb'

/-- **The congruence at work.**  Were `a ∼ b`, the congruence theorem
    would give `C ∘ a ∼ C ∘ b`; so `ctx_not_bisim` alone shows `a ≁ b` again,
    from transitions of `C ∘ a` and `C ∘ b` only. -/
theorem a_not_bisim_of_ctx : ¬ W.Bisim a b := fun h =>
  ctx_not_bisim (plg_bisim_congr rule rule_tr ctx h ⟨disj_ca, rfl⟩ ⟨disj_cb, rfl⟩)

/-! ## Without locations -/

/-- **Without locations, `C ∘ a` and `C ∘ b` are still told apart**: the
    transition `C ∘ b —id▷` has no answer from `C ∘ a`, at any location.
    With `a ∼̇ b` (`Example6Unloc.lean`), `∼̇` is not a congruence. -/
theorem ctx_not_ubisim : ¬ W.UBisim ca cb := by
  rintro ⟨S, ⟨hsymm, hS⟩, h01⟩
  obtain ⟨b', ⟨_, hb'⟩, _⟩ :=
    hS cb ca (PlG.id 1) cb₁ (hsymm _ _ h01) ⟨_, ctx_b_trans⟩ ⟨ca, W.id_left ca⟩
  exact ctx_a_stuck _ b' hb'

end Example6

end Bigraph.Concrete

