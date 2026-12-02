/-
  **Place graphs as a wide reactive system** (TR-580 Def 7.3, Prop 12.3 for
  place graphs).  The
  support of a place graph is its node set; translation renames the nodes;
  the width of a place graph sends each site to the root above it; a place
  graph is active at a site when every node above the site has an active
  control.  With any set of ground rules closed under translation this is a
  wide reactive system, it has RPOs (Theorem 7.8), and so wide bisimilarity
  over its standard transitions is a congruence (Theorem 5.5).
-/
import Bigraph.Concrete.Wide
import Bigraph.Concrete.PlaceRPOMain

set_option autoImplicit false

namespace Bigraph.Concrete

variable {Ctrl : Type} {S : Sig Ctrl}

namespace PlG

/-- The node `v` lies above the place `w`: `w`'s parent, or above it. -/
inductive Above {m n : Nat} (A : PlG S m n) : Fin m ⊕ Nat → Nat → Prop where
  | parent {w : Fin m ⊕ Nat} {v : Nat} : A.prnt w = .inl v → Above A w v
  | up {w : Fin m ⊕ Nat} {u v : Nat} : A.prnt w = .inl u → Above A (.inr u) v → Above A w v

/-- The root `r` lies above the place `w`. -/
inductive RootOf {m n : Nat} (A : PlG S m n) : Fin m ⊕ Nat → Fin n → Prop where
  | here {w : Fin m ⊕ Nat} {r : Fin n} : A.prnt w = .inr r → RootOf A w r
  | up {w : Fin m ⊕ Nat} {u : Nat} {r : Fin n} : A.prnt w = .inl u → RootOf A (.inr u) r →
      RootOf A w r

/-- **Active at a site** (TR-580 Def 7.3): every node above it has an active
    control. -/
def ActiveAt {m n : Nat} (A : PlG S m n) (s : Fin m) : Prop :=
  ∀ v c, A.Above (.inl s) v → A.ctrl v = some c → S.passive c = false

/-! ## The root above a place -/

/-- The root above the place `w`, looked for along at most `k` parent steps. -/
def rootAux {m n : Nat} (A : PlG S m n) : Nat → Fin m ⊕ Nat → Option (Fin n)
  | 0, _ => none
  | k + 1, w => match A.prnt w with
    | .inr r => some r
    | .inl u => rootAux A k (.inr u)

theorem rootAux_of_inr {m n : Nat} (A : PlG S m n) (k : Nat) {w : Fin m ⊕ Nat} {r : Fin n}
    (h : A.prnt w = .inr r) : rootAux A (k + 1) w = some r := by
  show (match A.prnt w with | .inr r => some r | .inl u => rootAux A k (.inr u)) = _
  rw [h]

theorem rootAux_of_inl {m n : Nat} (A : PlG S m n) (k : Nat) {w : Fin m ⊕ Nat} {u : Nat}
    (h : A.prnt w = .inl u) : rootAux A (k + 1) w = rootAux A k (.inr u) := by
  show (match A.prnt w with | .inr r => some r | .inl u => rootAux A k (.inr u)) = _
  rw [h]

/-- What `rootAux` finds is the root above the place. -/
theorem rootAux_spec {m n : Nat} (A : PlG S m n) :
    ∀ (k : Nat) (w : Fin m ⊕ Nat) (r : Fin n), rootAux A k w = some r → A.RootOf w r
  | 0, _, _, h => nomatch h
  | k + 1, w, r, h => by
      cases hp : A.prnt w with
      | inr r' =>
          rw [rootAux_of_inr A k hp] at h
          rw [← Option.some.inj h]
          exact .here hp
      | inl u =>
          rw [rootAux_of_inl A k hp] at h
          exact .up hp (rootAux_spec A k (.inr u) r h)

/-- The number of `w < k` at which `p` holds. -/
def countBelow (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => countBelow p k + (p k).toNat

theorem countBelow_le (p : Nat → Bool) : ∀ k, countBelow p k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => Nat.add_le_add (countBelow_le p k) (Bool.toNat_le (p k))

theorem countBelow_mono {p q : Nat → Bool} :
    ∀ k, (∀ x, x < k → p x = true → q x = true) → countBelow p k ≤ countBelow q k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
      show countBelow p k + (p k).toNat ≤ countBelow q k + (q k).toNat
      have ih := countBelow_mono k (fun x hx => h x (Nat.lt_succ_of_lt hx))
      cases hp : p k with
      | false => exact Nat.le_trans ih (Nat.le_add_right _ _)
      | true => rw [h k (Nat.lt_succ_self k) hp]; exact Nat.add_le_add_right ih 1

/-- A pointwise larger predicate, strictly larger at one `x₀ < k`, counts
    strictly more below `k`. -/
theorem countBelow_lt {p q : Nat → Bool} :
    ∀ k, (∀ x, x < k → p x = true → q x = true) → ∀ x₀, x₀ < k → p x₀ = false →
      q x₀ = true → countBelow p k < countBelow q k
  | 0, _, _, h0, _, _ => absurd h0 (Nat.not_lt_zero _)
  | k + 1, h, x₀, hx₀, hp₀, hq₀ => by
      show countBelow p k + (p k).toNat < countBelow q k + (q k).toNat
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx₀ with hlt | heq
      · have ih := countBelow_lt k (fun x hx => h x (Nat.lt_succ_of_lt hx)) x₀ hlt hp₀ hq₀
        cases hp : p k with
        | false => exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)
        | true => rw [h k (Nat.lt_succ_self k) hp]; exact Nat.add_lt_add_right ih 1
      · subst heq
        rw [hp₀, hq₀]
        exact Nat.lt_succ_of_le (countBelow_mono x₀ (fun x hx => h x (Nat.lt_succ_of_lt hx)))

/-- A node lies below the bound. -/
theorem lt_bound {m n : Nat} (A : PlG S m n) {v : Nat} (hv : A.ctrl v ≠ none) : v < A.bound :=
  Nat.lt_of_not_le fun hle => hv (A.bound_spec v hle)

/-- The rank of `v` for a depth `d`: how many `w < A.bound` are strictly
    shallower than `v`. -/
def rank {m n : Nat} (A : PlG S m n) (d : Nat → Nat) (v : Nat) : Nat :=
  countBelow (fun w => decide (d w < d v)) A.bound

/-- The rank strictly increases with the depth, from a node. -/
theorem rank_lt {m n : Nat} (A : PlG S m n) (d : Nat → Nat) {u v : Nat} (hu : A.ctrl u ≠ none)
    (h : d u < d v) : rank A d u < rank A d v :=
  countBelow_lt A.bound
    (fun _ _ hx => decide_eq_true (Nat.lt_trans (of_decide_eq_true hx) h)) u (lt_bound A hu)
    (decide_eq_false (Nat.lt_irrefl _)) (decide_eq_true h)

/-- The rank of a node is below the bound. -/
theorem rank_lt_bound {m n : Nat} (A : PlG S m n) (d : Nat → Nat) {u : Nat}
    (hu : A.ctrl u ≠ none) : rank A d u < A.bound :=
  Nat.lt_of_lt_of_le
    (countBelow_lt (q := fun _ => true) A.bound (fun _ _ _ => rfl) u (lt_bound A hu)
      (decide_eq_false (Nat.lt_irrefl _)) rfl)
    (countBelow_le _ _)

/-- From a node of rank below `k`, `k` parent steps reach a root. -/
theorem rootAux_node {m n : Nat} (A : PlG S m n) (d : Nat → Nat)
    (hd : ∀ v u, A.ctrl v ≠ none → A.prnt (.inr v) = .inl u → d u < d v) :
    ∀ k v, A.ctrl v ≠ none → rank A d v < k → ∃ r, rootAux A k (.inr v) = some r
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, v, hv, hk => by
      cases hp : A.prnt (.inr v) with
      | inr r => exact ⟨r, rootAux_of_inr A k hp⟩
      | inl u =>
          rw [rootAux_of_inl A k hp]
          have hu : A.ctrl u ≠ none := A.closed (.inr v) u (fun x hx => by cases hx; exact hv) hp
          exact rootAux_node A d hd k u hu
            (Nat.lt_of_lt_of_le (rank_lt A d hu (hd v u hv hp)) (Nat.le_of_lt_succ hk))

/-- From a site, `A.bound + 1` parent steps reach a root. -/
theorem rootAux_isSome {m n : Nat} (A : PlG S m n) (s : Fin m) :
    (rootAux A (A.bound + 1) (.inl s)).isSome = true := by
  obtain ⟨d, hd⟩ := A.acyclic
  cases hp : A.prnt (.inl s) with
  | inr r => rw [rootAux_of_inr A _ hp]; rfl
  | inl u =>
      rw [rootAux_of_inl A _ hp]
      have hu := A.closed (.inl s) u (fun _ h => nomatch h) hp
      obtain ⟨r, hr⟩ := rootAux_node A d hd A.bound u hu (rank_lt_bound A d hu)
      rw [hr]; rfl

/-- **The width of a place graph**: the root above each site. -/
def root {m n : Nat} (A : PlG S m n) (s : Fin m) : Fin n :=
  (rootAux A (A.bound + 1) (.inl s)).get (rootAux_isSome A s)

/-- `root` is the root above the site. -/
theorem root_spec {m n : Nat} (A : PlG S m n) (s : Fin m) : A.RootOf (.inl s) (A.root s) :=
  rootAux_spec A _ _ _ (Option.some_get _).symm

/-- **`RootOf` is functional**: a place has one root above it. -/
theorem RootOf.unique {m n : Nat} {A : PlG S m n} {w : Fin m ⊕ Nat} {r r' : Fin n}
    (h : A.RootOf w r) (h' : A.RootOf w r') : r = r' := by
  induction h generalizing r' with
  | here hp =>
      cases h' with
      | here hp' => rw [hp] at hp'; exact Sum.inr.inj hp'
      | up hp' _ => rw [hp] at hp'; nomatch hp'
  | up hp _ ih =>
      cases h' with
      | here hp' => rw [hp] at hp'; nomatch hp'
      | up hp' h'' => rw [hp] at hp'; cases hp'; exact ih h''

/-- `root` is the only root above a site. -/
theorem root_eq {m n : Nat} {A : PlG S m n} {s : Fin m} {r : Fin n} (h : A.RootOf (.inl s) r) :
    A.root s = r :=
  RootOf.unique (root_spec A s) h

/-- A parent read along a renaming. -/
def rename {n : Nat} (π : Perm) : Nat ⊕ Fin n → Nat ⊕ Fin n
  | .inl u => .inl (π.f u)
  | .inr r => .inr r

theorem rename_eq_inl {n : Nat} (π : Perm) {x : Nat ⊕ Fin n} {u : Nat}
    (h : rename π x = .inl u) : x = .inl (π.g u) := by
  cases x with
  | inl u' =>
      have e : π.f u' = u := Sum.inl.inj h
      rw [← e, π.gf]
  | inr r => change Sum.inr r = Sum.inl u at h; nomatch h

/-- A renaming fixing the node of a parent fixes the parent. -/
theorem rename_fix {n : Nat} (π : Perm) (x : Nat ⊕ Fin n) (h : ∀ u, x = .inl u → π.f u = u) :
    rename π x = x := by
  cases x with
  | inl u => show Sum.inl (π.f u) = _; rw [h u rfl]
  | inr r => rfl

theorem rename_rename {n : Nat} (π σ : Perm) (x : Nat ⊕ Fin n) :
    rename π (rename σ x) = rename (π.mul σ) x := by
  cases x <;> rfl

/-- A place of `A.tr π`, read in `A`. -/
def trPlace {m : Nat} (π : Perm) : Fin m ⊕ Nat → Fin m ⊕ Nat
  | .inl s => .inl s
  | .inr v => .inr (π.g v)

/-- The sum of `f v + 1` over `v < k`: above `f v` for every `v < k`. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumBelow f k + (f k + 1)

theorem lt_sumBelow (f : Nat → Nat) : ∀ k v, v < k → f v < sumBelow f k
  | 0, v, h => absurd h (Nat.not_lt_zero v)
  | k + 1, v, h => by
      show f v < sumBelow f k + (f k + 1)
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact Nat.lt_of_lt_of_le (lt_sumBelow f k v h) (Nat.le_add_right _ _)
      · subst h; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (f v)) (Nat.le_add_left _ _)

/-- **Support translation** (TR-580 Def 3.3): the nodes renamed along `π`. -/
def tr (π : Perm) {m n : Nat} (A : PlG S m n) : PlG S m n where
  ctrl := fun v => A.ctrl (π.g v)
  prnt := fun
    | .inl s => rename π (A.prnt (.inl s))
    | .inr v => rename π (A.prnt (.inr (π.g v)))
  bound := tightBound (fun v => A.ctrl (π.g v)) (sumBelow π.f A.bound)
  bound_spec := tightBound_spec _ _ (fun v hv => by
    cases h : A.ctrl (π.g v) with
    | none => rfl
    | some c =>
        have hlt : π.g v < A.bound :=
          lt_bound A (by rw [h]; exact fun h' => nomatch h')
        have := lt_sumBelow π.f A.bound (π.g v) hlt
        rw [π.fg] at this
        exact absurd hv (Nat.not_le_of_lt this))
  bound_tight := tightBound_tight _ _
  junk := fun v hv => by
    show rename π (A.prnt (.inr (π.g v))) = .inl v
    rw [A.junk _ hv]
    show Sum.inl (π.f (π.g v)) = _
    rw [π.fg]
  closed := by
    intro w u hw h
    show A.ctrl (π.g u) ≠ none
    have h' : rename π (A.prnt (trPlace π w)) = .inl u := by cases w <;> exact h
    refine A.closed (trPlace π w) (π.g u) (fun x hx => ?_) (rename_eq_inl π h')
    cases w with
    | inl s => change Sum.inl s = Sum.inr x at hx; nomatch hx
    | inr v => change Sum.inr (π.g v) = Sum.inr x at hx; cases hx; exact hw v rfl
  acyclic := by
    obtain ⟨d, hd⟩ := A.acyclic
    refine ⟨fun v => d (π.g v), fun v u hv h => ?_⟩
    have h' : rename π (A.prnt (.inr (π.g v))) = .inl u := h
    exact hd (π.g v) (π.g u) hv (rename_eq_inl π h')
  atomic := by
    intro w u c hw h hc
    have h' : rename π (A.prnt (trPlace π w)) = .inl u := by cases w <;> exact h
    refine A.atomic (trPlace π w) (π.g u) c (fun x hx => ?_) (rename_eq_inl π h') hc
    cases w with
    | inl s => change Sum.inl s = Sum.inr x at hx; nomatch hx
    | inr v => change Sum.inr (π.g v) = Sum.inr x at hx; cases hx; exact hw v rfl

theorem tr_prnt (π : Perm) {m n : Nat} (A : PlG S m n) (w : Fin m ⊕ Nat) :
    (A.tr π).prnt w = rename π (A.prnt (trPlace π w)) := by
  cases w <;> rfl

/-! ## Supports -/

theorem ne_none_of_isSome {α : Type} {o : Option α} (h : o.isSome = true) : o ≠ none := by
  cases o with
  | none => nomatch h
  | some _ => exact fun h' => nomatch h'

theorem isSome_of_ne_none {α : Type} {o : Option α} (h : o ≠ none) : o.isSome = true := by
  cases o with
  | none => exact absurd rfl h
  | some _ => rfl

/-- `B ∘ A` is defined iff `A` and `B` share no node. -/
theorem defined_iff_disjoint {a b c : Nat} (B : PlG S b c) (A : PlG S a b) :
    (∃ C, ∃ h : A.Disjoint B, C = B.comp A h) ↔
      ∀ v, ¬ ((B.ctrl v).isSome = true ∧ (A.ctrl v).isSome = true) := by
  constructor
  · intro ⟨_, hd, _⟩ v ⟨hB, hA⟩
    exact hd v ⟨ne_none_of_isSome hA, ne_none_of_isSome hB⟩
  · intro h
    exact ⟨_, fun v ⟨hA, hB⟩ => h v ⟨isSome_of_ne_none hB, isSome_of_ne_none hA⟩, rfl⟩

/-- The nodes of `B ∘ A` are those of `B` and those of `A`. -/
theorem isSome_comp {a b c : Nat} (B : PlG S b c) (A : PlG S a b) (hd : A.Disjoint B) (v : Nat) :
    ((B.comp A hd).ctrl v).isSome = true ↔ (B.ctrl v).isSome = true ∨ (A.ctrl v).isSome = true := by
  show (compCtrl B A v).isSome = true ↔ _
  cases hA : A.ctrl v with
  | some c => rw [compCtrl_of_some B A hA]; exact ⟨fun _ => .inr rfl, fun _ => rfl⟩
  | none =>
      rw [compCtrl_of_none B A hA]
      exact ⟨.inl, fun h => h.elim (fun h' => h') (fun h' => nomatch h')⟩

/-! ## Translation -/

theorem disjoint_tr (π : Perm) {a b c : Nat} {A : PlG S a b} {B : PlG S b c}
    (h : A.Disjoint B) : (A.tr π).Disjoint (B.tr π) :=
  fun v hv => h (π.g v) hv

theorem lift_tr (π : Perm) {n p : Nat} (B : PlG S n p) (x : Nat ⊕ Fin n) :
    lift (B.tr π) (rename π x) = rename π (lift B x) := by
  cases x <;> rfl

/-- **Translation commutes with composition.** -/
theorem tr_comp_eq (π : Perm) {a b c : Nat} (B : PlG S b c) (A : PlG S a b) (h : A.Disjoint B) :
    (B.comp A h).tr π = (B.tr π).comp (A.tr π) (disjoint_tr π h) := by
  apply ext
  · rfl
  · funext w
    cases w with
    | inl s => exact (lift_tr π B (A.prnt (.inl s))).symm
    | inr v =>
        show rename π (compPrnt B A (.inr (π.g v))) = compPrnt (B.tr π) (A.tr π) (.inr v)
        cases hA : A.ctrl (π.g v) with
        | some c =>
            rw [compPrnt_of_some B A hA,
              compPrnt_of_some (B.tr π) (A.tr π) (show (A.tr π).ctrl v = some c from hA)]
            exact (lift_tr π B _).symm
        | none =>
            rw [compPrnt_of_none B A hA,
              compPrnt_of_none (B.tr π) (A.tr π) (show (A.tr π).ctrl v = none from hA)]
            exact (tr_prnt π B (.inr v)).symm

/-- **A translation fixing the nodes does nothing.** -/
theorem tr_fix_eq (π : Perm) {m n : Nat} (A : PlG S m n)
    (h : ∀ v, (A.ctrl v).isSome = true → π.f v = v) : A.tr π = A := by
  have hn : ∀ v, A.ctrl v ≠ none → π.f v = v := fun v hv => h v (isSome_of_ne_none hv)
  have key : ∀ v, π.g v = v ∨ (A.ctrl v = none ∧ A.ctrl (π.g v) = none) := by
    intro v
    cases hg : A.ctrl (π.g v) with
    | some c =>
        have e := hn (π.g v) (by rw [hg]; exact fun h' => nomatch h')
        rw [π.fg] at e
        exact .inl e.symm
    | none =>
        cases hv : A.ctrl v with
        | some c =>
            have e := hn v (by rw [hv]; exact fun h' => nomatch h')
            exact .inl ((congrArg π.g e).symm.trans (π.gf v))
        | none => exact .inr ⟨rfl, rfl⟩
  have parent_fix : ∀ w : Fin m ⊕ Nat, (∀ x, w = .inr x → A.ctrl x ≠ none) →
      rename π (A.prnt w) = A.prnt w :=
    fun w hw => rename_fix π _ (fun u hu => hn u (A.closed w u hw hu))
  apply ext
  · funext v
    show A.ctrl (π.g v) = A.ctrl v
    rcases key v with e | ⟨h₁, h₂⟩
    · rw [e]
    · rw [h₁, h₂]
  · funext w
    cases w with
    | inl s => exact parent_fix (.inl s) (fun _ e => nomatch e)
    | inr v =>
        show rename π (A.prnt (.inr (π.g v))) = A.prnt (.inr v)
        rcases key v with e | ⟨h₁, h₂⟩
        · rw [e]
          cases hv : A.ctrl v with
          | some c =>
              exact parent_fix (.inr v) (fun x hx => by
                cases hx; rw [hv]; exact fun h' => nomatch h')
          | none =>
              rw [A.junk v hv]
              show Sum.inl (π.f v) = _
              have : π.f v = v := by
                have := π.fg v
                rw [e] at this
                exact this
              rw [this]
        · rw [A.junk _ h₂, A.junk _ h₁]
          show Sum.inl (π.f (π.g v)) = _
          rw [π.fg]

/-- **Translations compose.** -/
theorem tr_mul_eq (π σ : Perm) {m n : Nat} (A : PlG S m n) : (A.tr σ).tr π = A.tr (π.mul σ) := by
  apply ext
  · rfl
  · funext w
    cases w with
    | inl s => exact rename_rename π σ _
    | inr v => exact rename_rename π σ _

/-! ## Roots -/

/-- A node of `B` is not a node of `A`, when the two are disjoint. -/
theorem none_of_disjoint {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    {u : Nat} (hu : B.ctrl u ≠ none) : A.ctrl u = none := by
  cases hA : A.ctrl u with
  | none => rfl
  | some c => exact absurd ⟨(show A.ctrl u ≠ none by rw [hA]; exact fun h' => nomatch h'), hu⟩ (hd u)

/-- In `B ∘ A`, a node of `B` has its parent in `B`. -/
theorem comp_prnt_B {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B) {u : Nat}
    (hu : B.ctrl u ≠ none) : (B.comp A hd).prnt (.inr u) = B.prnt (.inr u) :=
  compPrnt_of_none B A (none_of_disjoint hd hu)

/-- In `B ∘ A`, a site or node of `A` has its parent in `A`, read through `lift`. -/
theorem comp_prnt_A {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    (w : Fin m ⊕ Nat) (hw : ∀ x, w = .inr x → A.ctrl x ≠ none) :
    (B.comp A hd).prnt w = lift B (A.prnt w) := by
  cases w with
  | inl s => rfl
  | inr x =>
      cases hA : A.ctrl x with
      | none => exact absurd hA (hw x rfl)
      | some c => exact compPrnt_of_some B A hA

/-- In `B ∘ A`, the root above a node of `B` is its root in `B`. -/
theorem rootOf_comp_B {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    {w : Fin n ⊕ Nat} {r : Fin p} (h : B.RootOf w r) :
    ∀ u, w = .inr u → B.ctrl u ≠ none → (B.comp A hd).RootOf (.inr u) r := by
  induction h with
  | here hp =>
      intro u e hu
      subst e
      exact .here ((comp_prnt_B hd hu).trans hp)
  | @up w' u' r' hp _ ih =>
      intro u e hu
      subst e
      have hu' : B.ctrl u' ≠ none := B.closed (.inr u) u' (fun x hx => by cases hx; exact hu) hp
      exact .up ((comp_prnt_B hd hu).trans hp) (ih u' rfl hu')

/-- In `B ∘ A`, the root above a site or node of `A` is the root in `B` of
    its root in `A`. -/
theorem rootOf_comp {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    {w : Fin m ⊕ Nat} {r : Fin n} (h : A.RootOf w r) {r' : Fin p} (h' : B.RootOf (.inl r) r') :
    (∀ x, w = .inr x → A.ctrl x ≠ none) → (B.comp A hd).RootOf w r' := by
  induction h with
  | @here w₀ r₀ hp =>
      intro hw
      have e : (B.comp A hd).prnt w₀ = B.prnt (.inl r₀) := by
        rw [comp_prnt_A hd w₀ hw, hp]; rfl
      cases h' with
      | here hq => exact .here (e.trans hq)
      | @up _ u _ hq h'' =>
          have hu := B.closed (.inl r₀) u (fun _ e => nomatch e) hq
          exact .up (e.trans hq) (rootOf_comp_B hd h'' u rfl hu)
  | @up w₀ u r₀ hp _ ih =>
      intro hw
      have hu : A.ctrl u ≠ none := A.closed w₀ u hw hp
      have e : (B.comp A hd).prnt w₀ = .inl u := by
        rw [comp_prnt_A hd w₀ hw, hp]; rfl
      exact .up e (ih h' (fun x hx => by cases hx; exact hu))

/-- **The width of a composite**: `root (B ∘ A) = root B ∘ root A`. -/
theorem root_comp {m n p : Nat} (B : PlG S n p) (A : PlG S m n) (hd : A.Disjoint B) (s : Fin m) :
    (B.comp A hd).root s = B.root (A.root s) :=
  root_eq (rootOf_comp hd (root_spec A s) (root_spec B (A.root s)) (fun _ e => nomatch e))

/-- Roots are read through a translation. -/
theorem rootOf_tr (π : Perm) {m n : Nat} {A : PlG S m n} {w' : Fin m ⊕ Nat} {r : Fin n}
    (h : A.RootOf w' r) : ∀ w, trPlace π w = w' → (A.tr π).RootOf w r := by
  induction h with
  | here hp =>
      intro w e
      subst e
      exact .here ((tr_prnt π A w).trans (congrArg (rename π) hp))
  | @up w₀ u r₀ hp _ ih =>
      intro w e
      subst e
      refine .up ((tr_prnt π A w).trans (congrArg (rename π) hp)) (ih (.inr (π.f u)) ?_)
      show Sum.inr (π.g (π.f u)) = _
      rw [π.gf]

/-- **Translation keeps the width.** -/
theorem root_tr (π : Perm) {m n : Nat} (A : PlG S m n) (s : Fin m) : (A.tr π).root s = A.root s :=
  root_eq (rootOf_tr π (root_spec A s) (.inl s) rfl)

/-! ## Activity -/

/-- A node above a site or node is a node. -/
theorem above_node {m n : Nat} {A : PlG S m n} {w : Fin m ⊕ Nat} {v : Nat} (h : A.Above w v) :
    (∀ x, w = .inr x → A.ctrl x ≠ none) → A.ctrl v ≠ none := by
  induction h with
  | parent hp => intro hw; exact A.closed _ _ hw hp
  | @up w₀ u v₀ hp _ ih =>
      intro hw
      have hu : A.ctrl u ≠ none := A.closed w₀ u hw hp
      exact ih (fun x hx => by cases hx; exact hu)

/-- In `B ∘ A`, the nodes above a site or node of `A` include those in `A`. -/
theorem above_comp_A {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    {w : Fin m ⊕ Nat} {v : Nat} (h : A.Above w v) :
    (∀ x, w = .inr x → A.ctrl x ≠ none) → (B.comp A hd).Above w v := by
  induction h with
  | @parent w₀ v₀ hp =>
      intro hw
      exact .parent ((comp_prnt_A hd w₀ hw).trans (congrArg (lift B) hp))
  | @up w₀ u v₀ hp _ ih =>
      intro hw
      have hu : A.ctrl u ≠ none := A.closed w₀ u hw hp
      exact .up ((comp_prnt_A hd w₀ hw).trans (congrArg (lift B) hp))
        (ih (fun x hx => by cases hx; exact hu))

/-- In `B ∘ A`, the nodes above a node of `B` include those in `B`. -/
theorem above_comp_B {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    {w : Fin n ⊕ Nat} {v : Nat} (h : B.Above w v) :
    ∀ u, w = .inr u → B.ctrl u ≠ none → (B.comp A hd).Above (.inr u) v := by
  induction h with
  | parent hp =>
      intro u e hu
      subst e
      exact .parent ((comp_prnt_B hd hu).trans hp)
  | @up w₀ u' v₀ hp _ ih =>
      intro u e hu
      subst e
      have hu' : B.ctrl u' ≠ none := B.closed (.inr u) u' (fun x hx => by cases hx; exact hu) hp
      exact .up ((comp_prnt_B hd hu).trans hp) (ih u' rfl hu')

/-- In `B ∘ A`, the nodes above a site or node of `A` include those above
    its root in `B`. -/
theorem above_comp_root {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    {w : Fin m ⊕ Nat} {r : Fin n} (h : A.RootOf w r) {v : Nat} (h' : B.Above (.inl r) v) :
    (∀ x, w = .inr x → A.ctrl x ≠ none) → (B.comp A hd).Above w v := by
  induction h with
  | @here w₀ r₀ hp =>
      intro hw
      have e : (B.comp A hd).prnt w₀ = B.prnt (.inl r₀) := by
        rw [comp_prnt_A hd w₀ hw, hp]; rfl
      cases h' with
      | parent hq => exact .parent (e.trans hq)
      | @up _ u _ hq h'' =>
          have hu := B.closed (.inl r₀) u (fun _ e => nomatch e) hq
          exact .up (e.trans hq) (above_comp_B hd h'' u rfl hu)
  | @up w₀ u r₀ hp _ ih =>
      intro hw
      have hu : A.ctrl u ≠ none := A.closed w₀ u hw hp
      have e : (B.comp A hd).prnt w₀ = .inl u := by
        rw [comp_prnt_A hd w₀ hw, hp]; rfl
      exact .up e (ih h' (fun x hx => by cases hx; exact hu))

/-- In `B ∘ A`, the nodes above a node of `B` are those in `B`. -/
theorem above_comp_B_inv {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    {w : Fin m ⊕ Nat} {v : Nat} (h : (B.comp A hd).Above w v) :
    ∀ u, w = .inr u → B.ctrl u ≠ none → B.Above (.inr u) v := by
  induction h with
  | parent hp =>
      intro u e hu
      subst e
      exact .parent ((comp_prnt_B hd hu).symm.trans hp)
  | @up w₀ u' v₀ hp _ ih =>
      intro u e hu
      subst e
      have hp' : B.prnt (.inr u) = .inl u' := (comp_prnt_B hd hu).symm.trans hp
      have hu' : B.ctrl u' ≠ none := B.closed (.inr u) u' (fun x hx => by cases hx; exact hu) hp'
      exact .up hp' (ih u' rfl hu')

/-- In `B ∘ A`, a node above a site or node of `A` is above it in `A`, or
    above its root in `B`. -/
theorem above_comp_inv {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    {w : Fin m ⊕ Nat} {v : Nat} (h : (B.comp A hd).Above w v) :
    (∀ x, w = .inr x → A.ctrl x ≠ none) →
      A.Above w v ∨ ∃ r, A.RootOf w r ∧ B.Above (.inl r) v := by
  induction h with
  | @parent w₀ v₀ hp =>
      intro hw
      rw [comp_prnt_A hd w₀ hw] at hp
      cases hA : A.prnt w₀ with
      | inl u =>
          rw [hA] at hp
          have e : u = v₀ := Sum.inl.inj hp
          subst e
          exact .inl (.parent hA)
      | inr r =>
          rw [hA] at hp
          exact .inr ⟨r, .here hA, .parent hp⟩
  | @up w₀ u v₀ hp h₁ ih =>
      intro hw
      rw [comp_prnt_A hd w₀ hw] at hp
      cases hA : A.prnt w₀ with
      | inl u'' =>
          rw [hA] at hp
          have e : u'' = u := Sum.inl.inj hp
          subst e
          have hu : A.ctrl u'' ≠ none := A.closed w₀ u'' hw hA
          rcases ih (fun x hx => by cases hx; exact hu) with h₂ | ⟨r, hr, h₂⟩
          · exact .inl (.up hA h₂)
          · exact .inr ⟨r, .up hA hr, h₂⟩
      | inr r =>
          rw [hA] at hp
          have hp' : B.prnt (.inl r) = .inl u := hp
          have hu : B.ctrl u ≠ none := B.closed (.inl r) u (fun _ e => nomatch e) hp'
          exact .inr ⟨r, .here hA, .up hp' (above_comp_B_inv hd h₁ u rfl hu)⟩

/-- The identity is active everywhere. -/
theorem activeAt_id (m : Nat) (s : Fin m) : (id m : PlG S m m).ActiveAt s :=
  fun _ _ _ hc => nomatch hc

/-- **Activity of a composite** (Def 4.3 (2)): `B ∘ A` is active at `s` iff
    `A` is, and `B` is at the root of `s`. -/
theorem activeAt_comp {m n p : Nat} (B : PlG S n p) (A : PlG S m n) (hd : A.Disjoint B)
    (s : Fin m) : (B.comp A hd).ActiveAt s ↔ A.ActiveAt s ∧ B.ActiveAt (A.root s) := by
  have hs : ∀ x, (Sum.inl s : Fin m ⊕ Nat) = .inr x → A.ctrl x ≠ none := fun _ e => nomatch e
  constructor
  · intro h
    refine ⟨fun v c hv hc => h v c (above_comp_A hd hv hs) (compCtrl_of_some B A hc),
      fun v c hv hc => h v c (above_comp_root hd (root_spec A s) hv hs) ?_⟩
    exact (compCtrl_of_none B A
      (none_of_disjoint hd (above_node hv (fun _ e => nomatch e)))).trans hc
  · intro ⟨hA, hB⟩ v c hv hc
    rcases above_comp_inv hd hv hs with hv' | ⟨r, hr, hv'⟩
    · have hn := above_node hv' hs
      cases hAv : A.ctrl v with
      | none => exact absurd hAv hn
      | some c' =>
          have e : (B.comp A hd).ctrl v = some c' := compCtrl_of_some B A hAv
          rw [e] at hc
          rw [← Option.some.inj hc]
          exact hA v c' hv' hAv
    · rw [root_eq hr] at hB
      have hn := above_node hv' (fun _ e => nomatch e)
      exact hB v c hv' ((compCtrl_of_none B A (none_of_disjoint hd hn)).symm.trans hc)

/-- The nodes above a place of `A.tr π`, read in `A`. -/
theorem above_tr (π : Perm) {m n : Nat} {A : PlG S m n} {w : Fin m ⊕ Nat} {v : Nat}
    (h : (A.tr π).Above w v) : A.Above (trPlace π w) (π.g v) := by
  induction h with
  | parent hp => rw [tr_prnt] at hp; exact .parent (rename_eq_inl π hp)
  | up hp _ ih => rw [tr_prnt] at hp; exact .up (rename_eq_inl π hp) ih

/-- The nodes above a place of `A`, read in `A.tr π`. -/
theorem above_of_tr (π : Perm) {m n : Nat} {A : PlG S m n} {w' : Fin m ⊕ Nat} {v : Nat}
    (h : A.Above w' v) : ∀ w, trPlace π w = w' → (A.tr π).Above w (π.f v) := by
  induction h with
  | parent hp =>
      intro w e
      subst e
      exact .parent ((tr_prnt π A w).trans (congrArg (rename π) hp))
  | @up w₀ u v₀ hp _ ih =>
      intro w e
      subst e
      refine .up ((tr_prnt π A w).trans (congrArg (rename π) hp)) (ih (.inr (π.f u)) ?_)
      show Sum.inr (π.g (π.f u)) = _
      rw [π.gf]

/-- **Translation keeps activity.** -/
theorem activeAt_tr (π : Perm) {m n : Nat} (A : PlG S m n) (s : Fin m) :
    (A.tr π).ActiveAt s ↔ A.ActiveAt s := by
  constructor
  · intro h v c hv hc
    refine h (π.f v) c (above_of_tr π hv (.inl s) rfl) ?_
    show A.ctrl (π.g (π.f v)) = some c
    rw [π.gf]; exact hc
  · intro h v c hv hc
    exact h (π.g v) c (above_tr π hv) hc

end PlG

/-- **The wide reactive system of place graphs** over the ground rules `R`,
    closed under translation. -/
def PLGW (S : Sig Ctrl) (R : {J : Nat} → PlG S 0 J → PlG S 0 J → Prop)
    (hR : ∀ {J : Nat} {r r' : PlG S 0 J} (π σ : Perm), R r r' → R (r.tr π) (r'.tr σ)) :
    WRS.{0, 0} where
  Obj := Nat
  Hom := PlG S
  id := PlG.id
  Comp := fun B A C => ∃ h : A.Disjoint B, C = B.comp A h
  comp_fun := (PLG S).comp_fun
  id_left := (PLG S).id_left
  id_right := (PLG S).id_right
  assoc := (PLG S).assoc
  supp := fun A v => (A.ctrl v).isSome
  supp_bound := fun A => ⟨A.bound, fun v hv =>
    PlG.lt_bound A (PlG.ne_none_of_isSome hv)⟩
  defined_iff := fun B A => PlG.defined_iff_disjoint B A
  supp_comp := by
    intro a b c B A C hC v
    obtain ⟨hd, rfl⟩ := hC
    exact PlG.isSome_comp B A hd v
  supp_id := fun _ _ => rfl
  tr := fun π A => A.tr π
  tr_comp := by
    intro a b c π B A C hC
    obtain ⟨hd, rfl⟩ := hC
    exact ⟨PlG.disjoint_tr π hd, PlG.tr_comp_eq π B A hd⟩
  tr_fix := fun π A h => PlG.tr_fix_eq π A h
  tr_mul := fun π σ A => PlG.tr_mul_eq π σ A
  supp_tr := fun _ _ _ => rfl
  width := fun m => m
  wid := fun A => A.root
  wid_id := fun _ _ => PlG.root_eq (.here rfl)
  wid_comp := by
    intro a b c B A C hC s
    obtain ⟨hd, rfl⟩ := hC
    exact PlG.root_comp B A hd s
  wid_tr := fun π A s => PlG.root_tr π A s
  act := fun A => A.ActiveAt
  act_id := fun m s => PlG.activeAt_id m s
  act_comp := by
    intro a b c B A C hC s
    obtain ⟨hd, rfl⟩ := hC
    exact PlG.activeAt_comp B A hd s
  act_tr := fun π A s => PlG.activeAt_tr π A s
  origin := 0
  origin_width := rfl
  Rule := R
  rule_tr := hR

/-- **Place graphs have RPOs** (TR-580 Theorem 7.8, in the form Theorem 5.5
    asks for). -/
theorem plgw_hasRPOs (R : {J : Nat} → PlG S 0 J → PlG S 0 J → Prop)
    (hR : ∀ {J : Nat} {r r' : PlG S 0 J} (π σ : Perm), R r r' → R (r.tr π) (r'.tr σ)) :
    (PLGW S R hR).HasRPOs := by
  intro H I₀ I₁ K f₀ f₁ g₀ g₁ hb
  exact plg_rpo f₀ f₁ g₀ g₁ hb

/-- **Wide bisimilarity of place-graph agents is a congruence**, for every
    set of ground rules closed under translation (TR-580 Thm 5.5 with Thm
    7.8). -/
theorem plg_bisim_congr (R : {J : Nat} → PlG S 0 J → PlG S 0 J → Prop)
    (hR : ∀ {J : Nat} {r r' : PlG S 0 J} (π σ : Perm), R r r' → R (r.tr π) (r'.tr σ))
    {I J : Nat} {a₀ a₁ : PlG S 0 I} (C : PlG S I J) {x₀ x₁ : PlG S 0 J}
    (h : (PLGW S R hR).Bisim a₀ a₁) (h₀ : (PLGW S R hR).Comp C a₀ x₀)
    (h₁ : (PLGW S R hR).Comp C a₁ x₁) : (PLGW S R hR).Bisim x₀ x₁ :=
  WRS.bisim_congr (plgw_hasRPOs R hR) C h h₀ h₁

end Bigraph.Concrete

