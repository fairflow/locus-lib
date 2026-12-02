/-
  **The printed `k′ᵢ` of TR-580 Construction 7.11 is unsound** (REFUTED,
  kernel-checked).

  TR-580 prints `k′ᵢ ≝ {r ∈ kᵢ | ∀v ∈ V₂. Aᵢ(v) = r ⇒ Aı(v) ∈ mı}`, quantifying
  over the shared NODES.  Take `A₀ = id₁ : 1 → 1` and `A₁ : 1 → 1` with one
  non-atomic node `0` holding the site, under the root.  The pair is
  consistent (it has a bound, `consistent`), neither has a barren root (so
  `ℓᵢ = ∅` is forced), and `V₂ = ∅`, so the printed `k′₀` contains the root
  `r₀ = 0` of `A₀` (`printedK_holds`) and the construction sets
  `C₀(r₀) = ⟨0, r₀⟩`, a root of `n`.  But in EVERY bound `(D₀, D₁)`,
  `D₀(r₀) = (D₀ ∘ A₀)(s) = (D₁ ∘ A₁)(s) = 0`, the node (`bound_root`): so no
  pair with `C₀(r₀)` a root is a bound, let alone an IPO (`printed_not_ipo`).
  Quantifying over the shared PLACES `ℓ ⊎ V₂` instead, as `PlaceIPO.InK`
  does, excludes `r₀` (`not_inK`), and `PlaceIPO.consRoot` sends it to the
  node.

  We have found no record of this error, after a weak search: Milner's book
  does not give place-graph IPOs in detail, and Jensen's 2006 construction
  has not been compared line by line.
-/
import Bigraph.Concrete.PlaceIPOMain

set_option autoImplicit false

namespace Bigraph.Concrete

namespace PlaceIPO

namespace Counter

open PlG

variable {Ctrl : Type} {S : Sig Ctrl}

/-- The printed `k′₀` (TR-580 Construction 7.11): `r ∈ k₀`, and every shared
    NODE under `r` in `A₀` has a root as its parent in `A₁`. -/
def PrintedK {ℓ m₀ m₁ : Nat} (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) (η₀ : Fin m₀ → Option Nat)
    (r : Fin m₀) : Prop :=
  η₀ r = none ∧ ∀ v, A₀.ctrl v ≠ none → A₁.ctrl v ≠ none → A₀.prnt (.inr v) = .inr r →
    ∃ r₁, A₁.prnt (.inr v) = .inr r₁

/-- The controls of `A₁`: the node `0`, with control `c`. -/
def ctrl₁ (c : Ctrl) : Nat → Option Ctrl
  | 0 => some c
  | _ + 1 => none

/-- The parents of `A₁`: the site under the node `0`, the node under the root. -/
def prnt₁ : Fin 1 ⊕ Nat → Nat ⊕ Fin 1
  | .inl _ => .inl 0
  | .inr 0 => .inr 0
  | .inr (v + 1) => .inl (v + 1)

/-- `A₁ : 1 → 1`, one non-atomic node `0` holding the site, under the root. -/
def A₁ (c : Ctrl) (hc : S.atomic c = false) : PlG S 1 1 where
  ctrl := ctrl₁ c
  prnt := prnt₁
  bound := 1
  bound_spec := fun
    | 0, h => absurd h (Nat.not_succ_le_zero 0)
    | _ + 1, _ => rfl
  bound_tight := .inr (fun h => nomatch h)
  junk := fun
    | 0, h => nomatch h
    | _ + 1, _ => rfl
  closed := fun
    | .inl _, _, _, h => by cases h; exact fun h' => nomatch h'
    | .inr 0, _, _, h => nomatch h
    | .inr (v + 1), _, hw, _ => absurd rfl (hw (v + 1) rfl)
  acyclic := ⟨fun _ => 0, fun
    | 0, _, _, h => nomatch h
    | _ + 1, _, hv, _ => absurd rfl hv⟩
  atomic := fun
    | .inl _, _, _, _, h, hc' => by
        cases h
        cases hc'
        exact hc
    | .inr 0, _, _, _, h, _ => nomatch h
    | .inr (v + 1), _, _, hw, _, _ => absurd rfl (hw (v + 1) rfl)

/-- **The pair is consistent**: `(A₁, id₁)` is a bound for `(id₁, A₁)`. -/
theorem consistent (c : Ctrl) (hc : S.atomic c = false) :
    Consistent (PlG.id 1 : PlG S 1 1) (A₁ c hc) :=
  consistent_of_bound (D₀ := A₁ c hc) (D₁ := PlG.id 1)
    ⟨A₁ c hc, (PLG S).id_right (A₁ c hc), (PLG S).id_left (A₁ c hc)⟩

/-- **The printed `k′₀` contains `r₀`**: `V₂ = ∅`, so its condition is vacuous. -/
theorem printedK_holds (c : Ctrl) (hc : S.atomic c = false) :
    PrintedK (PlG.id 1 : PlG S 1 1) (A₁ c hc) (fun _ => none) 0 :=
  ⟨rfl, fun _ h => absurd rfl h⟩

/-- **The corrected `k′₀` excludes `r₀`**: the site is a shared place under
    `r₀` whose parent in `A₁` is the node `0`. -/
theorem not_inK (c : Ctrl) (hc : S.atomic c = false) (η₀ η₁ : Fin 1 → Option Nat) :
    ¬ InK (PlG.id 1 : PlG S 1 1) (A₁ c hc) η₀ η₁ (.inl 0) :=
  fun ⟨_, h⟩ => h (.inl 0) 0 (fun _ h' => nomatch h') rfl rfl

/-- **In every bound, `D₀(r₀)` is the node `0`.** -/
theorem bound_root (c : Ctrl) (hc : S.atomic c = false) {p : Nat} (D₀ : PlG S 1 p)
    (D₁ : PlG S 1 p) (hD : (PLG S).IsBound (PlG.id 1) (A₁ c hc) D₀ D₁) :
    D₀.prnt (.inl 0) = .inl 0 := by
  obtain ⟨_, ⟨_, e₀⟩, ⟨_, e₁⟩⟩ := hD
  exact congrFun (congrArg PlG.prnt (e₀.symm.trans e₁)) (.inl 0)

/-- **No pair sending `r₀` to a root is an IPO** (nor even a bound): so the
    printed Construction 7.11, which sends `r₀ ∈ k′₀` to its class
    `⟨0, r₀⟩ ∈ n`, does not build an IPO. -/
theorem printed_not_ipo (c : Ctrl) (hc : S.atomic c = false) {n : Nat} (C₀ C₁ : PlG S 1 n)
    (y : Fin n) (hy : C₀.prnt (.inl 0) = .inr y) :
    ¬ (PLG S).IsIPO (PlG.id 1) (A₁ c hc) C₀ C₁ := by
  intro ⟨hb, _⟩
  have := bound_root c hc C₀ C₁ hb
  rw [hy] at this
  exact nomatch this

/-- A signature with one non-atomic control. -/
def sig : Sig Unit where
  ar := fun _ => 0
  atomic := fun _ => false
  active := fun _ _ => true

/-- **REFUTED: the printed Construction 7.11.**  There is a consistent pair
    with no barren root whose printed `k′₀` contains a root `r₀` that no IPO
    (no bound) sends to a root. -/
theorem printed_unsound :
    ∃ (A₀ A₁ : PlG sig 1 1), Consistent A₀ A₁ ∧ (∀ r, ¬ Barren A₀ r) ∧ (∀ r, ¬ Barren A₁ r) ∧
      PrintedK A₀ A₁ (fun _ => none) 0 ∧
      ∀ (n : Nat) (C₀ C₁ : PlG sig 1 n) (y : Fin n), C₀.prnt (.inl 0) = .inr y →
        ¬ (PLG sig).IsIPO A₀ A₁ C₀ C₁ := by
  refine ⟨PlG.id 1, A₁ () rfl, consistent () rfl, ?_, ?_, printedK_holds () rfl,
    fun n C₀ C₁ y hy => printed_not_ipo () rfl C₀ C₁ y hy⟩
  · intro r hb
    exact hb (.inl 0) (congrArg Sum.inr (Fin.ext (Nat.lt_one_iff.mp r.isLt).symm))
  · intro r hb
    exact hb (.inr 0) (congrArg Sum.inr (Fin.ext (Nat.lt_one_iff.mp r.isLt).symm))

end Counter

end PlaceIPO

end Bigraph.Concrete

