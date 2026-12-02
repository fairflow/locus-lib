/-
  **The replay of a Case 3 transition** (round 10, Part B, step B5): the
  parameter `d` of a transition of the prime agent `a₀`, with `a₀`
  replaced by another prime agent `a₁`.

  In progress.  So far, for a Case 3 transition (`Data`: a simple rule,
  a discrete parameter `d`, `r₀ = (R ⊗ id_X) ∘ d`, an IPO `L ∘ a₀ = D₀ ∘ r₀`
  for a prime `a₀` meeting `r₀` off `R`, the parent `q` of `a₀`'s top nodes
  in `d`, and a second agent with `L ∘ a₁ = x₁`):
  * `enc`: fresh names for the ports of `a₁`, `N + v + B·i`, recovered for
    `v < B`;
  * the new parameter `d₁` (`sP`, `sL`, `Data.d₁`): the nodes of `a₁` with
    its inner parents and its top nodes under `q`, the nodes of `a₀`
    dropped, every other node of `d` kept; each port of `a₁` on its own
    fresh name, every other port as in `d`; hard (`sP_hard`) and discrete
    (`d₁_discrete`);
  * the new redex `r₁ = (R ⊗ id_{X₁}) ∘ d₁` (`Data.r₁`) and wiring `D₁`
    (`Data.D₁`: `D₀`'s place graph, which has no nodes, `D₀`'s links for
    the names of `R` and of `d` off `a₀`, `L ∘ a₁`'s for the fresh names,
    `a₁`'s edges);
  * **`D₁ ∘ r₁ = L ∘ a₁`** (`Data.comp_D₁`).
  None of this uses linearity.
-/
import Bigraph.Concrete.ParamCase

set_option autoImplicit false

namespace Bigraph.Concrete

namespace Replay

variable {Ctrl : Type} {S : Sig Ctrl}

/-! ## Fresh names for the new agent's ports -/

/-- **The name of port `i` of node `v`**: `N + v + B·i`. -/
def enc (N B v i : Nat) : Nat := N + v + B * i

/-- The names are fresh past `N`. -/
theorem le_enc (N B v i : Nat) : N ≤ enc N B v i := by unfold enc; omega

/-- **The port is recovered from its name**, for `v < B`. -/
theorem enc_inj {N B v i v' i' : Nat} (hv : v < B) (hv' : v' < B)
    (e : enc N B v i = enc N B v' i') : v = v' ∧ i = i' := by
  unfold enc at e
  have e₁ : v + B * i = v' + B * i' := by omega
  have hmod := congrArg (· % B) e₁
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hv'] at hmod
  subst hmod
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) hv
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hB (by omega)⟩

/-- The node of a name. -/
def decV (N B y : Nat) : Nat := (y - N) % B

/-- The port of a name. -/
def decI (N B y : Nat) : Nat := (y - N) / B

theorem decV_enc {N B v i : Nat} (hv : v < B) : decV N B (enc N B v i) = v := by
  unfold decV enc
  rw [show N + v + B * i - N = v + B * i by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]

theorem decI_enc {N B v i : Nat} (hv : v < B) : decI N B (enc N B v i) = i := by
  unfold decI enc
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) hv
  rw [show N + v + B * i - N = v + B * i by omega, Nat.add_mul_div_left _ _ hB,
    Nat.div_eq_of_lt hv, Nat.zero_add]

theorem enc_dec {N B y : Nat} (hy : N ≤ y) : enc N B (decV N B y) (decI N B y) = y := by
  unfold enc decV decI
  have := Nat.mod_add_div (y - N) B
  omega

/-! ## The place graph of the new parameter -/

section Place

variable {n w : Nat} (P : PlG S 0 n) (A₀ A₁ : PlG S 0 w) (q : Nat ⊕ Fin n)

/-- The nodes: those of `A₁`, then those of `P` off `A₀`. -/
def sCtrl (v : Nat) : Option Ctrl := orCtrl A₁.ctrl (offCtrl A₀.ctrl P.ctrl) v

/-- The parents: `A₁`'s inner parents, `q` for its top nodes; `P`'s parents
    for the nodes of `P` off `A₀`. -/
def sPrnt : Fin 0 ⊕ Nat → Nat ⊕ Fin n
  | .inl s => s.elim0
  | .inr v => match A₁.ctrl v with
    | some _ => match A₁.prnt (.inr v) with
      | .inl u => .inl u
      | .inr _ => q
    | none => match A₀.ctrl v with
      | some _ => .inl v
      | none => P.prnt (.inr v)

variable {P A₀ A₁ q}

theorem sCtrl_new {v : Nat} {c : Ctrl} (h : A₁.ctrl v = some c) : sCtrl P A₀ A₁ v = some c :=
  orCtrl_of_some h

theorem sCtrl_gone {v : Nat} {c : Ctrl} (h₁ : A₁.ctrl v = none) (h₀ : A₀.ctrl v = some c) :
    sCtrl P A₀ A₁ v = none := by
  unfold sCtrl; rw [orCtrl_of_none h₁]; unfold offCtrl; rw [h₀]

theorem sCtrl_old {v : Nat} (h₁ : A₁.ctrl v = none) (h₀ : A₀.ctrl v = none) :
    sCtrl P A₀ A₁ v = P.ctrl v := by
  unfold sCtrl; rw [orCtrl_of_none h₁]; unfold offCtrl; rw [h₀]

theorem sPrnt_new_in {v u : Nat} {c : Ctrl} (h : A₁.ctrl v = some c)
    (hp : A₁.prnt (.inr v) = .inl u) : sPrnt P A₀ A₁ q (.inr v) = .inl u := by
  show (match A₁.ctrl v with | some _ => _ | none => _) = _
  rw [h]
  show (match A₁.prnt (.inr v) with | .inl u => _ | .inr _ => _) = _
  rw [hp]

theorem sPrnt_new_top {v : Nat} {c : Ctrl} {k : Fin w} (h : A₁.ctrl v = some c)
    (hp : A₁.prnt (.inr v) = .inr k) : sPrnt P A₀ A₁ q (.inr v) = q := by
  show (match A₁.ctrl v with | some _ => _ | none => _) = _
  rw [h]
  show (match A₁.prnt (.inr v) with | .inl u => _ | .inr _ => _) = _
  rw [hp]

theorem sPrnt_gone {v : Nat} {c : Ctrl} (h₁ : A₁.ctrl v = none) (h₀ : A₀.ctrl v = some c) :
    sPrnt P A₀ A₁ q (.inr v) = .inl v := by
  show (match A₁.ctrl v with | some _ => _ | none => _) = _
  rw [h₁]
  show (match A₀.ctrl v with | some _ => _ | none => _) = _
  rw [h₀]

theorem sPrnt_old {v : Nat} (h₁ : A₁.ctrl v = none) (h₀ : A₀.ctrl v = none) :
    sPrnt P A₀ A₁ q (.inr v) = P.prnt (.inr v) := by
  show (match A₁.ctrl v with | some _ => _ | none => _) = _
  rw [h₁]
  show (match A₀.ctrl v with | some _ => _ | none => _) = _
  rw [h₀]

variable (P A₀ A₁ q)

/-- **The hypotheses of the swap**: `A₁` misses the nodes of `P` off `A₀`;
    `q` is a node of `P` off both agents, of non-atomic control, or a root;
    a node of `P` off `A₀` has its parent off `A₀`. -/
structure Hyp : Prop where
  dis : ∀ v, A₁.ctrl v ≠ none → A₀.ctrl v = none → P.ctrl v = none
  q_node : ∀ u, q = .inl u → P.ctrl u ≠ none ∧ A₀.ctrl u = none ∧ A₁.ctrl u = none
  q_atomic : ∀ u c, q = .inl u → P.ctrl u = some c → S.atomic c = false
  par : ∀ v u, P.ctrl v ≠ none → A₀.ctrl v = none → P.prnt (.inr v) = .inl u → A₀.ctrl u = none

variable {P A₀ A₁ q}

/-- Off `A₀`, a node of `P` is not a node of `A₁`. -/
theorem Hyp.new_none (h : Hyp P A₀ A₁ q) {v : Nat} (hP : P.ctrl v ≠ none)
    (h₀ : A₀.ctrl v = none) : A₁.ctrl v = none := by
  cases e : A₁.ctrl v with
  | none => rfl
  | some c => exact absurd (h.dis v (by rw [e]; exact fun e' => nomatch e') h₀) hP

/-- The depth of `q`'s node, plus one. -/
def qDepth (δP : Nat → Nat) : Nat ⊕ Fin n → Nat
  | .inl u => δP u + 1
  | .inr _ => 0

/-- A depth for the new parameter: `A₁`'s nodes below `q`'s. -/
def sDepth (δP δA : Nat → Nat) (v : Nat) : Nat :=
  match A₁.ctrl v with
  | some _ => qDepth δP q + δA v
  | none => δP v

theorem sDepth_new (δP δA : Nat → Nat) {v : Nat} {c : Ctrl} (h : A₁.ctrl v = some c) :
    sDepth (A₁ := A₁) (q := q) δP δA v = qDepth δP q + δA v := by
  unfold sDepth; rw [h]

theorem sDepth_old (δP δA : Nat → Nat) {v : Nat} (h : A₁.ctrl v = none) :
    sDepth (A₁ := A₁) (q := q) δP δA v = δP v := by
  unfold sDepth; rw [h]

variable (P A₀ A₁ q)

/-- **The place graph of the new parameter.** -/
def sP (h : Hyp P A₀ A₁ q) : PlG S 0 n where
  ctrl := sCtrl P A₀ A₁
  prnt := sPrnt P A₀ A₁ q
  bound := tightBound (sCtrl P A₀ A₁) (P.bound + A₁.bound)
  bound_spec := tightBound_spec _ _ (fun v hv => by
    have h₁ : A₁.ctrl v = none := A₁.bound_spec v (by omega)
    have hP : P.ctrl v = none := P.bound_spec v (by omega)
    cases h₀ : A₀.ctrl v with
    | none => rw [sCtrl_old h₁ h₀, hP]
    | some c => exact sCtrl_gone h₁ h₀)
  bound_tight := tightBound_tight _ _
  junk := fun v hv => by
    cases h₁ : A₁.ctrl v with
    | some c => rw [sCtrl_new h₁] at hv; exact nomatch hv
    | none =>
        cases h₀ : A₀.ctrl v with
        | some c => exact sPrnt_gone h₁ h₀
        | none =>
            rw [sPrnt_old h₁ h₀]
            exact P.junk v (by rw [sCtrl_old h₁ h₀] at hv; exact hv)
  closed := fun w' u hw hp => by
    cases w' with
    | inl s => exact s.elim0
    | inr v =>
        have hv := hw v rfl
        cases h₁ : A₁.ctrl v with
        | some c =>
            cases ha : A₁.prnt (.inr v) with
            | inl u' =>
                rw [sPrnt_new_in h₁ ha] at hp
                cases hp
                have hu : A₁.ctrl u ≠ none :=
                  A₁.closed (.inr v) u (fun y e => by cases e; rw [h₁]; exact fun e => nomatch e) ha
                obtain ⟨c', hc'⟩ := ParamCase.ex_some hu
                show sCtrl P A₀ A₁ u ≠ none
                rw [sCtrl_new hc']; exact fun e => nomatch e
            | inr k =>
                rw [sPrnt_new_top h₁ ha] at hp
                obtain ⟨hPu, h₀u, h₁u⟩ := h.q_node u hp
                show sCtrl P A₀ A₁ u ≠ none
                rw [sCtrl_old h₁u h₀u]; exact hPu
        | none =>
            cases h₀ : A₀.ctrl v with
            | some c => exact absurd (sCtrl_gone h₁ h₀) hv
            | none =>
                have hPv : P.ctrl v ≠ none := by
                  have := hv; change sCtrl P A₀ A₁ v ≠ none at this; rwa [sCtrl_old h₁ h₀] at this
                rw [sPrnt_old h₁ h₀] at hp
                have hPu : P.ctrl u ≠ none :=
                  P.closed (.inr v) u (fun y e => by cases e; exact hPv) hp
                have h₀u := h.par v u hPv h₀ hp
                show sCtrl P A₀ A₁ u ≠ none
                rw [sCtrl_old (h.new_none hPu h₀u) h₀u]; exact hPu
  acyclic := by
    obtain ⟨δP, hδP⟩ := P.acyclic
    obtain ⟨δA, hδA⟩ := A₁.acyclic
    refine ⟨sDepth (A₁ := A₁) (q := q) δP δA, ?_⟩
    intro v u hv hp
    cases h₁ : A₁.ctrl v with
    | some c =>
        rw [sDepth_new δP δA h₁]
        cases ha : A₁.prnt (.inr v) with
        | inl u' =>
            rw [sPrnt_new_in h₁ ha] at hp
            cases hp
            have hu : A₁.ctrl u ≠ none :=
              A₁.closed (.inr v) u (fun y e => by cases e; rw [h₁]; exact fun e => nomatch e) ha
            obtain ⟨c', hc'⟩ := ParamCase.ex_some hu
            have := hδA v u (by rw [h₁]; exact fun e => nomatch e) ha
            rw [sDepth_new δP δA hc']
            omega
        | inr k =>
            rw [sPrnt_new_top h₁ ha] at hp
            obtain ⟨-, -, h₁u⟩ := h.q_node u hp
            rw [sDepth_old δP δA h₁u, hp]
            show δP u < δP u + 1 + δA v
            omega
    | none =>
        rw [sDepth_old δP δA h₁]
        cases h₀ : A₀.ctrl v with
        | some c => exact absurd (sCtrl_gone h₁ h₀) hv
        | none =>
            have hPv : P.ctrl v ≠ none := by
              have := hv; change sCtrl P A₀ A₁ v ≠ none at this; rwa [sCtrl_old h₁ h₀] at this
            rw [sPrnt_old h₁ h₀] at hp
            have hPu : P.ctrl u ≠ none := P.closed (.inr v) u (fun y e => by cases e; exact hPv) hp
            have h₁u := h.new_none hPu (h.par v u hPv h₀ hp)
            rw [sDepth_old δP δA h₁u]
            exact hδP v u hPv hp
  atomic := fun w' u c hw hp hc => by
    cases w' with
    | inl s => exact s.elim0
    | inr v =>
        have hv := hw v rfl
        cases h₁ : A₁.ctrl v with
        | some c₁ =>
            cases ha : A₁.prnt (.inr v) with
            | inl u' =>
                rw [sPrnt_new_in h₁ ha] at hp
                cases hp
                have hu : A₁.ctrl u ≠ none :=
                  A₁.closed (.inr v) u (fun y e => by cases e; rw [h₁]; exact fun e => nomatch e) ha
                obtain ⟨c', hc'⟩ := ParamCase.ex_some hu
                change sCtrl P A₀ A₁ u = some c at hc
                rw [sCtrl_new hc'] at hc
                cases hc
                exact A₁.atomic (.inr v) u _ (fun y e => by cases e; rw [h₁]; exact fun e => nomatch e)
                  ha hc'
            | inr k =>
                rw [sPrnt_new_top h₁ ha] at hp
                obtain ⟨-, h₀u, h₁u⟩ := h.q_node u hp
                change sCtrl P A₀ A₁ u = some c at hc
                rw [sCtrl_old h₁u h₀u] at hc
                exact h.q_atomic u c hp hc
        | none =>
            cases h₀ : A₀.ctrl v with
            | some c₀ => exact absurd (sCtrl_gone h₁ h₀) hv
            | none =>
                have hPv : P.ctrl v ≠ none := by
                  have := hv; change sCtrl P A₀ A₁ v ≠ none at this; rwa [sCtrl_old h₁ h₀] at this
                rw [sPrnt_old h₁ h₀] at hp
                have hPu : P.ctrl u ≠ none :=
                  P.closed (.inr v) u (fun y e => by cases e; exact hPv) hp
                have h₀u := h.par v u hPv h₀ hp
                change sCtrl P A₀ A₁ u = some c at hc
                rw [sCtrl_old (h.new_none hPu h₀u) h₀u] at hc
                exact P.atomic (.inr v) u c (fun y e => by cases e; exact hPv) hp hc


variable {P A₀ A₁ q}

/-- **The new parameter is hard**, when `P` and `A₁` are, given that `A₀`
    sits in `P` with its inner parents and its top nodes under `q`: a root
    or node barren in `sP` would be barren in `P`, or else hold only top
    nodes of `A₀`, so `q` would be it and `A₁`'s root would be barren. -/
theorem sP_hard (h : Hyp P A₀ A₁ q) (hP : P.Hard) (hA : A₁.Hard)
    (hAin : ∀ v u, A₀.ctrl v ≠ none → A₀.prnt (.inr v) = .inl u → P.prnt (.inr v) = .inl u)
    (hAtop : ∀ t (k : Fin w), A₀.ctrl t ≠ none → A₀.prnt (.inr t) = .inr k →
      P.prnt (.inr t) = q) :
    (sP P A₀ A₁ q h).Hard := by
  -- a root of `A₁` is barren when `q` is barren in `sP`
  have rootA : ∀ (k : Fin w) (x : Nat ⊕ Fin n), q = x → (sP P A₀ A₁ q h).Barren x →
      A₁.Barren (.inr k) := by
    intro k x hq hb w'' hw'' hp''
    cases w'' with
    | inl s => exact s.elim0
    | inr t =>
        obtain ⟨c, hc⟩ := ParamCase.ex_some (hw'' t rfl)
        refine hb (.inr t) (fun y e => by
          cases e; show sCtrl P A₀ A₁ t ≠ none; rw [sCtrl_new hc]; exact fun e => nomatch e) ?_
        show sPrnt P A₀ A₁ q (.inr t) = x
        rw [sPrnt_new_top hc hp'', hq]
  refine ⟨fun ρ hb => hP.1 ρ (fun w' hw hp => ?_), fun u c hc hat hb => ?_⟩
  · cases w' with
    | inl s => exact s.elim0
    | inr v =>
        have hPv := hw v rfl
        cases h₀ : A₀.ctrl v with
        | none =>
            have h₁ := h.new_none hPv h₀
            refine hb (.inr v) (fun y e => by
              cases e; show sCtrl P A₀ A₁ v ≠ none; rw [sCtrl_old h₁ h₀]; exact hPv) ?_
            show sPrnt P A₀ A₁ q (.inr v) = _
            rw [sPrnt_old h₁ h₀, hp]
        | some c₀ =>
            have hA₀v : A₀.ctrl v ≠ none := by rw [h₀]; exact fun e => nomatch e
            cases ha : A₀.prnt (.inr v) with
            | inl u => rw [hAin v u hA₀v ha] at hp; exact nomatch hp
            | inr k =>
                have hq : q = .inr ρ := (hAtop v k hA₀v ha).symm.trans hp
                exact hA.1 k (rootA k (.inr ρ) hq hb)
  · change sCtrl P A₀ A₁ u = some c at hc
    cases h₁ : A₁.ctrl u with
    | some c₁ =>
        rw [sCtrl_new h₁] at hc
        cases hc
        refine hA.2 u _ h₁ hat (fun w'' hw'' hp'' => ?_)
        cases w'' with
        | inl s => exact s.elim0
        | inr t =>
            obtain ⟨ct, hct⟩ := ParamCase.ex_some (hw'' t rfl)
            refine hb (.inr t) (fun y e => by
              cases e; show sCtrl P A₀ A₁ t ≠ none; rw [sCtrl_new hct]; exact fun e => nomatch e) ?_
            exact sPrnt_new_in hct hp''
    | none =>
        cases h₀ : A₀.ctrl u with
        | some c₀ => rw [sCtrl_gone h₁ h₀] at hc; exact nomatch hc
        | none =>
            rw [sCtrl_old h₁ h₀] at hc
            refine hP.2 u c hc hat (fun w' hw hp => ?_)
            cases w' with
            | inl s => exact s.elim0
            | inr v =>
                have hPv := hw v rfl
                cases h₀v : A₀.ctrl v with
                | none =>
                    have h₁v := h.new_none hPv h₀v
                    refine hb (.inr v) (fun y e => by
                      cases e; show sCtrl P A₀ A₁ v ≠ none; rw [sCtrl_old h₁v h₀v]; exact hPv) ?_
                    show sPrnt P A₀ A₁ q (.inr v) = _
                    rw [sPrnt_old h₁v h₀v, hp]
                | some c₀ =>
                    have hA₀v : A₀.ctrl v ≠ none := by rw [h₀v]; exact fun e => nomatch e
                    cases ha : A₀.prnt (.inr v) with
                    | inl u' =>
                        rw [hAin v u' hA₀v ha] at hp
                        cases hp
                        have := A₀.closed (.inr v) u (fun y e => by cases e; exact hA₀v) ha
                        exact this h₀
                    | inr k =>
                        have hq : q = .inl u := (hAtop v k hA₀v ha).symm.trans hp
                        exact hA.1 k (rootA k (.inl u) hq hb)

end Place


/-! ## Arities -/

/-- The largest arity among the nodes below `k`. -/
def arMax (ctrl : Nat → Option Ctrl) : Nat → Nat
  | 0 => 0
  | k + 1 => max (arMax ctrl k) (match ctrl k with | some c => S.ar c | none => 0)

/-- A node below `k` has arity at most `arMax k`. -/
theorem ar_le_arMax (ctrl : Nat → Option Ctrl) {v : Nat} {c : Ctrl} (h : ctrl v = some c) :
    ∀ {k : Nat}, v < k → S.ar c ≤ arMax (S := S) ctrl k
  | 0, hv => absurd hv (Nat.not_lt_zero _)
  | k + 1, hv => by
      show S.ar c ≤ max (arMax ctrl k) (match ctrl k with | some c => S.ar c | none => 0)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | hv
      · exact Nat.le_trans (ar_le_arMax ctrl h hv) (Nat.le_max_left _ _)
      · subst hv
        rw [h]
        exact Nat.le_max_right _ _

/-! ## The link graph of the new parameter -/

section Link

variable {n w : Nat} {Y : NSet} (P : PlG S 0 n) (dL : LiG S NSet.empty Y) (A₀ A₁ : PlG S 0 w)
  (N B : Nat)

/-- **The names of `d` owned by a port of `A₀`.** -/
def owned (y : Nat) : Bool :=
  (List.range P.bound).any fun v => (A₀.ctrl v).isSome &&
    (List.range (match dL.ctrl v with | some c => S.ar c | none => 0)).any fun i =>
      decide (dL.link (.port v i) = some (.name y))

/-- **The fresh names of `A₁`'s ports.** -/
def isNew (y : Nat) : Bool :=
  decide (N ≤ y) && match A₁.ctrl (decV N B y) with
    | some c => decide (decI N B y < S.ar c)
    | none => false

/-- The names of the new parameter: `d`'s not owned by `A₀`, and `A₁`'s fresh ones. -/
def nameTest (y : Nat) : Bool := (Y.mem y && !owned P dL A₀ y) || isNew A₁ N B y

theorem nameTest_bound (hB : 0 < B) :
    ∀ y, Y.bound + N + B * (arMax (S := S) A₁.ctrl B + 1) ≤ y → nameTest P dL A₀ A₁ N B y = false := by
  intro y hy
  unfold nameTest
  rw [Y.bound_spec y (by omega), Bool.false_and, Bool.false_or]
  unfold isNew
  cases hN : decide (N ≤ y) with
  | false => rfl
  | true =>
      rw [Bool.true_and]
      cases hc : A₁.ctrl (decV N B y) with
      | none => rfl
      | some c =>
          show decide (decI N B y < S.ar c) = false
          refine decide_eq_false (fun hi => ?_)
          have hNy : N ≤ y := of_decide_eq_true hN
          have hv : decV N B y < B := Nat.mod_lt _ hB
          have har := ar_le_arMax (S := S) A₁.ctrl hc hv
          have e := enc_dec (B := B) hNy
          unfold enc at e
          have h1 : B * decI N B y ≤ B * arMax (S := S) A₁.ctrl B :=
            Nat.mul_le_mul_left B (by omega)
          have h2 : B * (arMax (S := S) A₁.ctrl B + 1) = B * arMax (S := S) A₁.ctrl B + B :=
            Nat.mul_succ B _
          omega

/-- **The outer names of the new parameter.** -/
def names₁ (hB : 0 < B) : NSet :=
  NSet.ofTest (nameTest P dL A₀ A₁ N B) (Y.bound + N + B * (arMax (S := S) A₁.ctrl B + 1))
    (nameTest_bound P dL A₀ A₁ N B hB)

/-- The links of the new parameter: a port of `A₁` to its fresh name, a port
    of `d` off `A₀` as in `d`. -/
def sLink : Pt → Option Lk
  | .name _ => none
  | .port v i => match A₁.ctrl v with
    | some c => if i < S.ar c then some (.name (enc N B v i)) else none
    | none => match A₀.ctrl v with
      | some _ => none
      | none => dL.link (.port v i)

variable {P dL A₀ A₁ N B}

theorem sLink_new {v i : Nat} {c : Ctrl} (h : A₁.ctrl v = some c) (hi : i < S.ar c) :
    sLink dL A₀ A₁ N B (.port v i) = some (.name (enc N B v i)) := by
  show (match A₁.ctrl v with | some c => _ | none => _) = _
  rw [h]
  exact if_pos hi

theorem sLink_new_out {v i : Nat} {c : Ctrl} (h : A₁.ctrl v = some c) (hi : ¬ i < S.ar c) :
    sLink dL A₀ A₁ N B (.port v i) = none := by
  show (match A₁.ctrl v with | some c => _ | none => _) = _
  rw [h]
  exact if_neg hi

theorem sLink_gone {v i : Nat} {c : Ctrl} (h₁ : A₁.ctrl v = none) (h₀ : A₀.ctrl v = some c) :
    sLink dL A₀ A₁ N B (.port v i) = none := by
  show (match A₁.ctrl v with | some c => _ | none => _) = _
  rw [h₁]
  show (match A₀.ctrl v with | some _ => _ | none => _) = _
  rw [h₀]

theorem sLink_old {v i : Nat} (h₁ : A₁.ctrl v = none) (h₀ : A₀.ctrl v = none) :
    sLink dL A₀ A₁ N B (.port v i) = dL.link (.port v i) := by
  show (match A₁.ctrl v with | some c => _ | none => _) = _
  rw [h₁]
  show (match A₀.ctrl v with | some _ => _ | none => _) = _
  rw [h₀]

/-- **The hypotheses on names**: `d` is discrete, its controls are its place
    graph's, the fresh names lie past `Y`, and `B` bounds `A₁`'s nodes. -/
structure NHyp (hB : 0 < B) : Prop where
  ctrl : P.ctrl = dL.ctrl
  edge : ∀ e, dL.edge e = false
  uniq : ∀ y p q, dL.link p = some (.name y) → dL.link q = some (.name y) → p = q
  exist : ∀ y, Y.mem y = true → ∃ p, dL.link p = some (.name y)
  fresh : Y.bound ≤ N
  nodes : ∀ v, A₁.ctrl v ≠ none → v < B
  a₀ : ∀ v, A₀.ctrl v ≠ none → P.ctrl v ≠ none

/-- A port of `d` linked to `y` on a node of `A₀` makes `y` owned. -/
theorem owned_of {hB : 0 < B} (hn : NHyp (P := P) (dL := dL) (A₀ := A₀) (A₁ := A₁) (N := N) hB)
    {v i y : Nat} (h₀ : A₀.ctrl v ≠ none) (hl : dL.link (.port v i) = some (.name y)) :
    owned P dL A₀ y = true := by
  have hPv := hn.a₀ v h₀
  have hd : (dL.link (.port v i)).isSome = true := by rw [hl]; rfl
  rw [dL.dom_port] at hd
  obtain ⟨c, hc⟩ := ParamCase.ex_some (show dL.ctrl v ≠ none by rw [← hn.ctrl]; exact hPv)
  have hi : i < S.ar c := by
    unfold portB at hd; rw [hc] at hd; exact of_decide_eq_true hd
  unfold owned
  rw [List.any_eq_true]
  refine ⟨v, List.mem_range.mpr ?_, ?_⟩
  · cases Nat.lt_or_ge v P.bound with
    | inl h => exact h
    | inr h => exact absurd (P.bound_spec v h) hPv
  · obtain ⟨c₀, hc₀⟩ := ParamCase.ex_some h₀
    rw [hc₀, hc]
    show (true && _) = true
    rw [Bool.true_and, List.any_eq_true]
    exact ⟨i, List.mem_range.mpr hi, decide_eq_true hl⟩

variable (P dL A₀ A₁ N B)

/-- **The link graph of the new parameter.** -/
def sL (hB : 0 < B) (hn : NHyp (P := P) (dL := dL) (A₀ := A₀) (A₁ := A₁) (N := N) hB) :
    LiG S NSet.empty (NSet.empty.union (names₁ P dL A₀ A₁ N B hB)) where
  ctrl := sCtrl P A₀ A₁
  edge := fun _ => false
  link := sLink dL A₀ A₁ N B
  bound := tightB (fun v => (sCtrl P A₀ A₁ v).isSome || false) (P.bound + A₁.bound)
  bound_spec := tightB_spec _ _ (fun v hv => by
    have h₁ : A₁.ctrl v = none := A₁.bound_spec v (by omega)
    have hP : P.ctrl v = none := P.bound_spec v (by omega)
    cases h₀ : A₀.ctrl v with
    | none => rw [sCtrl_old h₁ h₀, hP]; rfl
    | some c => rw [sCtrl_gone h₁ h₀]; rfl)
  bound_tight := tightB_tight _ _
  node_edge := fun _ _ => rfl
  dom_name := fun _ => rfl
  dom_port := fun v i => by
    cases h₁ : A₁.ctrl v with
    | some c =>
        unfold portB
        rw [sCtrl_new h₁]
        show _ = decide (i < S.ar c)
        by_cases hi : i < S.ar c
        · rw [sLink_new h₁ hi, decide_eq_true hi]; rfl
        · rw [sLink_new_out h₁ hi, decide_eq_false hi]; rfl
    | none =>
        cases h₀ : A₀.ctrl v with
        | some c =>
            unfold portB
            rw [sLink_gone h₁ h₀, sCtrl_gone h₁ h₀]
            rfl
        | none =>
            rw [sLink_old h₁ h₀, dL.dom_port]
            unfold portB
            rw [sCtrl_old h₁ h₀, hn.ctrl]
  cod_edge := fun p e hp => by
    cases p with
    | name x => exact nomatch hp
    | port v i =>
        cases h₁ : A₁.ctrl v with
        | some c =>
            by_cases hi : i < S.ar c
            · rw [sLink_new h₁ hi] at hp; exact nomatch hp
            · rw [sLink_new_out h₁ hi] at hp; exact nomatch hp
        | none =>
            cases h₀ : A₀.ctrl v with
            | some c => rw [sLink_gone h₁ h₀] at hp; exact nomatch hp
            | none =>
                rw [sLink_old h₁ h₀] at hp
                have := dL.cod_edge _ _ hp
                rw [hn.edge e] at this
                exact nomatch this
  cod_name := fun p y hp => by
    show (false || nameTest P dL A₀ A₁ N B y) = true
    rw [Bool.false_or]
    unfold nameTest
    cases p with
    | name x => exact nomatch hp
    | port v i =>
        cases h₁ : A₁.ctrl v with
        | some c =>
            by_cases hi : i < S.ar c
            · rw [sLink_new h₁ hi] at hp
              cases hp
              have hv := hn.nodes v (by rw [h₁]; exact fun e => nomatch e)
              have hnew : isNew A₁ N B (enc N B v i) = true := by
                unfold isNew
                rw [decide_eq_true (le_enc N B v i), Bool.true_and, decV_enc hv, h₁, decI_enc hv]
                exact decide_eq_true hi
              rw [hnew, Bool.or_true]
            · rw [sLink_new_out h₁ hi] at hp; exact nomatch hp
        | none =>
            cases h₀ : A₀.ctrl v with
            | some c => rw [sLink_gone h₁ h₀] at hp; exact nomatch hp
            | none =>
                rw [sLink_old h₁ h₀] at hp
                have hY : Y.mem y = true := dL.cod_name _ _ hp
                have hown : owned P dL A₀ y = false := by
                  cases ho : owned P dL A₀ y with
                  | false => rfl
                  | true =>
                      exfalso
                      unfold owned at ho
                      rw [List.any_eq_true] at ho
                      obtain ⟨v', -, hv'⟩ := ho
                      rw [Bool.and_eq_true] at hv'
                      obtain ⟨h₀', hi'⟩ := hv'
                      rw [List.any_eq_true] at hi'
                      obtain ⟨i', -, hl'⟩ := hi'
                      have e := hn.uniq y _ _ hp (of_decide_eq_true hl')
                      cases e
                      rw [h₀] at h₀'
                      exact nomatch h₀'
                rw [hY, hown]
                rfl

end Link


/-! ## The new parameter -/

section Param

variable {n w : Nat} {Y : NSet} (P : PlG S 0 n) (dL : LiG S NSet.empty Y) (A₀ A₁ : PlG S 0 w)
  (q : Nat ⊕ Fin n) (N B : Nat)

/-- **The new parameter**, as a bigraph `ε → ⟨n, X₁⟩`. -/
def sBig (h : Hyp P A₀ A₁ q) (hB : 0 < B)
    (hn : NHyp (P := P) (dL := dL) (A₀ := A₀) (A₁ := A₁) (N := N) hB) :
    Big S Face.origin ⟨n, NSet.empty.union (names₁ P dL A₀ A₁ N B hB)⟩ :=
  ⟨sP P A₀ A₁ q h, sL P dL A₀ A₁ N B hB hn, rfl⟩

variable {P dL A₀ A₁ q N B}

/-- A name of `Y` lies below its bound. -/
theorem lt_of_mem {y : Nat} (hy : Y.mem y = true) : y < Y.bound := by
  cases Nat.lt_or_ge y Y.bound with
  | inl h => exact h
  | inr h => rw [Y.bound_spec y h] at hy; exact nomatch hy

/-- **The new parameter is discrete**: no edges, and each of its names is
    linked by exactly one port, `d`'s own port for a name of `d` not owned
    by `A₀`, the port it names for a fresh name. -/
theorem sBig_discrete (h : Hyp P A₀ A₁ q) (hB : 0 < B)
    (hn : NHyp (P := P) (dL := dL) (A₀ := A₀) (A₁ := A₁) (N := N) hB) :
    (sBig P dL A₀ A₁ q N B h hB hn).Discrete := by
  refine ⟨fun _ => rfl, fun y hy => ?_⟩
  change (false || nameTest P dL A₀ A₁ N B y) = true at hy
  rw [Bool.false_or] at hy
  unfold nameTest at hy
  change ∃ p, sLink dL A₀ A₁ N B p = some (.name y) ∧
    ∀ q', sLink dL A₀ A₁ N B q' = some (.name y) → q' = p
  -- a port of `d` off both agents, linked to `y ∈ Y`, is the only one
  have uniq_old : ∀ (p : Pt), dL.link p = some (.name y) →
      ∀ q', sLink dL A₀ A₁ N B q' = some (.name y) → q' = p := by
    intro p hp q' hq'
    have hY := dL.cod_name _ _ hp
    have hyN : y < N := Nat.lt_of_lt_of_le (lt_of_mem hY) hn.fresh
    cases q' with
    | name x => exact nomatch hq'
    | port v i =>
        cases h₁ : A₁.ctrl v with
        | some c =>
            by_cases hi : i < S.ar c
            · rw [sLink_new h₁ hi] at hq'
              cases hq'
              exact absurd (le_enc N B v i) (Nat.not_le.mpr hyN)
            · rw [sLink_new_out h₁ hi] at hq'; exact nomatch hq'
        | none =>
            cases h₀ : A₀.ctrl v with
            | some c => rw [sLink_gone h₁ h₀] at hq'; exact nomatch hq'
            | none => rw [sLink_old h₁ h₀] at hq'; exact hn.uniq y _ _ hq' hp
  rcases Bool.or_eq_true _ _ |>.mp hy with hy | hy
  · rw [Bool.and_eq_true] at hy
    obtain ⟨hY, hown⟩ := hy
    obtain ⟨p, hp⟩ := hn.exist y hY
    cases p with
    | name x =>
        have := dL.dom_name x
        rw [hp] at this
        exact nomatch this
    | port v i =>
        have hd : (dL.link (.port v i)).isSome = true := by rw [hp]; rfl
        rw [dL.dom_port] at hd
        have hPv : P.ctrl v ≠ none := by
          rw [hn.ctrl]; intro e; unfold portB at hd; rw [e] at hd; exact nomatch hd
        have h₀ : A₀.ctrl v = none := by
          cases e : A₀.ctrl v with
          | none => rfl
          | some c =>
              have := owned_of hn (by rw [e]; exact fun e => nomatch e) hp
              rw [this] at hown
              exact nomatch hown
        have h₁ := h.new_none hPv h₀
        exact ⟨.port v i, (sLink_old h₁ h₀).trans hp, uniq_old _ hp⟩
  · unfold isNew at hy
    rw [Bool.and_eq_true] at hy
    obtain ⟨hNy, hy⟩ := hy
    have hNy' : N ≤ y := of_decide_eq_true hNy
    cases hc : A₁.ctrl (decV N B y) with
    | none => rw [hc] at hy; exact nomatch hy
    | some c =>
        rw [hc] at hy
        have hi : decI N B y < S.ar c := of_decide_eq_true hy
        have e := enc_dec (B := B) hNy'
        refine ⟨.port (decV N B y) (decI N B y), by rw [sLink_new hc hi, e], ?_⟩
        intro q' hq'
        cases q' with
        | name x => exact nomatch hq'
        | port v i =>
            cases h₁ : A₁.ctrl v with
            | some c' =>
                by_cases hi' : i < S.ar c'
                · rw [sLink_new h₁ hi'] at hq'
                  have e' : enc N B v i = enc N B (decV N B y) (decI N B y) := by
                    rw [e]; exact Option.some.inj hq' |> fun h => by cases h; rfl
                  obtain ⟨rfl, rfl⟩ := enc_inj (hn.nodes v (by rw [h₁]; exact fun e => nomatch e))
                    (Nat.mod_lt _ hB) e'
                  rfl
                · rw [sLink_new_out h₁ hi'] at hq'; exact nomatch hq'
            | none =>
                cases h₀ : A₀.ctrl v with
                | some c₀ => rw [sLink_gone h₁ h₀] at hq'; exact nomatch hq'
                | none =>
                    rw [sLink_old h₁ h₀] at hq'
                    have hY := dL.cod_name _ _ hq'
                    exact absurd (Nat.lt_of_lt_of_le (lt_of_mem hY) hn.fresh) (Nat.not_lt.mpr hNy')

end Param


/-! ## A Case 3 transition, and its replay -/

section Case3

variable {I K : Face} {ρ : PRule S} {X : NSet} {hX : ρ.J.names.Disjoint X}
  {d : BigH S Face.origin (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩)}
  {r₀ : BigH S Face.origin (Face.tensor ρ.J ⟨0, X⟩)} {a₀ a₁ : BigH S Face.origin I}
  {L : BigH S I K} {D₀ : BigH S (Face.tensor ρ.J ⟨0, X⟩) K} {x₀ x₁ : BigH S Face.origin K}
  {q : Nat ⊕ Fin (ρ.m + 0)}

variable (ρ X hX d r₀ a₀ a₁ L D₀ x₀ x₁ q) in
/-- **A Case 3 transition, with a second agent**: a simple rule `ρ`, a
    discrete parameter `d`, the ground redex `r₀ = (R ⊗ id_X) ∘ d`, an IPO
    `L ∘ a₀ = D₀ ∘ r₀ = x₀` for a prime agent `a₀` with no node of `R`
    meeting `r₀`, the parent `q` in `d` of `a₀`'s top nodes, and a second
    agent `a₁` with `L ∘ a₁ = x₁`. -/
structure Data : Prop where
  simple : Simple ρ.R
  disc : d.big.Discrete
  hr : (BIGH S).Comp (ρ.redexX X hX) d r₀
  ipo : (BIGH S).IsIPO a₀ r₀ L D₀
  hLa₀ : (BIGH S).Comp L a₀ x₀
  hDr : (BIGH S).Comp D₀ r₀ x₀
  hLa₁ : (BIGH S).Comp L a₁ x₁
  prime : I.width = 1
  ne : ∀ v, a₀.big.P.ctrl v ≠ none → ρ.R.big.P.ctrl v = none
  ov : ∃ v, a₀.big.P.ctrl v ≠ none ∧ r₀.big.P.ctrl v ≠ none
  qtop : ∀ t (k : Fin I.width), a₀.big.P.ctrl t ≠ none → a₀.big.P.prnt (.inr t) = .inr k →
    d.big.P.prnt (.inr t) = q
  qnode : ∀ n, q = .inl n → d.big.P.ctrl n ≠ none ∧ a₀.big.P.ctrl n = none

namespace Data

variable (h : Data ρ X hX d r₀ a₀ a₁ L D₀ x₀ x₁ q)
include h

/-- The square is a Case 3 square. -/
theorem shape : ParamCase.Shape a₀ (ρ.redexX X hX) d r₀ L D₀ where
  hr := h.hr
  ipo := h.ipo
  prime := h.prime
  guard := PRule.redexX_guard X hX h.simple
  sib := PRule.redexX_sib X hX h.simple
  ne := fun v hv => (PRule.redexX_ctrl ρ X hX v).trans (h.ne v hv)
  ov := h.ov

/-- A node of `x₀` off `a₀` is a node of `L`. -/
theorem L_of_x₀ {v : Nat} (hx : x₀.big.P.ctrl v ≠ none) (h₀ : a₀.big.P.ctrl v = none) :
    L.big.P.ctrl v ≠ none := by
  have e : x₀.big.P.ctrl v = PlG.compCtrl L.big.P a₀.big.P v :=
    congrArg (fun P => PlG.ctrl P v) (ParamCase.Shape.xP_La h.hLa₀)
  rwa [e, PlG.compCtrl_of_none _ _ h₀] at hx

/-- A node of `r₀` is a node of `x₀`. -/
theorem x₀_of_r₀ {v : Nat} (hr : r₀.big.P.ctrl v ≠ none) : x₀.big.P.ctrl v ≠ none := by
  obtain ⟨c, hc⟩ := ParamCase.ex_some hr
  have e : x₀.big.P.ctrl v = PlG.compCtrl D₀.big.P r₀.big.P v :=
    congrArg (fun P => PlG.ctrl P v) (ParamCase.Shape.xP_Dr h.hDr)
  rw [e, PlG.compCtrl_of_some _ _ hc]; exact fun e => nomatch e

/-- A node of `d` off `a₀` is a node of `L`. -/
theorem L_of_d {v : Nat} (hd : d.big.P.ctrl v ≠ none) (h₀ : a₀.big.P.ctrl v = none) :
    L.big.P.ctrl v ≠ none := by
  obtain ⟨c, hc⟩ := ParamCase.ex_some hd
  exact h.L_of_x₀ (h.x₀_of_r₀ (by rw [h.shape.r_ctrl_d hc]; exact fun e => nomatch e)) h₀

/-- `a₁` misses the nodes of `L`. -/
theorem a₁_off_L {v : Nat} (h₁ : a₁.big.P.ctrl v ≠ none) (hL : L.big.P.ctrl v ≠ none) : False :=
  Big.disjointP h.hLa₁.1 v ⟨h₁, hL⟩

/-- `a₀` misses the nodes of `L`. -/
theorem a₀_off_L {v : Nat} (h₀ : a₀.big.P.ctrl v ≠ none) (hL : L.big.P.ctrl v ≠ none) : False :=
  Big.disjointP h.hLa₀.1 v ⟨h₀, hL⟩

/-- **The hypotheses of the swap hold.** -/
theorem hyp : Hyp d.big.P a₀.big.P a₁.big.P q where
  dis := fun v h₁ h₀ => by
    cases e : d.big.P.ctrl v with
    | none => rfl
    | some c => exact (h.a₁_off_L h₁ (h.L_of_d (by rw [e]; exact fun e => nomatch e) h₀)).elim
  q_node := fun u hu => by
    obtain ⟨hd, h₀⟩ := h.qnode u hu
    refine ⟨hd, h₀, ?_⟩
    cases e : a₁.big.P.ctrl u with
    | none => rfl
    | some c => exact (h.a₁_off_L (by rw [e]; exact fun e => nomatch e) (h.L_of_d hd h₀)).elim
  q_atomic := fun u c hu hc => by
    obtain ⟨u₀, hau₀, hru₀⟩ := h.ov
    obtain ⟨k₀, hk₀⟩ := EngagedPrime.rootOf_node hau₀
    obtain ⟨t, k, ht, hpt, -⟩ := h.shape.exists_top_r h.hLa₀ h.hDr _ _ hk₀ u₀ rfl hau₀ hru₀
    have hq := h.qtop t k ht hpt
    rw [hu] at hq
    exact d.big.P.atomic (.inr t) u c (fun y e => by cases e; exact h.shape.a_in_d h.hLa₀ h.hDr ht)
      hq hc
  par := fun v u hd h₀ hp => by
    obtain ⟨c, hc⟩ := ParamCase.ex_some hd
    have hLv := h.L_of_d hd h₀
    -- in `x₀`, `v`'s parent is `L`'s, and `r₀`'s read through `D₀`
    have e₁ : x₀.big.P.prnt (.inr v) = L.big.P.prnt (.inr v) := by
      rw [ParamCase.Shape.xP_La h.hLa₀]; exact PlG.compPrnt_of_none _ _ h₀
    have e₂ : x₀.big.P.prnt (.inr v) = .inl u :=
      ((h.shape.x_prnt_r h.hLa₀ h.hDr (h.shape.r_ctrl_d hc)).trans
        (congrArg (PlG.lift D₀.big.P) (h.shape.r_prnt_d hc))).trans
        ((congrArg (fun z => PlG.lift D₀.big.P (PlG.lift (ρ.redexX X hX).big.P z)) hp).trans rfl)
    have e₃ : L.big.P.prnt (.inr v) = .inl u := e₁.symm.trans e₂
    have hLu : L.big.P.ctrl u ≠ none := L.big.P.closed (.inr v) u (fun y e => by cases e; exact hLv) e₃
    cases e : a₀.big.P.ctrl u with
    | none => rfl
    | some c' => exact (h.a₀_off_L (by rw [e]; exact fun e => nomatch e) hLu).elim

/-- The bound past which the fresh names lie: past `X` and the names of `J`. -/
def N₁ : Nat := (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩).names.bound + ρ.J.names.bound

omit h in
/-- A bound on the nodes of `a₁`, positive. -/
def B₁ (a₁ : BigH S Face.origin I) : Nat := a₁.big.P.bound + 1

/-- **The hypotheses on names hold.** -/
theorem nhyp : NHyp (P := d.big.P) (dL := d.big.L) (A₀ := a₀.big.P) (A₁ := a₁.big.P)
    (N := Data.N₁ (ρ := ρ) (X := X)) (B := Data.B₁ a₁) (Nat.succ_pos _) where
  ctrl := d.big.ctrl_eq
  edge := h.disc.1
  uniq := fun y p q' hp hq => by
    obtain ⟨p₀, -, hu⟩ := h.disc.2 y (d.big.L.cod_name _ _ hp)
    exact (hu p hp).trans (hu q' hq).symm
  exist := fun y hy => by
    obtain ⟨p, hp, -⟩ := h.disc.2 y hy
    exact ⟨p, hp⟩
  fresh := by unfold N₁; omega
  nodes := fun v hv => by
    unfold B₁
    cases Nat.lt_or_ge v a₁.big.P.bound with
    | inl hl => omega
    | inr hl => exact absurd (a₁.big.P.bound_spec v hl) hv
  a₀ := fun v hv => h.shape.a_in_d h.hLa₀ h.hDr hv


/-- `r₀` is open: `R` is, and `d` is discrete. -/
theorem r₀_open : r₀.big.IsOpen := fun e => by
  have e₁ : r₀.big.L.edge e = (d.big.L.edge e || (ρ.redexX X hX).big.L.edge e) :=
    congrArg (fun L => LiG.edge L e) (congrArg Big.L h.hr.2)
  rw [e₁, h.disc.1 e, PRule.redexX_edge, h.simple.isOpen e]
  rfl

/-- **`L` is open** (TR-580 Prop 13.2 (3)). -/
theorem L_open : L.big.IsOpen := isOpen_of_ipoH h.ipo h.r₀_open

/-- `D₀` has no nodes. -/
theorem D₀_none (v : Nat) : D₀.big.L.ctrl v = none := by
  rw [← D₀.big.ctrl_eq]; exact h.shape.D_nodeless h.hLa₀ h.hDr v

/-- **A name of `R` or of `d` off `a₀` is a name for `D₀`**: some port of
    `L` is linked to it in `r₀`, and `D₀` sends it where `L` links that
    port, a name since `L` is open. -/
theorem frame {z : Nat}
    (hz : (ρ.J.names.mem z || ((Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩).names.mem z &&
      !owned d.big.P d.big.L a₀.big.P z)) = true) :
    ∃ y, D₀.big.L.link (.name z) = some (.name y) := by
  have hrL : r₀.big.L = (ρ.redexX X hX).big.L.comp d.big.L h.hr.1 := congrArg Big.L h.hr.2
  -- a port of `r₀` off `a₀`, linked to `z`
  obtain ⟨v, i, hrv, h₀, hl⟩ : ∃ v i, r₀.big.P.ctrl v ≠ none ∧ a₀.big.P.ctrl v = none ∧
      r₀.big.L.link (.port v i) = some (.name z) := by
    rcases Bool.or_eq_true _ _ |>.mp hz with hJ | hX'
    · obtain ⟨p, hp⟩ := h.simple.noIdleNames z hJ
      cases p with
      | name x =>
          have := ρ.R.big.L.dom_name x
          rw [hp] at this
          exact nomatch this
      | port v i =>
          have hRv : ρ.R.big.L.ctrl v ≠ none := by
            intro e
            have := ρ.R.big.L.dom_port v i
            rw [hp] at this
            unfold portB at this
            rw [e] at this
            exact nomatch this
          obtain ⟨c, hc⟩ := ParamCase.ex_some hRv
          have hdv : d.big.L.ctrl v = none := by
            cases e : d.big.L.ctrl v with
            | none => rfl
            | some c' =>
                refine (h.hr.1 v ⟨?_, ?_⟩).elim
                · show ((d.big.L.ctrl v).isSome || _) = true; rw [e]; rfl
                · show (((ρ.redexX X hX).big.L.ctrl v).isSome || _) = true
                  rw [← (ρ.redexX X hX).big.ctrl_eq, PRule.redexX_ctrl, ρ.R.big.ctrl_eq, hc]
                  rfl
          have hRP : ρ.R.big.P.ctrl v ≠ none := by rw [ρ.R.big.ctrl_eq]; exact hRv
          refine ⟨v, i, ?_, ?_, ?_⟩
          · rw [h.shape.r_ctrl_Rh (by rw [d.big.ctrl_eq]; exact hdv), PRule.redexX_ctrl]; exact hRP
          · cases e : a₀.big.P.ctrl v with
            | none => rfl
            | some c' => exact absurd (h.ne v (by rw [e]; exact fun e => nomatch e)) hRP
          · rw [hrL]
            show LiG.compLink _ _ (.port v i) = _
            rw [LiG.compLink_port_of_none _ _ hdv, PRule.redexX_link_port ρ X hX hc, hp]
    · rw [Bool.and_eq_true] at hX'
      obtain ⟨hY, hown⟩ := hX'
      obtain ⟨p, hp, -⟩ := h.disc.2 z hY
      cases p with
      | name x =>
          have := d.big.L.dom_name x
          rw [hp] at this
          exact nomatch this
      | port v i =>
          have hdv : d.big.L.ctrl v ≠ none := by
            intro e
            have := d.big.L.dom_port v i
            rw [hp] at this
            unfold portB at this
            rw [e] at this
            exact nomatch this
          obtain ⟨c, hc⟩ := ParamCase.ex_some hdv
          have hdP : d.big.P.ctrl v = some c := by rw [d.big.ctrl_eq]; exact hc
          refine ⟨v, i, (by rw [h.shape.r_ctrl_d hdP]; exact fun e => nomatch e), ?_, ?_⟩
          · cases e : a₀.big.P.ctrl v with
            | none => rfl
            | some c' =>
                have := owned_of h.nhyp (by rw [e]; exact fun e => nomatch e) hp
                rw [this] at hown
                exact nomatch hown
          · rw [hrL]
            show LiG.compLink _ _ (.port v i) = _
            rw [LiG.compLink_port_of_some _ _ hc, hp]
            exact PRule.redexX_link_name ρ X hX hY
  -- that port is `L`'s, and `D₀` sends `z` where `L` links it
  have hLv : L.big.L.ctrl v = none → False := fun e =>
    h.L_of_x₀ (h.x₀_of_r₀ hrv) h₀ (by rw [L.big.ctrl_eq]; exact e)
  obtain ⟨cr, hcr⟩ := ParamCase.ex_some (show r₀.big.L.ctrl v ≠ none by rw [← r₀.big.ctrl_eq]; exact hrv)
  have h₀L : a₀.big.L.ctrl v = none := by rw [← a₀.big.ctrl_eq]; exact h₀
  have e₁ : x₀.big.L.link (.port v i) = L.big.L.link (.port v i) := by
    rw [congrArg Big.L h.hLa₀.2]
    exact LiG.compLink_port_of_none _ _ h₀L i
  have e₂ : x₀.big.L.link (.port v i) = D₀.big.L.link (.name z) := by
    rw [congrArg Big.L h.hDr.2]
    show LiG.compLink _ _ (.port v i) = _
    rw [LiG.compLink_port_of_some _ _ hcr, hl]
    rfl
  have hD : (D₀.big.L.link (.name z)).isSome = true := by
    rw [D₀.big.L.dom_name]
    rcases Bool.or_eq_true _ _ |>.mp hz with hJ | hX'
    · show (ρ.J.names.mem z || _) = true; rw [hJ]; rfl
    · rw [Bool.and_eq_true] at hX'
      show (ρ.J.names.mem z || X.mem z) = true
      have : X.mem z = true := hX'.1
      rw [this, Bool.or_true]
  cases hDz : D₀.big.L.link (.name z) with
  | none => rw [hDz] at hD; exact nomatch hD
  | some l =>
      cases l with
      | name y => exact ⟨y, rfl⟩
      | edge e =>
          have hLe := L.big.L.cod_edge _ _ (e₁.symm.trans (e₂.trans hDz))
          rw [h.L_open e] at hLe
          exact nomatch hLe

end Data


/-! ## The new wiring `D₁` -/

variable (ρ X d a₀ a₁) in
/-- The names of the new parameter. -/
def X₁ : NSet :=
  names₁ d.big.P d.big.L a₀.big.P a₁.big.P (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) (Nat.succ_pos _)

variable (ρ X d a₀) in
/-- A name that `D₁` reads as `D₀` does: a name of `R`, or of `d` off `a₀`. -/
def frameB (z : Nat) : Bool :=
  ρ.J.names.mem z || ((Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩).names.mem z &&
    !owned d.big.P d.big.L a₀.big.P z)

variable (ρ X a₁) in
/-- A fresh name, of a port of `a₁`. -/
def newB (z : Nat) : Bool := isNew a₁.big.P (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z

variable (ρ X d a₀ a₁ L D₀) in
/-- **The links of `D₁`**: a name of `R` or of `d` off `a₀` as `D₀` links
    it; the fresh name of a port of `a₁` where `L ∘ a₁` links that port. -/
def D1link : Pt → Option Lk
  | .name z => if frameB ρ X d a₀ z = true then D₀.big.L.link (.name z)
      else if newB ρ X a₁ z = true then
        (a₁.big.L.link (.port (decV (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z)
          (decI (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z))).bind (LiG.liftL L.big.L)
      else none
  | .port v i => D₀.big.L.link (.port v i)

theorem D1link_frame {z : Nat} (hz : frameB ρ X d a₀ z = true) :
    D1link ρ X d a₀ a₁ L D₀ (.name z) = D₀.big.L.link (.name z) := by
  show (if frameB ρ X d a₀ z = true then _ else _) = _
  rw [if_pos hz]

theorem D1link_new {z : Nat} (hz : frameB ρ X d a₀ z = false) (hn : newB ρ X a₁ z = true) :
    D1link ρ X d a₀ a₁ L D₀ (.name z) = (a₁.big.L.link (.port (decV (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z)
      (decI (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z))).bind (LiG.liftL L.big.L) := by
  show (if frameB ρ X d a₀ z = true then _ else _) = _
  rw [if_neg (by rw [hz]; exact fun e => nomatch e), if_pos hn]

theorem D1link_none {z : Nat} (hz : frameB ρ X d a₀ z = false) (hn : newB ρ X a₁ z = false) :
    D1link ρ X d a₀ a₁ L D₀ (.name z) = none := by
  show (if frameB ρ X d a₀ z = true then _ else _) = _
  rw [if_neg (by rw [hz]; exact fun e => nomatch e), if_neg (by rw [hn]; exact fun e => nomatch e)]

/-- A fresh port's link is defined. -/
theorem new_link_isSome {z : Nat} (hn : newB ρ X a₁ z = true) :
    ((a₁.big.L.link (.port (decV (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z)
      (decI (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z))).bind (LiG.liftL L.big.L)).isSome = true := by
  unfold newB isNew at hn
  rw [Bool.and_eq_true] at hn
  obtain ⟨-, hn⟩ := hn
  cases hc : a₁.big.P.ctrl (decV (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z) with
  | none => rw [hc] at hn; exact nomatch hn
  | some c =>
      rw [hc] at hn
      have hp : (a₁.big.L.link (.port (decV (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z)
          (decI (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z))).isSome = true := by
        rw [a₁.big.L.dom_port]; unfold portB; rw [← a₁.big.ctrl_eq, hc]; exact hn
      cases hl : a₁.big.L.link (.port (decV (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z)
          (decI (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z)) with
      | none => rw [hl] at hp; exact nomatch hp
      | some l =>
          cases l with
          | edge e => rfl
          | name i =>
              show (L.big.L.link (.name i)).isSome = true
              rw [L.big.L.dom_name]
              exact a₁.big.L.cod_name _ _ hl

namespace Data

variable (h : Data ρ X hX d r₀ a₀ a₁ L D₀ x₀ x₁ q)
include h

/-- **The link graph of `D₁`.** -/
def D1L : LiG S (ρ.J.names.union (X₁ ρ X d a₀ a₁)) K.names where
  ctrl := D₀.big.L.ctrl
  edge := a₁.big.L.edge
  link := D1link ρ X d a₀ a₁ L D₀
  bound := tightB (fun v => (D₀.big.L.ctrl v).isSome || a₁.big.L.edge v)
    (D₀.big.L.bound + a₁.big.L.bound)
  bound_spec := tightB_spec _ _ (fun v hv => by
    rw [h.D₀_none v]
    have := a₁.big.L.bound_spec v (by omega)
    exact (bor_false this).2)
  bound_tight := tightB_tight _ _
  node_edge := fun v hv => absurd (h.D₀_none v) hv
  dom_name := fun z => by
    show _ = (ρ.J.names.mem z || nameTest d.big.P d.big.L a₀.big.P a₁.big.P
      (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z)
    unfold nameTest
    cases hf : frameB ρ X d a₀ z with
    | true =>
        rw [D1link_frame hf, D₀.big.L.dom_name]
        unfold frameB at hf
        show (ρ.J.names.mem z || X.mem z) = _
        cases hJ : ρ.J.names.mem z with
        | true => rfl
        | false =>
            rw [hJ, Bool.false_or] at hf
            rw [Bool.and_eq_true] at hf
            have hXz : X.mem z = true := hf.1
            rw [Bool.false_or, Bool.false_or, hXz]
            show true = ((true && _) || _)
            rw [show (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩).names.mem z = true from hf.1,
              hf.2, Bool.true_and, Bool.true_or]
    | false =>
        unfold frameB at hf
        rw [Bool.or_eq_false_iff] at hf
        obtain ⟨hJ, hY⟩ := hf
        have hf' : frameB ρ X d a₀ z = false := by unfold frameB; rw [hJ, hY]; rfl
        rw [hJ, hY, Bool.false_or, Bool.false_or]
        cases hn : newB ρ X a₁ z with
        | true => rw [D1link_new hf' hn]; exact (new_link_isSome hn).trans (by unfold newB at hn; rw [hn])
        | false => rw [D1link_none hf' hn]; unfold newB at hn; rw [hn]; rfl
  dom_port := fun v i => D₀.big.L.dom_port v i
  cod_edge := fun p e hp => by
    cases p with
    | port v i =>
        exfalso
        have := D₀.big.L.dom_port v i
        change D₀.big.L.link (.port v i) = _ at hp
        rw [hp] at this
        unfold portB at this
        rw [h.D₀_none v] at this
        exact nomatch this
    | name z =>
        cases hf : frameB ρ X d a₀ z with
        | true =>
            rw [D1link_frame hf] at hp
            obtain ⟨y, hy⟩ := h.frame hf
            rw [hy] at hp
            exact nomatch hp
        | false =>
            cases hn : newB ρ X a₁ z with
            | false => rw [D1link_none hf hn] at hp; exact nomatch hp
            | true =>
                rw [D1link_new hf hn] at hp
                cases hl : a₁.big.L.link (.port (decV (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z)
                    (decI (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z)) with
                | none => rw [hl] at hp; exact nomatch hp
                | some l =>
                    rw [hl] at hp
                    cases l with
                    | edge e' =>
                        cases hp
                        exact a₁.big.L.cod_edge _ _ hl
                    | name i =>
                        have := L.big.L.cod_edge _ _ hp
                        rw [h.L_open e] at this
                        exact nomatch this
  cod_name := fun p y hp => by
    cases p with
    | port v i => exact D₀.big.L.cod_name _ _ hp
    | name z =>
        cases hf : frameB ρ X d a₀ z with
        | true => rw [D1link_frame hf] at hp; exact D₀.big.L.cod_name _ _ hp
        | false =>
            cases hn : newB ρ X a₁ z with
            | false => rw [D1link_none hf hn] at hp; exact nomatch hp
            | true =>
                rw [D1link_new hf hn] at hp
                cases hl : a₁.big.L.link (.port (decV (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z)
                    (decI (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z)) with
                | none => rw [hl] at hp; exact nomatch hp
                | some l =>
                    rw [hl] at hp
                    cases l with
                    | edge e' => exact nomatch hp
                    | name i => exact L.big.L.cod_name _ _ hp

/-- **The new wiring `D₁ : J ⊗ ⟨0, X₁⟩ → K`**: `D₀`'s place graph (no
    nodes, the site in its root), `D₀`'s links for the names of `R` and of
    `d` off `a₀`, `L ∘ a₁`'s for the ports of `a₁`, and `a₁`'s edges. -/
def D₁ : BigH S (Face.tensor ρ.J ⟨0, X₁ ρ X d a₀ a₁⟩) K :=
  ⟨⟨D₀.big.P, h.D1L, D₀.big.ctrl_eq⟩, D₀.hard⟩

end Data


/-! ## The new parameter and redex -/

namespace Data

variable (h : Data ρ X hX d r₀ a₀ a₁ L D₀ x₀ x₁ q)
include h

/-- **The new parameter** `d₁ : ε → ⟨m, ∅⟩ ⊗ ⟨0, X₁⟩`, hard. -/
def d₁ : BigH S Face.origin (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X₁ ρ X d a₀ a₁⟩) :=
  ⟨sBig d.big.P d.big.L a₀.big.P a₁.big.P q (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) h.hyp
      (Nat.succ_pos _) h.nhyp,
    sP_hard h.hyp d.hard a₁.hard (fun _ _ hv hp => h.shape.a_prnt_d h.hLa₀ h.hDr hv hp) h.qtop⟩

/-- `d₁` is discrete. -/
theorem d₁_discrete : h.d₁.big.Discrete := sBig_discrete h.hyp _ h.nhyp

omit h in
include hX in
/-- The names of `R` and of `d₁` are disjoint. -/
theorem hX₁ : ρ.J.names.Disjoint (X₁ ρ X d a₀ a₁) := fun z ⟨hJ, hz⟩ => by
  change nameTest d.big.P d.big.L a₀.big.P a₁.big.P (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z
    = true at hz
  unfold nameTest at hz
  rcases Bool.or_eq_true _ _ |>.mp hz with hz | hz
  · rw [Bool.and_eq_true] at hz
    exact hX z ⟨hJ, hz.1⟩
  · unfold isNew at hz
    rw [Bool.and_eq_true] at hz
    have hN : Data.N₁ (ρ := ρ) (X := X) ≤ z := of_decide_eq_true hz.1
    unfold Data.N₁ at hN
    rw [ρ.J.names.bound_spec z (by omega)] at hJ
    exact nomatch hJ

/-- The nodes of `d₁` and of `R` are disjoint. -/
theorem disj_d₁_R : h.d₁.big.L.Disjoint (ρ.redexX (X₁ ρ X d a₀ a₁) (hX₁ (hX := hX))).big.L := fun v ⟨h1, h2⟩ => by
  change ((sCtrl d.big.P a₀.big.P a₁.big.P v).isSome || false) = true at h1
  change (((ρ.redexX (X₁ ρ X d a₀ a₁) (hX₁ (hX := hX))).big.L.ctrl v).isSome || (ρ.R.big.L.edge v || false))
    = true at h2
  rw [Bool.or_false] at h1
  rw [h.simple.isOpen v, Bool.or_false, Bool.or_false, ← (ρ.redexX _ _).big.ctrl_eq,
    PRule.redexX_ctrl] at h2
  have hR : ρ.R.big.P.ctrl v ≠ none := by
    intro e; rw [e] at h2; exact nomatch h2
  have hdR : d.big.P.ctrl v = none := by
    cases e : d.big.P.ctrl v with
    | none => rfl
    | some c =>
        refine (Big.disjointP h.hr.1 v ⟨(show d.big.P.ctrl v ≠ none by rw [e]; exact fun e => nomatch e),
          ?_⟩).elim
        show (ρ.redexX X hX).big.P.ctrl v ≠ none
        rw [PRule.redexX_ctrl]; exact hR
  have hr₀ : r₀.big.P.ctrl v ≠ none := by
    rw [h.shape.r_ctrl_Rh hdR, PRule.redexX_ctrl]; exact hR
  have h₀ : a₀.big.P.ctrl v = none := by
    cases e : a₀.big.P.ctrl v with
    | none => rfl
    | some c => exact absurd (h.ne v (by rw [e]; exact fun e => nomatch e)) hR
  have hL := h.L_of_x₀ (h.x₀_of_r₀ hr₀) h₀
  cases h₁ : a₁.big.P.ctrl v with
  | some c => exact h.a₁_off_L (by rw [h₁]; exact fun e => nomatch e) hL
  | none =>
      have e : sCtrl d.big.P a₀.big.P a₁.big.P v = none := (sCtrl_old h₁ h₀).trans hdR
      have := h1.symm.trans (congrArg Option.isSome e)
      exact nomatch this

/-- **The new redex** `r₁ = (R ⊗ id_{X₁}) ∘ d₁`. -/
def r₁ : BigH S Face.origin (Face.tensor ρ.J ⟨0, X₁ ρ X d a₀ a₁⟩) :=
  ⟨(ρ.redexX (X₁ ρ X d a₀ a₁) (hX₁ (hX := hX))).big.comp h.d₁.big h.disj_d₁_R,
    PlG.hard_comp (Big.disjointP h.disj_d₁_R) h.d₁.hard (ρ.redexX _ _).hard⟩

theorem hr₁ : (BIGH S).Comp (ρ.redexX (X₁ ρ X d a₀ a₁) (hX₁ (hX := hX))) h.d₁ h.r₁ := ⟨h.disj_d₁_R, rfl⟩

end Data


/-! ## Readings of `r₁` and of `L` -/

namespace Data

variable (h : Data ρ X hX d r₀ a₀ a₁ L D₀ x₀ x₁ q)
include h

theorem d₁_ctrl (v : Nat) : h.d₁.big.P.ctrl v = sCtrl d.big.P a₀.big.P a₁.big.P v := rfl

theorem r₁_ctrl_new {v : Nat} {c : Ctrl} (h₁ : a₁.big.P.ctrl v = some c) :
    h.r₁.big.P.ctrl v = some c :=
  PlG.compCtrl_of_some _ _ (show h.d₁.big.P.ctrl v = some c from sCtrl_new h₁)

theorem r₁_ctrl_gone {v : Nat} {c : Ctrl} (h₁ : a₁.big.P.ctrl v = none)
    (h₀ : a₀.big.P.ctrl v = some c) : h.r₁.big.P.ctrl v = none := by
  have e : h.d₁.big.P.ctrl v = none := sCtrl_gone h₁ h₀
  show PlG.compCtrl _ _ v = none
  rw [PlG.compCtrl_of_none _ _ e, PRule.redexX_ctrl]
  exact h.ne v (by rw [h₀]; exact fun e => nomatch e)

theorem r₁_ctrl_off {v : Nat} (h₁ : a₁.big.P.ctrl v = none) (h₀ : a₀.big.P.ctrl v = none) :
    h.r₁.big.P.ctrl v = r₀.big.P.ctrl v := by
  have e : h.d₁.big.P.ctrl v = d.big.P.ctrl v := sCtrl_old h₁ h₀
  show PlG.compCtrl _ _ v = _
  cases hd : d.big.P.ctrl v with
  | some c =>
      rw [PlG.compCtrl_of_some _ _ (e.trans hd), h.shape.r_ctrl_d hd]
  | none =>
      rw [PlG.compCtrl_of_none _ _ (e.trans hd), h.shape.r_ctrl_Rh hd, PRule.redexX_ctrl,
        PRule.redexX_ctrl]

theorem d₁_prnt_new_in {v u : Nat} {c : Ctrl} (h₁ : a₁.big.P.ctrl v = some c)
    (hp : a₁.big.P.prnt (.inr v) = .inl u) : h.d₁.big.P.prnt (.inr v) = .inl u :=
  sPrnt_new_in h₁ hp

theorem d₁_prnt_new_top {v : Nat} {c : Ctrl} {k : Fin I.width} (h₁ : a₁.big.P.ctrl v = some c)
    (hp : a₁.big.P.prnt (.inr v) = .inr k) : h.d₁.big.P.prnt (.inr v) = q :=
  sPrnt_new_top h₁ hp

theorem d₁_prnt_old {v : Nat} (h₁ : a₁.big.P.ctrl v = none) (h₀ : a₀.big.P.ctrl v = none) :
    h.d₁.big.P.prnt (.inr v) = d.big.P.prnt (.inr v) :=
  sPrnt_old h₁ h₀

theorem r₁_prnt_new_in {v u : Nat} {c : Ctrl} (h₁ : a₁.big.P.ctrl v = some c)
    (hp : a₁.big.P.prnt (.inr v) = .inl u) : h.r₁.big.P.prnt (.inr v) = .inl u := by
  show PlG.compPrnt _ _ (.inr v) = _
  rw [PlG.compPrnt_of_some _ _ (show h.d₁.big.P.ctrl v = some c from sCtrl_new h₁),
    h.d₁_prnt_new_in h₁ hp]
  rfl

theorem r₁_prnt_new_top {v : Nat} {c : Ctrl} {k : Fin I.width} (h₁ : a₁.big.P.ctrl v = some c)
    (hp : a₁.big.P.prnt (.inr v) = .inr k) :
    h.r₁.big.P.prnt (.inr v) = PlG.lift (ρ.redexX X hX).big.P q := by
  show PlG.compPrnt _ _ (.inr v) = _
  rw [PlG.compPrnt_of_some _ _ (show h.d₁.big.P.ctrl v = some c from sCtrl_new h₁),
    h.d₁_prnt_new_top h₁ hp]
  rfl

theorem r₁_prnt_off {v : Nat} (h₁ : a₁.big.P.ctrl v = none) (h₀ : a₀.big.P.ctrl v = none) :
    h.r₁.big.P.prnt (.inr v) = r₀.big.P.prnt (.inr v) := by
  have e : h.d₁.big.P.ctrl v = d.big.P.ctrl v := sCtrl_old h₁ h₀
  have hR : r₀.big.P.prnt (.inr v) = PlG.compPrnt (ρ.redexX X hX).big.P d.big.P (.inr v) :=
    congrArg (fun P => PlG.prnt P (.inr v)) h.shape.rP
  rw [hR]
  show PlG.compPrnt (ρ.redexX (X₁ ρ X d a₀ a₁) (hX₁ (hX := hX))).big.P h.d₁.big.P (.inr v) = _
  cases hd : d.big.P.ctrl v with
  | some c =>
      rw [PlG.compPrnt_of_some _ _ (e.trans hd), PlG.compPrnt_of_some _ _ hd, h.d₁_prnt_old h₁ h₀]
      rfl
  | none =>
      rw [PlG.compPrnt_of_none _ _ (e.trans hd), PlG.compPrnt_of_none _ _ hd]
      rfl

/-- Off `a₀`, `L` has the nodes of `r₀`. -/
theorem L_ctrl_off {v : Nat} (h₀ : a₀.big.P.ctrl v = none) :
    L.big.P.ctrl v = r₀.big.P.ctrl v := by
  have e : PlG.compCtrl L.big.P a₀.big.P v = PlG.compCtrl D₀.big.P r₀.big.P v :=
    (congrArg (fun P => PlG.ctrl P v) (ParamCase.Shape.xP_La h.hLa₀)).symm.trans
      (congrArg (fun P => PlG.ctrl P v) (ParamCase.Shape.xP_Dr h.hDr))
  rw [PlG.compCtrl_of_none _ _ h₀] at e
  rw [e]
  cases hr : r₀.big.P.ctrl v with
  | some c => exact PlG.compCtrl_of_some _ _ hr
  | none => rw [PlG.compCtrl_of_none _ _ hr]; exact h.shape.D_nodeless h.hLa₀ h.hDr v

/-- Off `a₀`, a node of `L` has its `r₀`-parent read through `D₀`. -/
theorem L_prnt_off {v : Nat} {c : Ctrl} (h₀ : a₀.big.P.ctrl v = none)
    (hr : r₀.big.P.ctrl v = some c) :
    L.big.P.prnt (.inr v) = PlG.lift D₀.big.P (r₀.big.P.prnt (.inr v)) := by
  have e₁ : x₀.big.P.prnt (.inr v) = L.big.P.prnt (.inr v) := by
    rw [ParamCase.Shape.xP_La h.hLa₀]; exact PlG.compPrnt_of_none _ _ h₀
  exact e₁.symm.trans (h.shape.x_prnt_r h.hLa₀ h.hDr hr)

/-- **`L` puts its site where `a₀`'s top nodes sit**: under `q`, read in `r₀`. -/
theorem L_site (k : Fin I.width) :
    L.big.P.prnt (.inl k) = PlG.lift D₀.big.P (PlG.lift (ρ.redexX X hX).big.P q) := by
  obtain ⟨u₀, hau₀, hru₀⟩ := h.ov
  obtain ⟨k₀, hk₀⟩ := EngagedPrime.rootOf_node hau₀
  obtain ⟨t, k', ht, hpt, -⟩ := h.shape.exists_top_r h.hLa₀ h.hDr _ _ hk₀ u₀ rfl hau₀ hru₀
  have hk : k = k' := Fin.ext (by
    have h1 := k.isLt
    have h2 := k'.isLt
    have hw := h.prime
    omega)
  subst hk
  obtain ⟨n, hn, hLn⟩ := h.shape.r_prnt_top h.hLa₀ h.hDr ht hpt
  obtain ⟨c, hc⟩ := ParamCase.ex_some (h.shape.a_in_d h.hLa₀ h.hDr ht)
  have e : PlG.lift (ρ.redexX X hX).big.P q = .inl n := by
    rw [← h.qtop t k ht hpt, ← h.shape.r_prnt_d hc, hn]
  rw [hLn, e]
  rfl

/-- Off `a₀`, a port of `L` is linked as `r₀` links it, read through `D₀`. -/
theorem L_link_off {v : Nat} {c : Ctrl} (h₀ : a₀.big.P.ctrl v = none)
    (hr : r₀.big.P.ctrl v = some c) (i : Nat) :
    L.big.L.link (.port v i) = (r₀.big.L.link (.port v i)).bind (LiG.liftL D₀.big.L) := by
  have h₀L : a₀.big.L.ctrl v = none := by rw [← a₀.big.ctrl_eq]; exact h₀
  have hrL : r₀.big.L.ctrl v = some c := by rw [← r₀.big.ctrl_eq]; exact hr
  have e₁ : x₀.big.L.link (.port v i) = L.big.L.link (.port v i) := by
    rw [congrArg Big.L h.hLa₀.2]
    exact LiG.compLink_port_of_none _ _ h₀L i
  have e₂ : x₀.big.L.link (.port v i) = (r₀.big.L.link (.port v i)).bind (LiG.liftL D₀.big.L) := by
    rw [congrArg Big.L h.hDr.2]
    exact LiG.compLink_port_of_some _ _ hrL i
  exact e₁.symm.trans e₂

end Data


/-! ## Links of `r₁`, and `D₁ ∘ r₁ = L ∘ a₁` -/

namespace Data

variable (h : Data ρ X hX d r₀ a₀ a₁ L D₀ x₀ x₁ q)
include h

omit h in
/-- A ground bigraph links no inner name. -/
theorem ground_name {J' : Face} (g : BigH S Face.origin J') (x : Nat) :
    g.big.L.link (.name x) = none := by
  have := g.big.L.dom_name x
  cases e : g.big.L.link (.name x) with
  | none => rfl
  | some l => rw [e] at this; exact nomatch this

/-- A fresh name is a name of `d₁`. -/
theorem enc_mem {v i : Nat} {c : Ctrl} (h₁ : a₁.big.P.ctrl v = some c) (hi : i < S.ar c) :
    (X₁ ρ X d a₀ a₁).mem (enc (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) v i) = true := by
  have hv := h.nhyp.nodes v (by rw [h₁]; exact fun e => nomatch e)
  change nameTest _ _ _ _ _ _ _ = true
  unfold nameTest
  have : isNew a₁.big.P (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁)
      (enc (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) v i) = true := by
    unfold isNew
    rw [decide_eq_true (le_enc _ _ v i), Bool.true_and, decV_enc hv, h₁, decI_enc hv]
    exact decide_eq_true hi
  rw [this, Bool.or_true]

omit h in
/-- A fresh name is neither a name of `R` nor of `d`. -/
theorem frameB_enc (v i : Nat) :
    frameB ρ X d a₀ (enc (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) v i) = false := by
  have hN := le_enc (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) v i
  have hN' : Data.N₁ (ρ := ρ) (X := X) =
      (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩).names.bound + ρ.J.names.bound := rfl
  unfold frameB
  rw [ρ.J.names.bound_spec _ (by omega),
    (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩).names.bound_spec _ (by omega)]
  rfl

theorem newB_enc {v i : Nat} {c : Ctrl} (h₁ : a₁.big.P.ctrl v = some c) (hi : i < S.ar c) :
    newB ρ X a₁ (enc (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) v i) = true := by
  have hv := h.nhyp.nodes v (by rw [h₁]; exact fun e => nomatch e)
  unfold newB isNew
  rw [decide_eq_true (le_enc _ _ v i), Bool.true_and, decV_enc hv, h₁, decI_enc hv]
  exact decide_eq_true hi

theorem d₁_link_new {v i : Nat} {c : Ctrl} (h₁ : a₁.big.P.ctrl v = some c) (hi : i < S.ar c) :
    h.d₁.big.L.link (.port v i) =
      some (.name (enc (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) v i)) :=
  sLink_new h₁ hi

theorem d₁_link_new_out {v i : Nat} {c : Ctrl} (h₁ : a₁.big.P.ctrl v = some c)
    (hi : ¬ i < S.ar c) : h.d₁.big.L.link (.port v i) = none :=
  sLink_new_out h₁ hi

theorem d₁_link_old {v i : Nat} (h₁ : a₁.big.P.ctrl v = none) (h₀ : a₀.big.P.ctrl v = none) :
    h.d₁.big.L.link (.port v i) = d.big.L.link (.port v i) :=
  sLink_old h₁ h₀

theorem r₁_link_new {v i : Nat} {c : Ctrl} (h₁ : a₁.big.P.ctrl v = some c) (hi : i < S.ar c) :
    h.r₁.big.L.link (.port v i) =
      some (.name (enc (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) v i)) := by
  show LiG.compLink _ _ (.port v i) = _
  rw [LiG.compLink_port_of_some _ _ (show h.d₁.big.L.ctrl v = some c from sCtrl_new h₁)]
  rw [h.d₁_link_new h₁ hi]
  exact PRule.redexX_link_name ρ _ (hX₁ (hX := hX)) (h.enc_mem h₁ hi)

theorem r₁_link_new_out {v i : Nat} {c : Ctrl} (h₁ : a₁.big.P.ctrl v = some c)
    (hi : ¬ i < S.ar c) : h.r₁.big.L.link (.port v i) = none := by
  show LiG.compLink _ _ (.port v i) = _
  rw [LiG.compLink_port_of_some _ _ (show h.d₁.big.L.ctrl v = some c from sCtrl_new h₁)]
  rw [h.d₁_link_new_out h₁ hi]
  rfl

/-- A name of `d` linked from a node off `a₀` is not owned by `a₀`. -/
theorem not_owned {v i z : Nat} (h₀ : a₀.big.P.ctrl v = none)
    (hl : d.big.L.link (.port v i) = some (.name z)) :
    owned d.big.P d.big.L a₀.big.P z = false := by
  cases ho : owned d.big.P d.big.L a₀.big.P z with
  | false => rfl
  | true =>
      exfalso
      unfold owned at ho
      rw [List.any_eq_true] at ho
      obtain ⟨v', -, hv'⟩ := ho
      rw [Bool.and_eq_true] at hv'
      obtain ⟨h₀', hi'⟩ := hv'
      rw [List.any_eq_true] at hi'
      obtain ⟨i', -, hl'⟩ := hi'
      have e := h.nhyp.uniq z _ _ hl (of_decide_eq_true hl')
      cases e
      rw [h₀] at h₀'
      exact nomatch h₀'

theorem r₁_link_off {v i : Nat} (h₁ : a₁.big.P.ctrl v = none) (h₀ : a₀.big.P.ctrl v = none) :
    h.r₁.big.L.link (.port v i) = r₀.big.L.link (.port v i) := by
  rw [congrArg Big.L h.hr.2]
  show LiG.compLink _ _ (.port v i) = LiG.compLink _ _ (.port v i)
  have e : h.d₁.big.L.ctrl v = d.big.L.ctrl v := by
    rw [← d.big.ctrl_eq]; exact sCtrl_old h₁ h₀
  cases hd : d.big.L.ctrl v with
  | some c =>
      rw [LiG.compLink_port_of_some _ _ (e.trans hd), LiG.compLink_port_of_some _ _ hd]
      rw [h.d₁_link_old h₁ h₀]
      cases hl : d.big.L.link (.port v i) with
      | none => rfl
      | some l =>
          cases l with
          | edge e' =>
              have := d.big.L.cod_edge _ _ hl
              rw [h.disc.1 e'] at this
              exact nomatch this
          | name z =>
              have hY : (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩).names.mem z = true :=
                d.big.L.cod_name _ _ hl
              have hz₁ : (X₁ ρ X d a₀ a₁).mem z = true := by
                change nameTest _ _ _ _ _ _ _ = true
                unfold nameTest
                rw [hY, h.not_owned h₀ hl]
                rfl
              exact (PRule.redexX_link_name ρ _ (hX₁ (hX := hX)) hz₁).trans
                (PRule.redexX_link_name ρ X hX hY).symm
  | none =>
      rw [LiG.compLink_port_of_none _ _ (e.trans hd), LiG.compLink_port_of_none _ _ hd]
      cases hR : ρ.R.big.L.ctrl v with
      | some c =>
          exact (PRule.redexX_link_port ρ _ (hX₁ (hX := hX)) hR i).trans (PRule.redexX_link_port ρ X hX hR i).symm
      | none =>
          exact (LiG.tensorLink_port_of_none _ _ hR i).trans (LiG.tensorLink_port_of_none _ _ hR i).symm

/-- **A port of `r₀` off `a₀` is linked to a name that `D₁` reads as `D₀`.** -/
theorem r₀_link_frame {v i z : Nat} (h₀ : a₀.big.P.ctrl v = none)
    (hl : r₀.big.L.link (.port v i) = some (.name z)) : frameB ρ X d a₀ z = true := by
  have hrL : r₀.big.L.link (.port v i) = LiG.compLink (ρ.redexX X hX).big.L d.big.L (.port v i) :=
    congrArg (fun L' => LiG.link L' (.port v i)) (congrArg Big.L h.hr.2)
  rw [hrL] at hl
  unfold frameB
  cases hd : d.big.L.ctrl v with
  | some c =>
      rw [LiG.compLink_port_of_some _ _ hd] at hl
      cases hdl : d.big.L.link (.port v i) with
      | none => rw [hdl] at hl; exact nomatch hl
      | some l =>
          rw [hdl] at hl
          cases l with
          | edge e' => exact nomatch hl
          | name z' =>
              have hY : (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩).names.mem z' = true :=
                d.big.L.cod_name _ _ hdl
              have e' := hl
              change (ρ.redexX X hX).big.L.link (.name z') = _ at e'
              rw [PRule.redexX_link_name ρ X hX hY] at e'
              cases e'
              rw [hY, h.not_owned h₀ hdl]
              cases ρ.J.names.mem z <;> rfl
  | none =>
      rw [LiG.compLink_port_of_none _ _ hd] at hl
      cases hR : ρ.R.big.L.ctrl v with
      | some c =>
          rw [PRule.redexX_link_port ρ X hX hR] at hl
          have := ρ.R.big.L.cod_name _ _ hl
          rw [this]
          rfl
      | none =>
          have e : (ρ.redexX X hX).big.L.link (.port v i) = none :=
            (LiG.tensorLink_port_of_none _ _ hR i).trans rfl
          rw [e] at hl
          exact nomatch hl

end Data


namespace Data

variable (h : Data ρ X hX d r₀ a₀ a₁ L D₀ x₀ x₁ q)
include h

/-- `r₁` has no edges. -/
theorem r₁_edge (e : Nat) : h.r₁.big.L.edge e = false := by
  show (h.d₁.big.L.edge e || (ρ.R.big.L.edge e || false)) = false
  rw [h.simple.isOpen e]
  rfl

/-- `r₁` and `D₁` share nothing: `D₁` holds only `a₁`'s edges. -/
theorem disj_r₁_D₁ : h.r₁.big.L.Disjoint h.D₁.big.L := fun v ⟨h1, h2⟩ => by
  change ((h.r₁.big.L.ctrl v).isSome || h.r₁.big.L.edge v) = true at h1
  change ((D₀.big.L.ctrl v).isSome || a₁.big.L.edge v) = true at h2
  rw [h.r₁_edge, Bool.or_false] at h1
  rw [h.D₀_none] at h2
  replace h2 : a₁.big.L.edge v = true := h2
  have hr : h.r₁.big.P.ctrl v ≠ none := by
    rw [h.r₁.big.ctrl_eq]; intro e; rw [e] at h1; exact nomatch h1
  cases h₁ : a₁.big.P.ctrl v with
  | some c =>
      have := a₁.big.L.node_edge v (by rw [← a₁.big.ctrl_eq, h₁]; exact fun e => nomatch e)
      rw [this] at h2
      exact nomatch h2
  | none =>
      cases h₀ : a₀.big.P.ctrl v with
      | some c => exact hr (h.r₁_ctrl_gone h₁ h₀)
      | none =>
          rw [h.r₁_ctrl_off h₁ h₀] at hr
          rw [← h.L_ctrl_off h₀] at hr
          refine h.hLa₁.1 v ⟨?_, ?_⟩
          · show ((a₁.big.L.ctrl v).isSome || a₁.big.L.edge v) = true; rw [h2, Bool.or_true]
          · show ((L.big.L.ctrl v).isSome || _) = true
            rw [← L.big.ctrl_eq]
            cases e : L.big.P.ctrl v with
            | none => exact absurd e hr
            | some c => rfl

/-- `D₁` has no nodes. -/
theorem D₁_ctrl (v : Nat) : h.D₁.big.P.ctrl v = none := h.shape.D_nodeless h.hLa₀ h.hDr v

/-- **`D₁ ∘ r₁ = L ∘ a₁`**: the replayed redex in the new wiring is the new
    agent in the label. -/
theorem comp_D₁ : (BIGH S).Comp h.D₁ h.r₁ x₁ := by
  refine ⟨h.disj_r₁_D₁, ?_⟩
  have xP : x₁.big.P = L.big.P.comp a₁.big.P (Big.disjointP h.hLa₁.1) := congrArg Big.P h.hLa₁.2
  have xL : x₁.big.L = L.big.L.comp a₁.big.L h.hLa₁.1 := congrArg Big.L h.hLa₁.2
  have hcP : x₁.big.P.ctrl = (h.D₁.big.comp h.r₁.big h.disj_r₁_D₁).P.ctrl := by
    funext v
    rw [xP]
    show PlG.compCtrl L.big.P a₁.big.P v = PlG.compCtrl h.D₁.big.P h.r₁.big.P v
    cases h₁ : a₁.big.P.ctrl v with
    | some c =>
        rw [PlG.compCtrl_of_some _ _ h₁, PlG.compCtrl_of_some _ _ (h.r₁_ctrl_new h₁)]
    | none =>
        rw [PlG.compCtrl_of_none _ _ h₁]
        cases h₀ : a₀.big.P.ctrl v with
        | some c₀ =>
            rw [PlG.compCtrl_of_none _ _ (h.r₁_ctrl_gone h₁ h₀), h.D₁_ctrl v]
            cases e : L.big.P.ctrl v with
            | none => rfl
            | some c =>
                exact (h.a₀_off_L (by rw [h₀]; exact fun e => nomatch e)
                  (by rw [e]; exact fun e => nomatch e)).elim
        | none =>
            rw [h.L_ctrl_off h₀]
            cases hr : r₀.big.P.ctrl v with
            | some c => rw [PlG.compCtrl_of_some _ _ ((h.r₁_ctrl_off h₁ h₀).trans hr)]
            | none =>
                rw [PlG.compCtrl_of_none _ _ ((h.r₁_ctrl_off h₁ h₀).trans hr), h.D₁_ctrl v]
  refine Big.ext (PlG.ext hcP ?_) (LiG.ext ?_ ?_ ?_)
  · funext w
    cases w with
    | inl s => exact s.elim0
    | inr v =>
        rw [xP]
        show PlG.compPrnt L.big.P a₁.big.P (.inr v) = PlG.compPrnt h.D₁.big.P h.r₁.big.P (.inr v)
        cases h₁ : a₁.big.P.ctrl v with
        | some c =>
            rw [PlG.compPrnt_of_some _ _ h₁, PlG.compPrnt_of_some _ _ (h.r₁_ctrl_new h₁)]
            cases ha : a₁.big.P.prnt (.inr v) with
            | inl u => rw [h.r₁_prnt_new_in h₁ ha]; rfl
            | inr k =>
                rw [h.r₁_prnt_new_top h₁ ha]
                exact h.L_site k
        | none =>
            rw [PlG.compPrnt_of_none _ _ h₁]
            cases h₀ : a₀.big.P.ctrl v with
            | some c₀ =>
                rw [PlG.compPrnt_of_none _ _ (h.r₁_ctrl_gone h₁ h₀), h.D₁.big.P.junk v (h.D₁_ctrl v)]
                refine L.big.P.junk v ?_
                cases e : L.big.P.ctrl v with
                | none => rfl
                | some c =>
                    exact (h.a₀_off_L (by rw [h₀]; exact fun e => nomatch e)
                      (by rw [e]; exact fun e => nomatch e)).elim
            | none =>
                cases hr : r₀.big.P.ctrl v with
                | some c =>
                    rw [PlG.compPrnt_of_some _ _ ((h.r₁_ctrl_off h₁ h₀).trans hr),
                      h.r₁_prnt_off h₁ h₀]
                    exact h.L_prnt_off h₀ hr
                | none =>
                    rw [PlG.compPrnt_of_none _ _ ((h.r₁_ctrl_off h₁ h₀).trans hr),
                      h.D₁.big.P.junk v (h.D₁_ctrl v)]
                    exact L.big.P.junk v ((h.L_ctrl_off h₀).trans hr)
  · exact x₁.big.ctrl_eq.symm.trans (hcP.trans (Big.ctrl_eq _))
  · funext e
    rw [xL]
    show (a₁.big.L.edge e || L.big.L.edge e) = (h.r₁.big.L.edge e || a₁.big.L.edge e)
    rw [h.L_open e, h.r₁_edge e, Bool.or_false, Bool.false_or]
  · funext p
    rw [xL]
    cases p with
    | name x =>
        show (a₁.big.L.link (.name x)).bind (LiG.liftL L.big.L) =
          (h.r₁.big.L.link (.name x)).bind (LiG.liftL h.D₁.big.L)
        rw [ground_name a₁ x, ground_name h.r₁ x]
        rfl
    | port v i =>
        show LiG.compLink L.big.L a₁.big.L (.port v i) = LiG.compLink h.D₁.big.L h.r₁.big.L (.port v i)
        cases h₁ : a₁.big.P.ctrl v with
        | some c =>
            have h₁L : a₁.big.L.ctrl v = some c := by rw [← a₁.big.ctrl_eq]; exact h₁
            have hrL : h.r₁.big.L.ctrl v = some c := by
              rw [← h.r₁.big.ctrl_eq]; exact h.r₁_ctrl_new h₁
            rw [LiG.compLink_port_of_some _ _ h₁L, LiG.compLink_port_of_some _ _ hrL]
            by_cases hi : i < S.ar c
            · rw [h.r₁_link_new h₁ hi]
              show _ = D1link ρ X d a₀ a₁ L D₀ (.name _)
              have hv := h.nhyp.nodes v (by rw [h₁]; exact fun e => nomatch e)
              rw [D1link_new (frameB_enc v i) (h.newB_enc h₁ hi), decV_enc hv, decI_enc hv]
            · have ha : a₁.big.L.link (.port v i) = none := by
                have := a₁.big.L.dom_port v i
                unfold portB at this
                rw [h₁L] at this
                replace this : (a₁.big.L.link (.port v i)).isSome = decide (i < S.ar c) := this
                rw [decide_eq_false hi] at this
                cases e : a₁.big.L.link (.port v i) with
                | none => rfl
                | some l => rw [e] at this; exact nomatch this
              rw [ha, h.r₁_link_new_out h₁ hi]
              rfl
        | none =>
            have h₁L : a₁.big.L.ctrl v = none := by rw [← a₁.big.ctrl_eq]; exact h₁
            rw [LiG.compLink_port_of_none _ _ h₁L]
            cases h₀ : a₀.big.P.ctrl v with
            | some c₀ =>
                have hrL : h.r₁.big.L.ctrl v = none := by
                  rw [← h.r₁.big.ctrl_eq]; exact h.r₁_ctrl_gone h₁ h₀
                rw [LiG.compLink_port_of_none _ _ hrL]
                have hLv : L.big.L.ctrl v = none := by
                  rw [← L.big.ctrl_eq]
                  cases e : L.big.P.ctrl v with
                  | none => rfl
                  | some c =>
                      exact (h.a₀_off_L (by rw [h₀]; exact fun e => nomatch e)
                        (by rw [e]; exact fun e => nomatch e)).elim
                show L.big.L.link (.port v i) = D₀.big.L.link (.port v i)
                rw [L.big.L.link_port_none hLv i, D₀.big.L.link_port_none (h.D₀_none v) i]
            | none =>
                cases hr : r₀.big.P.ctrl v with
                | some c =>
                    have hrL : h.r₁.big.L.ctrl v = some c := by
                      rw [← h.r₁.big.ctrl_eq]; exact (h.r₁_ctrl_off h₁ h₀).trans hr
                    rw [LiG.compLink_port_of_some _ _ hrL, h.r₁_link_off h₁ h₀, h.L_link_off h₀ hr]
                    cases hl : r₀.big.L.link (.port v i) with
                    | none => rfl
                    | some l =>
                        cases l with
                        | edge e =>
                            have := r₀.big.L.cod_edge _ _ hl
                            rw [h.r₀_open e] at this
                            exact nomatch this
                        | name z =>
                            show D₀.big.L.link (.name z) = D1link ρ X d a₀ a₁ L D₀ (.name z)
                            rw [D1link_frame (h.r₀_link_frame h₀ hl)]
                | none =>
                    have hrL : h.r₁.big.L.ctrl v = none := by
                      rw [← h.r₁.big.ctrl_eq]; exact (h.r₁_ctrl_off h₁ h₀).trans hr
                    rw [LiG.compLink_port_of_none _ _ hrL]
                    have hLv : L.big.L.ctrl v = none := by
                      rw [← L.big.ctrl_eq]; exact (h.L_ctrl_off h₀).trans hr
                    show L.big.L.link (.port v i) = D₀.big.L.link (.port v i)
                    rw [L.big.L.link_port_none hLv i, D₀.big.L.link_port_none (h.D₀_none v) i]

end Data

end Case3

end Replay

end Bigraph.Concrete

