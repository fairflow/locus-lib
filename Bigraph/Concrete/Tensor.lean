/-
  **The tensor product of concrete pure bigraphs** (TR-580 Defs 8.5, 9.3,
  Thm 9.4).

  Interfaces: `⟨m, X⟩ ⊗ ⟨m', X'⟩ = ⟨m + m', X ∪ X'⟩`, meaningful when `X` and
  `X'` are disjoint.  Place graphs: the sites and roots of `A` first, then
  those of `A'` (`Fin.castAdd`, `Fin.natAdd`), the nodes of both, each with
  its parent in its own factor.  Link graphs: the union of the link maps.
  Bigraphs: componentwise, defined when the supports (nodes and edges) are
  disjoint and the inner and the outer names are disjoint.

  Only definitionally typed equations are stated: bifunctoriality
  (`Big.tensor_comp`, both sides `I ⊗ I' → K ⊗ K'`), and the identity
  (`Big.id_tensor`).  Associativity, across `(m + m') + m''` and
  `m + (m' + m'')`, is not stated.  The width of `I ⊗ ⟨0, X⟩` is
  `I.width + 0`, which reduces to `I.width`.
-/
import Bigraph.Concrete.Hard

set_option autoImplicit false

namespace Bigraph.Concrete

/-! ## Interfaces -/

namespace NSet

/-- **The union** `X ∪ Y` of two finite sets of names. -/
def union (X Y : NSet) : NSet :=
  ofTest (fun x => X.mem x || Y.mem x) (X.bound + Y.bound) (fun x hx => by
    show (X.mem x || Y.mem x) = false
    rw [X.bound_spec x (Nat.le_trans (Nat.le_add_right _ _) hx),
      Y.bound_spec x (Nat.le_trans (Nat.le_add_left _ _) hx)]
    rfl)

/-- `X` and `Y` have no name in common. -/
def Disjoint (X Y : NSet) : Prop := ∀ x, ¬ (X.mem x = true ∧ Y.mem x = true)

/-- The members of `X ∪ Y`. -/
theorem mem_union (X Y : NSet) (x : Nat) : (X.union Y).mem x = (X.mem x || Y.mem x) := rfl

end NSet

/-- **The tensor product of interfaces** `⟨m, X⟩ ⊗ ⟨m', X'⟩ = ⟨m + m', X ∪ X'⟩`
    (TR-580 Def 9.3); TR-580 defines it for disjoint `X`, `X'`, and the
    tensor of bigraphs asks for that. -/
def Face.tensor (I J : Face) : Face := ⟨I.width + J.width, I.names.union J.names⟩

/-- The width of `I ⊗ ⟨0, X⟩` is that of `I`, definitionally. -/
theorem Face.tensor_zero_width (I : Face) (X : NSet) : (I.tensor ⟨0, X⟩).width = I.width := rfl

/-! ## Splitting `m + m'` -/

/-- A place of `m + m'` is a place of `m` or a place of `m'`. -/
theorem fin_add_split {m m' : Nat} (i : Fin (m + m')) :
    (∃ s, i = Fin.castAdd m' s) ∨ (∃ s, i = Fin.natAdd m s) := by
  if h : i.val < m then
    exact .inl ⟨⟨i.val, h⟩, rfl⟩
  else
    have hle : m ≤ i.val := Nat.le_of_not_lt h
    exact .inr ⟨⟨i.val - m, Nat.sub_lt_left_of_lt_add hle i.isLt⟩,
      Fin.ext (Nat.add_sub_of_le hle).symm⟩

/-- **Splitting** a place of `m + m'`: `s < m` on the left, `m + s` on the
    right. -/
def splitFin {m m' : Nat} (i : Fin (m + m')) : Fin m ⊕ Fin m' :=
  if h : i.val < m then .inl ⟨i.val, h⟩
  else .inr ⟨i.val - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.isLt⟩

/-- A place on the left splits to the left. -/
theorem splitFin_castAdd {m m' : Nat} (s : Fin m) : splitFin (Fin.castAdd m' s) = .inl s := by
  unfold splitFin
  rw [dif_pos (show (Fin.castAdd m' s).val < m from s.isLt)]
  rfl

/-- A place on the right splits to the right. -/
theorem splitFin_natAdd {m m' : Nat} (s : Fin m') :
    splitFin (Fin.natAdd m s : Fin (m + m')) = .inr s := by
  unfold splitFin
  rw [dif_neg (show ¬ (Fin.natAdd m s : Fin (m + m')).val < m from
    Nat.not_lt_of_le (Nat.le_add_right m s.val))]
  exact congrArg Sum.inr (Fin.ext (Nat.add_sub_cancel_left m s.val))

/-! ## Controls -/

/-- The controls of a tensor: `c`'s, then `c'`'s. -/
def orCtrl {Ctrl : Type} (c c' : Nat → Option Ctrl) (v : Nat) : Option Ctrl :=
  match c v with
  | some x => some x
  | none => c' v

section OrCtrl

variable {Ctrl : Type} {c c' : Nat → Option Ctrl} {v : Nat}

/-- On a node of `c`, `orCtrl` is `c`. -/
theorem orCtrl_of_some {x : Ctrl} (h : c v = some x) : orCtrl c c' v = some x := by
  unfold orCtrl; rw [h]

/-- Off the nodes of `c`, `orCtrl` is `c'`. -/
theorem orCtrl_of_none (h : c v = none) : orCtrl c c' v = c' v := by
  unfold orCtrl; rw [h]

/-- A node of `c` is a node of `orCtrl c c'`. -/
theorem orCtrl_ne_none_left (h : c v ≠ none) : orCtrl c c' v ≠ none := by
  cases hc : c v with
  | none => exact absurd hc h
  | some x => rw [orCtrl_of_some hc]; exact fun h' => nomatch h'

/-- A node of `c'` is a node of `orCtrl c c'`. -/
theorem orCtrl_ne_none_right (h : c' v ≠ none) : orCtrl c c' v ≠ none := by
  cases hc : c v with
  | none => rw [orCtrl_of_none hc]; exact h
  | some x => rw [orCtrl_of_some hc]; exact fun h' => nomatch h'

/-- **The interchange of controls**: `(c₁ ⊎ c₂) ⊎ (c₃ ⊎ c₄) = (c₁ ⊎ c₃) ⊎ (c₂ ⊎ c₄)`
    when no node of `c₂` is a node of `c₃`. -/
theorem orCtrl_interchange (c₁ c₂ c₃ c₄ : Nat → Option Ctrl) (v : Nat)
    (h : c₂ v ≠ none → c₃ v = none) :
    orCtrl (orCtrl c₁ c₂) (orCtrl c₃ c₄) v = orCtrl (orCtrl c₁ c₃) (orCtrl c₂ c₄) v := by
  cases h₁ : c₁ v with
  | some x =>
      rw [orCtrl_of_some (orCtrl_of_some h₁), orCtrl_of_some (orCtrl_of_some h₁)]
  | none =>
      cases h₂ : c₂ v with
      | some x =>
          have h₃ : c₃ v = none := h (by rw [h₂]; exact fun h' => nomatch h')
          rw [orCtrl_of_some ((orCtrl_of_none h₁).trans h₂),
            orCtrl_of_none ((orCtrl_of_none h₁).trans h₃), orCtrl_of_some h₂]
      | none =>
          rw [orCtrl_of_none ((orCtrl_of_none h₁).trans h₂)]
          cases h₃ : c₃ v with
          | some x =>
              rw [orCtrl_of_some h₃, orCtrl_of_some ((orCtrl_of_none h₁).trans h₃)]
          | none =>
              rw [orCtrl_of_none h₃, orCtrl_of_none ((orCtrl_of_none h₁).trans h₃),
                orCtrl_of_none h₂]

end OrCtrl

variable {Ctrl : Type} {S : Sig Ctrl}

/-! ## Place graphs -/

namespace PlG

/-- A parent in the left factor, read in the tensor: the root `r` is
    `castAdd r`. -/
def embL {n : Nat} (n' : Nat) : Nat ⊕ Fin n → Nat ⊕ Fin (n + n')
  | .inl u => .inl u
  | .inr r => .inr (Fin.castAdd n' r)

/-- A parent in the right factor, read in the tensor: the root `r` is
    `natAdd r`. -/
def embR (n : Nat) {n' : Nat} : Nat ⊕ Fin n' → Nat ⊕ Fin (n + n')
  | .inl u => .inl u
  | .inr r => .inr (Fin.natAdd n r)

/-- A node parent on the left was a node parent. -/
theorem embL_eq_inl {n n' : Nat} {x : Nat ⊕ Fin n} {u : Nat} (h : embL n' x = .inl u) :
    x = .inl u := by
  cases x with
  | inl u' => exact congrArg Sum.inl (Sum.inl.inj h)
  | inr r => exact nomatch h

/-- A node parent on the right was a node parent. -/
theorem embR_eq_inl {n n' : Nat} {x : Nat ⊕ Fin n'} {u : Nat} (h : embR n x = .inl u) :
    x = .inl u := by
  cases x with
  | inl u' => exact congrArg Sum.inl (Sum.inl.inj h)
  | inr r => exact nomatch h

/-- The parents of a tensor: a site or node of `A` has its parent in `A`,
    a site or node of `A'` its parent in `A'`. -/
def tensorPrnt {m n m' n' : Nat} (A : PlG S m n) (A' : PlG S m' n') :
    Fin (m + m') ⊕ Nat → Nat ⊕ Fin (n + n')
  | .inl i => match splitFin i with
    | .inl s => embL n' (A.prnt (.inl s))
    | .inr s => embR n (A'.prnt (.inl s))
  | .inr v => match A.ctrl v with
    | some _ => embL n' (A.prnt (.inr v))
    | none => embR n (A'.prnt (.inr v))

section TensorPrnt

variable {m n m' n' : Nat} (A : PlG S m n) (A' : PlG S m' n')

/-- A site on the left has its parent in `A`. -/
theorem tensorPrnt_site_left (s : Fin m) :
    tensorPrnt A A' (.inl (Fin.castAdd m' s)) = embL n' (A.prnt (.inl s)) := by
  show (match splitFin (Fin.castAdd m' s) with | .inl s => _ | .inr s => _) = _
  rw [splitFin_castAdd]

/-- A site on the right has its parent in `A'`. -/
theorem tensorPrnt_site_right (s : Fin m') :
    tensorPrnt A A' (.inl (Fin.natAdd m s)) = embR n (A'.prnt (.inl s)) := by
  show (match splitFin (Fin.natAdd m s : Fin (m + m')) with | .inl s => _ | .inr s => _) = _
  rw [splitFin_natAdd]

/-- A node of `A` has its parent in `A`. -/
theorem tensorPrnt_node_left {v : Nat} {c : Ctrl} (h : A.ctrl v = some c) :
    tensorPrnt A A' (.inr v) = embL n' (A.prnt (.inr v)) := by
  show (match A.ctrl v with | some _ => _ | none => _) = _
  rw [h]

/-- Off the nodes of `A`, the parent is in `A'`. -/
theorem tensorPrnt_node_right {v : Nat} (h : A.ctrl v = none) :
    tensorPrnt A A' (.inr v) = embR n (A'.prnt (.inr v)) := by
  show (match A.ctrl v with | some _ => _ | none => _) = _
  rw [h]

/-- **The sites and nodes of a tensor**: each is a site or node of `A`, with
    its parent in `A`, or a site or node of `A'`, with its parent in `A'`. -/
theorem tensor_place_cases (w : Fin (m + m') ⊕ Nat)
    (hw : ∀ v, w = .inr v → orCtrl A.ctrl A'.ctrl v ≠ none) :
    (∃ w₀, (∀ v, w₀ = .inr v → A.ctrl v ≠ none) ∧ tensorPrnt A A' w = embL n' (A.prnt w₀)) ∨
      (∃ w₀, (∀ v, w₀ = .inr v → A'.ctrl v ≠ none) ∧
        tensorPrnt A A' w = embR n (A'.prnt w₀)) := by
  cases w with
  | inl i =>
      rcases fin_add_split i with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · exact .inl ⟨.inl s, (fun _ e => nomatch e), tensorPrnt_site_left A A' s⟩
      · exact .inr ⟨.inl s, (fun _ e => nomatch e), tensorPrnt_site_right A A' s⟩
  | inr v =>
      cases hA : A.ctrl v with
      | some c =>
          refine .inl ⟨.inr v, fun v' e => ?_, tensorPrnt_node_left A A' hA⟩
          cases e
          rw [hA]
          exact fun h' => nomatch h'
      | none =>
          have hv : A'.ctrl v ≠ none := by
            have := hw v rfl
            rw [orCtrl_of_none hA] at this
            exact this
          exact .inr ⟨.inr v, (fun v' e => by cases e; exact hv), tensorPrnt_node_right A A' hA⟩

/-- A site or node of `A` is a site or node of the tensor, with the parent
    it has in `A`. -/
theorem tensor_child_left (w : Fin m ⊕ Nat) (hw : ∀ v, w = .inr v → A.ctrl v ≠ none) :
    ∃ w' : Fin (m + m') ⊕ Nat, (∀ v, w' = .inr v → orCtrl A.ctrl A'.ctrl v ≠ none) ∧
      tensorPrnt A A' w' = embL n' (A.prnt w) := by
  cases w with
  | inl s => exact ⟨.inl (Fin.castAdd m' s), (fun _ e => nomatch e), tensorPrnt_site_left A A' s⟩
  | inr v =>
      have hv := hw v rfl
      cases hA : A.ctrl v with
      | none => exact absurd hA hv
      | some c =>
          exact ⟨.inr v, (fun v' e => by cases e; exact orCtrl_ne_none_left hv),
            tensorPrnt_node_left A A' hA⟩

/-- A site or node of `A'` is a site or node of the tensor, with the parent
    it has in `A'`, when `A` and `A'` share no node. -/
theorem tensor_child_right (h : A.Disjoint A') (w : Fin m' ⊕ Nat)
    (hw : ∀ v, w = .inr v → A'.ctrl v ≠ none) :
    ∃ w' : Fin (m + m') ⊕ Nat, (∀ v, w' = .inr v → orCtrl A.ctrl A'.ctrl v ≠ none) ∧
      tensorPrnt A A' w' = embR n (A'.prnt w) := by
  cases w with
  | inl s => exact ⟨.inl (Fin.natAdd m s), (fun _ e => nomatch e), tensorPrnt_site_right A A' s⟩
  | inr v =>
      have hv := hw v rfl
      have hA : A.ctrl v = none := PlaceRPO.ctrl_none_of_node_snd h hv
      exact ⟨.inr v, (fun v' e => by cases e; exact orCtrl_ne_none_right hv),
        tensorPrnt_node_right A A' hA⟩

end TensorPrnt

/-- **The tensor product of place graphs** `A ⊗ A' : m + m' → n + n'`
    (TR-580 Def 9.3, place constituent), for disjoint node sets: the sites
    and roots of `A` first, then those of `A'`. -/
def tensor {m n m' n' : Nat} (A : PlG S m n) (A' : PlG S m' n') (h : A.Disjoint A') :
    PlG S (m + m') (n + n') where
  ctrl := orCtrl A.ctrl A'.ctrl
  prnt := tensorPrnt A A'
  bound := tightBound (orCtrl A.ctrl A'.ctrl) (A.bound + A'.bound)
  bound_spec := tightBound_spec _ _ (fun v hv => by
    rw [orCtrl_of_none (A.bound_spec v (Nat.le_trans (Nat.le_add_right _ _) hv))]
    exact A'.bound_spec v (Nat.le_trans (Nat.le_add_left _ _) hv))
  bound_tight := tightBound_tight _ _
  junk := by
    intro v hv
    have hA : A.ctrl v = none := by
      cases hA : A.ctrl v with
      | none => rfl
      | some c => rw [orCtrl_of_some hA] at hv; exact nomatch hv
    have hA' : A'.ctrl v = none := by rw [orCtrl_of_none hA] at hv; exact hv
    rw [tensorPrnt_node_right A A' hA, A'.junk v hA']
    rfl
  closed := by
    intro w u hw hp
    rcases tensor_place_cases A A' w hw with ⟨w₀, hw₀, e⟩ | ⟨w₀, hw₀, e⟩
    · rw [e] at hp
      exact orCtrl_ne_none_left (A.closed w₀ u hw₀ (embL_eq_inl hp))
    · rw [e] at hp
      exact orCtrl_ne_none_right (A'.closed w₀ u hw₀ (embR_eq_inl hp))
  acyclic := by
    obtain ⟨dA, hdA⟩ := A.acyclic
    obtain ⟨dB, hdB⟩ := A'.acyclic
    refine ⟨fun v => match A.ctrl v with | some _ => dA v | none => dB v, ?_⟩
    intro v u hv hp
    have dA_eq : ∀ x c, A.ctrl x = some c →
        (match A.ctrl x with | some _ => dA x | none => dB x) = dA x := by
      intro x c hx; rw [hx]
    have dB_eq : ∀ x, A.ctrl x = none →
        (match A.ctrl x with | some _ => dA x | none => dB x) = dB x := by
      intro x hx; rw [hx]
    show (match A.ctrl u with | some _ => dA u | none => dB u) <
      (match A.ctrl v with | some _ => dA v | none => dB v)
    cases hAv : A.ctrl v with
    | some c =>
        rw [tensorPrnt_node_left A A' hAv] at hp
        have hvA : A.ctrl v ≠ none := by rw [hAv]; exact fun h' => nomatch h'
        have hp' := embL_eq_inl hp
        have hu : A.ctrl u ≠ none := A.closed (.inr v) u (fun x e => by cases e; exact hvA) hp'
        cases hAu : A.ctrl u with
        | none => exact absurd hAu hu
        | some c' => exact hdA v u hvA hp'
    | none =>
        rw [tensorPrnt_node_right A A' hAv] at hp
        have hvB : A'.ctrl v ≠ none := by rw [orCtrl_of_none hAv] at hv; exact hv
        have hp' := embR_eq_inl hp
        have hu : A'.ctrl u ≠ none := A'.closed (.inr v) u (fun x e => by cases e; exact hvB) hp'
        rw [dB_eq u (PlaceRPO.ctrl_none_of_node_snd h hu)]
        exact hdB v u hvB hp'
  atomic := by
    intro w u c hw hp hc
    rcases tensor_place_cases A A' w hw with ⟨w₀, hw₀, e⟩ | ⟨w₀, hw₀, e⟩
    · rw [e] at hp
      have hp' := embL_eq_inl hp
      have hu := A.closed w₀ u hw₀ hp'
      cases hAu : A.ctrl u with
      | none => exact absurd hAu hu
      | some c' =>
          have e' : c' = c := Option.some.inj ((orCtrl_of_some hAu).symm.trans hc)
          subst e'
          exact A.atomic w₀ u c' hw₀ hp' hAu
    · rw [e] at hp
      have hp' := embR_eq_inl hp
      have hu := A'.closed w₀ u hw₀ hp'
      rw [orCtrl_of_none (PlaceRPO.ctrl_none_of_node_snd h hu)] at hc
      exact A'.atomic w₀ u c hw₀ hp' hc

/-- **Bifunctoriality, place graphs** (TR-580 Thm 9.4):
    `(B ⊗ B') ∘ (A ⊗ A') = (B ∘ A) ⊗ (B' ∘ A')`, both sides defined. -/
theorem tensor_comp {m n p m' n' p' : Nat} (A : PlG S m n) (A' : PlG S m' n') (B : PlG S n p)
    (B' : PlG S n' p') (hA : A.Disjoint A') (hB : B.Disjoint B')
    (hd : (A.tensor A' hA).Disjoint (B.tensor B' hB)) (h₀ : A.Disjoint B) (h₁ : A'.Disjoint B')
    (h₂ : (B.comp A h₀).Disjoint (B'.comp A' h₁)) :
    (B.tensor B' hB).comp (A.tensor A' hA) hd = (B.comp A h₀).tensor (B'.comp A' h₁) h₂ := by
  have hA'B : ∀ v, A'.ctrl v ≠ none → B.ctrl v = none := by
    intro v hv
    cases hBv : B.ctrl v with
    | none => rfl
    | some c =>
        exact absurd ⟨orCtrl_ne_none_right hv,
          orCtrl_ne_none_left (by rw [hBv]; exact fun h' => nomatch h')⟩ (hd v)
  have liftL : ∀ x : Nat ⊕ Fin n, lift (B.tensor B' hB) (embL n' x) = embL p' (lift B x) := fun
    | .inl _ => rfl
    | .inr r => tensorPrnt_site_left B B' r
  have liftR : ∀ x : Nat ⊕ Fin n', lift (B.tensor B' hB) (embR n x) = embR p (lift B' x) := fun
    | .inl _ => rfl
    | .inr r => tensorPrnt_site_right B B' r
  apply ext
  · funext v
    exact orCtrl_interchange A.ctrl A'.ctrl B.ctrl B'.ctrl v (hA'B v)
  · funext w
    show compPrnt (B.tensor B' hB) (A.tensor A' hA) w =
      tensorPrnt (B.comp A h₀) (B'.comp A' h₁) w
    cases w with
    | inl i =>
        rcases fin_add_split i with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · show lift (B.tensor B' hB) (tensorPrnt A A' (.inl (Fin.castAdd m' s))) = _
          rw [tensorPrnt_site_left, tensorPrnt_site_left, liftL]
          rfl
        · show lift (B.tensor B' hB) (tensorPrnt A A' (.inl (Fin.natAdd m s))) = _
          rw [tensorPrnt_site_right, tensorPrnt_site_right, liftR]
          rfl
    | inr v =>
        cases hAv : A.ctrl v with
        | some c =>
            rw [compPrnt_of_some _ _ (show (A.tensor A' hA).ctrl v = some c from orCtrl_of_some hAv),
              tensorPrnt_node_left (B.comp A h₀) (B'.comp A' h₁)
                (show (B.comp A h₀).ctrl v = some c from compCtrl_of_some B A hAv)]
            show lift (B.tensor B' hB) (tensorPrnt A A' (.inr v)) = embL p' (compPrnt B A (.inr v))
            rw [tensorPrnt_node_left A A' hAv, compPrnt_of_some B A hAv, liftL]
        | none =>
            cases hA'v : A'.ctrl v with
            | some c =>
                have hBv : B.ctrl v = none := hA'B v (by rw [hA'v]; exact fun h' => nomatch h')
                rw [compPrnt_of_some _ _
                    (show (A.tensor A' hA).ctrl v = some c from (orCtrl_of_none hAv).trans hA'v),
                  tensorPrnt_node_right (B.comp A h₀) (B'.comp A' h₁)
                    (show (B.comp A h₀).ctrl v = none from (compCtrl_of_none B A hAv).trans hBv)]
                show lift (B.tensor B' hB) (tensorPrnt A A' (.inr v)) =
                  embR p (compPrnt B' A' (.inr v))
                rw [tensorPrnt_node_right A A' hAv, compPrnt_of_some B' A' hA'v, liftR]
            | none =>
                rw [compPrnt_of_none _ _
                  (show (A.tensor A' hA).ctrl v = none from (orCtrl_of_none hAv).trans hA'v)]
                show tensorPrnt B B' (.inr v) = tensorPrnt (B.comp A h₀) (B'.comp A' h₁) (.inr v)
                cases hBv : B.ctrl v with
                | some c =>
                    rw [tensorPrnt_node_left B B' hBv, tensorPrnt_node_left (B.comp A h₀)
                      (B'.comp A' h₁)
                      (show (B.comp A h₀).ctrl v = some c from (compCtrl_of_none B A hAv).trans hBv)]
                    show embL p' (B.prnt (.inr v)) = embL p' (compPrnt B A (.inr v))
                    rw [compPrnt_of_none B A hAv]
                | none =>
                    rw [tensorPrnt_node_right B B' hBv, tensorPrnt_node_right (B.comp A h₀)
                      (B'.comp A' h₁)
                      (show (B.comp A h₀).ctrl v = none from (compCtrl_of_none B A hAv).trans hBv)]
                    show embR p (B'.prnt (.inr v)) = embR p (compPrnt B' A' (.inr v))
                    rw [compPrnt_of_none B' A' hA'v]

/-- **The tensor of identities is the identity**: `id_m ⊗ id_{m'} = id_{m+m'}`. -/
theorem id_tensor (m m' : Nat) (h : (id m : PlG S m m).Disjoint (id m')) :
    (id m).tensor (id m') h = id (m + m') := by
  apply ext
  · rfl
  · funext w
    cases w with
    | inl i =>
        rcases fin_add_split i with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · exact tensorPrnt_site_left (id m) (id m') s
        · exact tensorPrnt_site_right (id m) (id m') s
    | inr v => rfl

/-- **Tensoring with `id₀` changes no place graph**: `A ⊗ id₀ = A`, the
    widths `m + 0`, `n + 0` being `m`, `n` (the place graph of
    `R ⊗ id_⟨0, X⟩`). -/
theorem tensor_id_zero {m n : Nat} (A : PlG S m n) (h : A.Disjoint (id 0 : PlG S 0 0)) :
    A.tensor (id 0) h = A := by
  have hL : ∀ x : Nat ⊕ Fin n, embL 0 x = x := fun
    | .inl _ => rfl
    | .inr _ => rfl
  apply ext
  · funext v
    show orCtrl A.ctrl (fun _ => none) v = A.ctrl v
    cases hA : A.ctrl v with
    | some c => exact orCtrl_of_some hA
    | none => exact orCtrl_of_none hA
  · funext w
    cases w with
    | inl i =>
        rcases fin_add_split i with ⟨s, rfl⟩ | ⟨s, _⟩
        · exact (tensorPrnt_site_left A (id 0) s).trans (hL _)
        · exact s.elim0
    | inr v =>
        cases hA : A.ctrl v with
        | some c => exact (tensorPrnt_node_left A (id 0) hA).trans (hL _)
        | none => exact (tensorPrnt_node_right A (id 0) hA).trans (A.junk v hA).symm

/-- A place of `A` barren in the tensor is barren in `A`. -/
theorem barren_tensor_left {m n m' n' : Nat} {A : PlG S m n} {A' : PlG S m' n'}
    {h : A.Disjoint A'} {x : Nat ⊕ Fin n} (hb : (A.tensor A' h).Barren (embL n' x)) :
    A.Barren x := by
  intro w hw hp
  obtain ⟨w', hw', e⟩ := tensor_child_left A A' w hw
  exact hb w' hw' (e.trans (congrArg (embL n') hp))

/-- A place of `A'` barren in the tensor is barren in `A'`. -/
theorem barren_tensor_right {m n m' n' : Nat} {A : PlG S m n} {A' : PlG S m' n'}
    {h : A.Disjoint A'} {x : Nat ⊕ Fin n'} (hb : (A.tensor A' h).Barren (embR n x)) :
    A'.Barren x := by
  intro w hw hp
  obtain ⟨w', hw', e⟩ := tensor_child_right A A' h w hw
  exact hb w' hw' (e.trans (congrArg (embR n) hp))

/-- **Tensors of hard place graphs are hard** (TR-580 Thm 9.4 for ´BIG_h). -/
theorem hard_tensor {m n m' n' : Nat} {A : PlG S m n} {A' : PlG S m' n'} (h : A.Disjoint A')
    (hA : A.Hard) (hA' : A'.Hard) : (A.tensor A' h).Hard := by
  refine ⟨fun r hb => ?_, fun v c hc ha hb => ?_⟩
  · rcases fin_add_split r with ⟨r₀, rfl⟩ | ⟨r₁, rfl⟩
    · exact hA.1 r₀ (barren_tensor_left (x := .inr r₀) hb)
    · exact hA'.1 r₁ (barren_tensor_right (x := .inr r₁) hb)
  · cases hAv : A.ctrl v with
    | some c' =>
        have e : c' = c := Option.some.inj ((orCtrl_of_some hAv).symm.trans hc)
        subst e
        exact hA.2 v c' hAv ha (barren_tensor_left (x := .inl v) hb)
    | none =>
        exact hA'.2 v c ((orCtrl_of_none hAv).symm.trans hc) ha
          (barren_tensor_right (x := .inl v) hb)

end PlG

/-! ## Link graphs -/

namespace LiG

/-- The links of a tensor: the union of the link maps, an inner name linked
    as in `A` when `A` links it, a port as in the factor of its node. -/
def tensorLink {X Y X' Y' : NSet} (A : LiG S X Y) (A' : LiG S X' Y') : Pt → Option Lk
  | .name x => match A.link (.name x) with
    | some l => some l
    | none => A'.link (.name x)
  | .port v i => match A.ctrl v with
    | some _ => A.link (.port v i)
    | none => A'.link (.port v i)

section TensorLink

variable {X Y X' Y' : NSet} (A : LiG S X Y) (A' : LiG S X' Y')

/-- An inner name of `A` is linked as in `A`. -/
theorem tensorLink_name_left {x : Nat} (h : X.mem x = true) :
    tensorLink A A' (.name x) = A.link (.name x) := by
  show (match A.link (.name x) with | some l => some l | none => _) = _
  cases hA : A.link (.name x) with
  | some l => rfl
  | none =>
      have e := A.dom_name x
      rw [hA, h] at e
      exact nomatch e

/-- A name not an inner name of `A` is linked as in `A'`. -/
theorem tensorLink_name_right {x : Nat} (h : X.mem x = false) :
    tensorLink A A' (.name x) = A'.link (.name x) := by
  show (match A.link (.name x) with | some l => some l | none => _) = _
  rw [A.link_name_none h]

/-- A port of a node of `A` is linked as in `A`. -/
theorem tensorLink_port_of_some {v : Nat} {c : Ctrl} (h : A.ctrl v = some c) (i : Nat) :
    tensorLink A A' (.port v i) = A.link (.port v i) := by
  show (match A.ctrl v with | some _ => _ | none => _) = _
  rw [h]

/-- Off the nodes of `A`, a port is linked as in `A'`. -/
theorem tensorLink_port_of_none {v : Nat} (h : A.ctrl v = none) (i : Nat) :
    tensorLink A A' (.port v i) = A'.link (.port v i) := by
  show (match A.ctrl v with | some _ => _ | none => _) = _
  rw [h]

/-- Every link of the tensor is a link of `A` or of `A'`. -/
theorem tensorLink_cases (p : Pt) :
    tensorLink A A' p = A.link p ∨ tensorLink A A' p = A'.link p := by
  cases p with
  | name x =>
      cases hx : X.mem x with
      | true => exact .inl (tensorLink_name_left A A' hx)
      | false => exact .inr (tensorLink_name_right A A' hx)
  | port v i =>
      cases hA : A.ctrl v with
      | some c => exact .inl (tensorLink_port_of_some A A' hA i)
      | none => exact .inr (tensorLink_port_of_none A A' hA i)

end TensorLink

set_option linter.unusedVariables false in
/-- **The tensor product of link graphs** `A ⊗ A' : X ∪ X' → Y ∪ Y'` (TR-580
    Def 8.5), defined when the supports are disjoint and the inner and the
    outer names are disjoint: the union of the link maps.  The conditions
    `hX`, `hY` on names are TR-580's definedness conditions; the union is
    well formed without them, and bifunctoriality (`tensor_comp`) uses the
    one on the shared middle face. -/
def tensor {X Y X' Y' : NSet} (A : LiG S X Y) (A' : LiG S X' Y') (h : A.Disjoint A')
    (hX : X.Disjoint X') (hY : Y.Disjoint Y') : LiG S (X.union X') (Y.union Y') where
  ctrl := orCtrl A.ctrl A'.ctrl
  edge := fun v => A.edge v || A'.edge v
  link := tensorLink A A'
  bound := tightB (fun v => (orCtrl A.ctrl A'.ctrl v).isSome || (A.edge v || A'.edge v))
    (A.bound + A'.bound)
  bound_spec := tightB_spec _ _ (fun v hv => by
    have hA := bor_false (A.bound_spec v (Nat.le_trans (Nat.le_add_right _ _) hv))
    have hB := bor_false (A'.bound_spec v (Nat.le_trans (Nat.le_add_left _ _) hv))
    show ((orCtrl A.ctrl A'.ctrl v).isSome || (A.edge v || A'.edge v)) = false
    rw [orCtrl_of_none (none_of_isSome_false hA.1), hB.1, hA.2, hB.2]
    rfl)
  bound_tight := tightB_tight _ _
  node_edge := by
    intro v hv
    show (A.edge v || A'.edge v) = false
    cases hA : A.ctrl v with
    | some c =>
        have hAn : A.ctrl v ≠ none := by rw [hA]; exact fun h' => nomatch h'
        rw [A.node_edge v hAn]
        cases hBe : A'.edge v with
        | false => rfl
        | true => exact absurd ⟨A.supp_of_node hAn, A'.supp_of_edge hBe⟩ (h v)
    | none =>
        rw [orCtrl_of_none hA] at hv
        rw [A'.node_edge v hv]
        cases hAe : A.edge v with
        | false => rfl
        | true => exact absurd ⟨A.supp_of_edge hAe, A'.supp_of_node hv⟩ (h v)
  dom_name := by
    intro x
    show (tensorLink A A' (.name x)).isSome = (X.mem x || X'.mem x)
    cases hx : X.mem x with
    | true => rw [tensorLink_name_left A A' hx, A.dom_name x, hx]; rfl
    | false => rw [tensorLink_name_right A A' hx, A'.dom_name x]; rfl
  dom_port := by
    intro v i
    cases hA : A.ctrl v with
    | some c =>
        rw [tensorLink_port_of_some A A' hA i, A.dom_port v i]
        exact portB_congr (S := S) ((orCtrl_of_some hA).trans hA.symm).symm i
    | none =>
        rw [tensorLink_port_of_none A A' hA i, A'.dom_port v i]
        exact portB_congr (S := S) (orCtrl_of_none hA).symm i
  cod_edge := by
    intro p e hp
    show (A.edge e || A'.edge e) = true
    rcases tensorLink_cases A A' p with e' | e'
    · rw [e'] at hp
      rw [A.cod_edge p e hp]
      rfl
    · rw [e'] at hp
      rw [A'.cod_edge p e hp]
      cases A.edge e <;> rfl
  cod_name := by
    intro p y hp
    show (Y.mem y || Y'.mem y) = true
    rcases tensorLink_cases A A' p with e' | e'
    · rw [e'] at hp
      rw [A.cod_name p y hp]
      rfl
    · rw [e'] at hp
      rw [A'.cod_name p y hp]
      cases Y.mem y <;> rfl

/-- `|A ⊗ A'| = |A| ∪ |A'|`. -/
theorem supp_tensor {X Y X' Y' : NSet} (A : LiG S X Y) (A' : LiG S X' Y') (h : A.Disjoint A')
    (hX : X.Disjoint X') (hY : Y.Disjoint Y') (v : Nat) :
    (A.tensor A' h hX hY).supp v = (A.supp v || A'.supp v) := by
  show ((orCtrl A.ctrl A'.ctrl v).isSome || (A.edge v || A'.edge v)) =
    (((A.ctrl v).isSome || A.edge v) || ((A'.ctrl v).isSome || A'.edge v))
  cases hA : A.ctrl v with
  | some c => rw [orCtrl_of_some hA]; rfl
  | none =>
      rw [orCtrl_of_none hA]
      cases A.edge v <;> cases A'.edge v <;> cases (A'.ctrl v).isSome <;> rfl

/-- **Bifunctoriality, link graphs** (TR-580 Thm 9.4):
    `(B ⊗ B') ∘ (A ⊗ A') = (B ∘ A) ⊗ (B' ∘ A')`, both sides defined. -/
theorem tensor_comp {X Y Z X' Y' Z' : NSet} (A : LiG S X Y) (A' : LiG S X' Y') (B : LiG S Y Z)
    (B' : LiG S Y' Z') (hA : A.Disjoint A') (hB : B.Disjoint B') (hX : X.Disjoint X')
    (hY : Y.Disjoint Y') (hZ : Z.Disjoint Z')
    (hd : (A.tensor A' hA hX hY).Disjoint (B.tensor B' hB hY hZ)) (h₀ : A.Disjoint B)
    (h₁ : A'.Disjoint B') (h₂ : (B.comp A h₀).Disjoint (B'.comp A' h₁)) :
    (B.tensor B' hB hY hZ).comp (A.tensor A' hA hX hY) hd =
      (B.comp A h₀).tensor (B'.comp A' h₁) h₂ hX hZ := by
  have hA'B : ∀ v, A'.ctrl v ≠ none → B.ctrl v = none := by
    intro v hv
    cases hBv : B.ctrl v with
    | none => rfl
    | some c =>
        refine absurd ⟨?_, ?_⟩ (hd v)
        · rw [supp_tensor, A'.supp_of_node hv]
          cases A.supp v <;> rfl
        · rw [supp_tensor, B.supp_of_node (by rw [hBv]; exact fun h' => nomatch h')]
          rfl
  have bindL : ∀ o : Option Lk, (∀ y, o = some (.name y) → Y.mem y = true) →
      o.bind (liftL (B.tensor B' hB hY hZ)) = o.bind (liftL B) := by
    intro o ho
    cases o with
    | none => rfl
    | some l =>
        cases l with
        | edge e => rfl
        | name y => exact tensorLink_name_left B B' (ho y rfl)
  have bindR : ∀ o : Option Lk, (∀ y, o = some (.name y) → Y'.mem y = true) →
      o.bind (liftL (B.tensor B' hB hY hZ)) = o.bind (liftL B') := by
    intro o ho
    cases o with
    | none => rfl
    | some l =>
        cases l with
        | edge e => rfl
        | name y =>
            have hy : Y.mem y = false := by
              cases hy : Y.mem y with
              | false => rfl
              | true => exact absurd ⟨hy, ho y rfl⟩ (hY y)
            exact tensorLink_name_right B B' hy
  apply ext
  · funext v
    exact orCtrl_interchange A.ctrl A'.ctrl B.ctrl B'.ctrl v (hA'B v)
  · funext v
    show ((A.edge v || A'.edge v) || (B.edge v || B'.edge v)) =
      ((A.edge v || B.edge v) || (A'.edge v || B'.edge v))
    cases A.edge v <;> cases A'.edge v <;> cases B.edge v <;> cases B'.edge v <;> rfl
  · funext p
    show compLink (B.tensor B' hB hY hZ) (A.tensor A' hA hX hY) p =
      tensorLink (B.comp A h₀) (B'.comp A' h₁) p
    cases p with
    | name x =>
        show (tensorLink A A' (.name x)).bind (liftL (B.tensor B' hB hY hZ)) = _
        cases hx : X.mem x with
        | true =>
            rw [tensorLink_name_left A A' hx, tensorLink_name_left (B.comp A h₀) (B'.comp A' h₁) hx,
              bindL _ (fun y e => A.cod_name _ y e)]
            rfl
        | false =>
            rw [tensorLink_name_right A A' hx,
              tensorLink_name_right (B.comp A h₀) (B'.comp A' h₁) hx,
              bindR _ (fun y e => A'.cod_name _ y e)]
            rfl
    | port v i =>
        cases hAv : A.ctrl v with
        | some c =>
            rw [compLink_port_of_some _ _
                (show (A.tensor A' hA hX hY).ctrl v = some c from orCtrl_of_some hAv),
              tensorLink_port_of_some (B.comp A h₀) (B'.comp A' h₁)
                (show (B.comp A h₀).ctrl v = some c from compCtrl_of_some B A hAv)]
            show (tensorLink A A' (.port v i)).bind (liftL (B.tensor B' hB hY hZ)) =
              compLink B A (.port v i)
            rw [tensorLink_port_of_some A A' hAv, compLink_port_of_some B A hAv,
              bindL _ (fun y e => A.cod_name _ y e)]
        | none =>
            cases hA'v : A'.ctrl v with
            | some c =>
                have hBv : B.ctrl v = none := hA'B v (by rw [hA'v]; exact fun h' => nomatch h')
                rw [compLink_port_of_some _ _
                    (show (A.tensor A' hA hX hY).ctrl v = some c from
                      (orCtrl_of_none hAv).trans hA'v),
                  tensorLink_port_of_none (B.comp A h₀) (B'.comp A' h₁)
                    (show (B.comp A h₀).ctrl v = none from (compCtrl_of_none B A hAv).trans hBv)]
                show (tensorLink A A' (.port v i)).bind (liftL (B.tensor B' hB hY hZ)) =
                  compLink B' A' (.port v i)
                rw [tensorLink_port_of_none A A' hAv, compLink_port_of_some B' A' hA'v,
                  bindR _ (fun y e => A'.cod_name _ y e)]
            | none =>
                rw [compLink_port_of_none _ _
                  (show (A.tensor A' hA hX hY).ctrl v = none from (orCtrl_of_none hAv).trans hA'v)]
                show tensorLink B B' (.port v i) = tensorLink (B.comp A h₀) (B'.comp A' h₁) (.port v i)
                cases hBv : B.ctrl v with
                | some c =>
                    rw [tensorLink_port_of_some B B' hBv, tensorLink_port_of_some (B.comp A h₀)
                      (B'.comp A' h₁)
                      (show (B.comp A h₀).ctrl v = some c from (compCtrl_of_none B A hAv).trans hBv)]
                    exact (compLink_port_of_none B A hAv i).symm
                | none =>
                    rw [tensorLink_port_of_none B B' hBv, tensorLink_port_of_none (B.comp A h₀)
                      (B'.comp A' h₁)
                      (show (B.comp A h₀).ctrl v = none from (compCtrl_of_none B A hAv).trans hBv)]
                    exact (compLink_port_of_none B' A' hA'v i).symm

/-- **The tensor of identities is the identity**: `id_X ⊗ id_{X'} = id_{X ∪ X'}`. -/
theorem id_tensor (X X' : NSet) (h : (id X : LiG S X X).Disjoint (id X'))
    (hX : X.Disjoint X') : (id X).tensor (id X') h hX hX = id (X.union X') := by
  apply ext
  · rfl
  · rfl
  · funext p
    cases p with
    | name x =>
        show tensorLink (id X) (id X') (.name x) =
          if (X.mem x || X'.mem x) = true then some (Lk.name x) else none
        cases hx : X.mem x with
        | true =>
            rw [tensorLink_name_left (id X) (id X') hx]
            show (if X.mem x = true then some (Lk.name x) else none) = _
            rw [hx]
            rfl
        | false =>
            rw [tensorLink_name_right (id X) (id X') hx]
            rfl
    | port v i => rfl

end LiG

/-! ## Bigraphs -/

namespace Big

/-- **The tensor product of bigraphs** `A ⊗ A' : I ⊗ I' → J ⊗ J'` (TR-580
    Def 9.3): `⟨A^P ⊗ A'^P, A^L ⊗ A'^L⟩`, defined when the supports are
    disjoint and the inner and the outer names are disjoint. -/
def tensor {I J I' J' : Face} (A : Big S I J) (A' : Big S I' J') (h : A.L.Disjoint A'.L)
    (hX : I.names.Disjoint I'.names) (hY : J.names.Disjoint J'.names) :
    Big S (I.tensor I') (J.tensor J') :=
  ⟨A.P.tensor A'.P (disjointP h), A.L.tensor A'.L h hX hY, by
    show orCtrl A.P.ctrl A'.P.ctrl = orCtrl A.L.ctrl A'.L.ctrl
    rw [A.ctrl_eq, A'.ctrl_eq]⟩

/-- **Bifunctoriality** (TR-580 Thm 9.4):
    `(B ⊗ B') ∘ (A ⊗ A') = (B ∘ A) ⊗ (B' ∘ A')`, whenever both sides are
    defined. -/
theorem tensor_comp {I J K I' J' K' : Face} (A : Big S I J) (A' : Big S I' J') (B : Big S J K)
    (B' : Big S J' K') (hA : A.L.Disjoint A'.L) (hB : B.L.Disjoint B'.L)
    (hX : I.names.Disjoint I'.names) (hY : J.names.Disjoint J'.names)
    (hZ : K.names.Disjoint K'.names) (hd : (A.tensor A' hA hX hY).L.Disjoint (B.tensor B' hB hY hZ).L)
    (h₀ : A.L.Disjoint B.L) (h₁ : A'.L.Disjoint B'.L)
    (h₂ : (B.comp A h₀).L.Disjoint (B'.comp A' h₁).L) :
    (B.tensor B' hB hY hZ).comp (A.tensor A' hA hX hY) hd =
      (B.comp A h₀).tensor (B'.comp A' h₁) h₂ hX hZ :=
  ext (PlG.tensor_comp A.P A'.P B.P B'.P (disjointP hA) (disjointP hB) (disjointP hd)
      (disjointP h₀) (disjointP h₁) (disjointP h₂))
    (LiG.tensor_comp A.L A'.L B.L B'.L hA hB hX hY hZ hd h₀ h₁ h₂)

/-- **The tensor of identities is the identity**: `id_I ⊗ id_{I'} = id_{I ⊗ I'}`. -/
theorem id_tensor (I I' : Face) (h : (id I : Big S I I).L.Disjoint (id I' : Big S I' I').L)
    (hX : I.names.Disjoint I'.names) : (id I).tensor (id I') h hX hX = id (I.tensor I') :=
  ext (PlG.id_tensor I.width I'.width (disjointP h)) (LiG.id_tensor I.names I'.names h hX)

end Big

end Bigraph.Concrete

