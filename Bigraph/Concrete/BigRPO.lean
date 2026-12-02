/-
  **RPOs for concrete pure bigraphs** (TR-580 Cor 9.6,
  [JM04, §9]): an RPO of bigraphs is a place-graph RPO paired with a link-graph RPO.
  TR-580's proof is short: each pair in the triple combines because its
  place and link parts share a node set, and the RPO property then follows
  by diagram chasing.

  The node sets are the point.  Construction 7.7 gives the legs the nodes
  `V₁ − V₂` and `V₀ − V₂` and the top the nodes `V₃`; so does Construction
  8.8; so the two RPOs pair (`plg_rpo_ctrl`, and the link-graph obligation
  `LinkRPOCtrl`).  A mediator's nodes are forced by the composites it makes
  (`plg_comp_ctrl`, `lig_comp_ctrl`), so the two mediators pair as well.
-/
import Bigraph.Concrete.Big
import Bigraph.Concrete.PlaceRPOMain

set_option autoImplicit false

namespace Bigraph.Concrete

variable {Ctrl : Type} {S : Sig Ctrl}

/-- The controls of `c'` off the nodes of `c`: `c' ↾ (V' − V)`. -/
def offCtrl (c c' : Nat → Option Ctrl) (v : Nat) : Option Ctrl :=
  match c v with
  | some _ => none
  | none => c' v

/-- **RPOs in place graphs, with their node sets**: the legs have the nodes
    `V₁ − V₂`, `V₀ − V₂`, the top the nodes `V₃` of `D₀` outside `A₁`. -/
theorem plg_rpo_ctrl {ℓ m₀ m₁ p : Nat} (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) (D₀ : PlG S m₀ p)
    (D₁ : PlG S m₁ p) (hD : (PLG S).IsBound A₀ A₁ D₀ D₁) :
    ∃ b : (PLG S).RelBound A₀ A₁ D₀ D₁, (PLG S).IsRPO b ∧
      b.h₀.ctrl = offCtrl A₀.ctrl A₁.ctrl ∧ b.h₁.ctrl = offCtrl A₁.ctrl A₀.ctrl ∧
        b.h.ctrl = offCtrl A₁.ctrl D₀.ctrl := by
  exact ⟨PlaceRPO.cand (PlaceRPO.boundHyp hD), PlaceRPO.cand_rpo _, rfl, rfl, rfl⟩

/-- **The link-graph half**, as the obligation the pairing needs: link-graph
    RPOs with the same node sets (TR-580 Construction 8.8). -/
def LinkRPOCtrl (S : Sig Ctrl) : Prop :=
  ∀ {W X₀ X₁ Z : NSet} (A₀ : LiG S W X₀) (A₁ : LiG S W X₁) (D₀ : LiG S X₀ Z)
    (D₁ : LiG S X₁ Z), (LIG S).IsBound A₀ A₁ D₀ D₁ →
      ∃ b : (LIG S).RelBound A₀ A₁ D₀ D₁, (LIG S).IsRPO b ∧
        b.h₀.ctrl = offCtrl A₀.ctrl A₁.ctrl ∧ b.h₁.ctrl = offCtrl A₁.ctrl A₀.ctrl ∧
          b.h.ctrl = offCtrl A₁.ctrl D₀.ctrl

/-- **A place-graph mediator's nodes are forced**: if `j ∘ b = c` then `j`
    has the nodes of `c` outside `b`. -/
theorem plg_comp_ctrl {m n p : Nat} {j : PlG S n p} {b : PlG S m n} {c : PlG S m p}
    (h : (PLG S).Comp j b c) (v : Nat) : j.ctrl v = offCtrl b.ctrl c.ctrl v := by
  obtain ⟨hd, rfl⟩ := h
  show j.ctrl v = (match b.ctrl v with | some _ => none | none => PlG.compCtrl j b v)
  cases hb : b.ctrl v with
  | some c' =>
      cases hj : j.ctrl v with
      | none => rfl
      | some c'' =>
          exact absurd ⟨(show b.ctrl v ≠ none by rw [hb]; exact fun h => nomatch h),
            (show j.ctrl v ≠ none by rw [hj]; exact fun h => nomatch h)⟩ (hd v)
  | none => exact (PlG.compCtrl_of_none j b hb).symm

/-- **A link-graph mediator's nodes are forced**, likewise. -/
theorem lig_comp_ctrl {X Y Z : NSet} {j : LiG S Y Z} {b : LiG S X Y} {c : LiG S X Z}
    (h : (LIG S).Comp j b c) (v : Nat) : j.ctrl v = offCtrl b.ctrl c.ctrl v := by
  obtain ⟨hd, rfl⟩ := h
  show j.ctrl v = (match b.ctrl v with | some _ => none | none => LiG.compCtrl j b v)
  cases hb : b.ctrl v with
  | some c' =>
      cases hj : j.ctrl v with
      | none => rfl
      | some c'' =>
          exact absurd ⟨b.supp_of_node (by rw [hb]; exact fun h => nomatch h),
            j.supp_of_node (by rw [hj]; exact fun h => nomatch h)⟩ (hd v)
  | none => exact (LiG.compCtrl_of_none j b hb).symm

/-- `offCtrl` reads only the control maps. -/
theorem offCtrl_congr {c₁ c₂ c₁' c₂' : Nat → Option Ctrl} (h₁ : c₁ = c₁') (h₂ : c₂ = c₂') :
    offCtrl c₁ c₂ = offCtrl c₁' c₂' := by
  rw [h₁, h₂]

section Pair

variable {I I₀ I₁ K : Face} {A₀ : Big S I I₀} {A₁ : Big S I I₁} {D₀ : Big S I₀ K}
  {D₁ : Big S I₁ K}

/-- **A place-graph and a link-graph relative bound on the same nodes,
    paired** into a relative bound of bigraphs (TR-580 Cor 9.6: the two
    halves combine because they share a node set). -/
def Big.pairRB (bp : (PLG S).RelBound A₀.P A₁.P D₀.P D₁.P)
    (bl : (LIG S).RelBound A₀.L A₁.L D₀.L D₁.L)
    (e₀ : bp.h₀.ctrl = bl.h₀.ctrl) (e₁ : bp.h₁.ctrl = bl.h₁.ctrl) (e : bp.h.ctrl = bl.h.ctrl) :
    (BIG S).RelBound A₀ A₁ D₀ D₁ :=
  let O : Face := ⟨bp.obj, bl.obj⟩
  let B₀ : Big S I₀ O := ⟨bp.h₀, bl.h₀, e₀⟩
  let B₁ : Big S I₁ O := ⟨bp.h₁, bl.h₁, e₁⟩
  let B : Big S O K := ⟨bp.h, bl.h, e⟩
  have hbound : (BIG S).IsBound A₀ A₁ B₀ B₁ := by
    obtain ⟨xP, x₀P, x₁P⟩ := bp.bound
    obtain ⟨xL, x₀L, x₁L⟩ := bl.bound
    have hx : xP.ctrl = xL.ctrl := comp_ctrl_eq (B := B₀) (A := A₀) x₀P x₀L
    exact ⟨⟨xP, xL, hx⟩, big_comp_mk (B := B₀) hx x₀P x₀L, big_comp_mk (B := B₁) hx x₁P x₁L⟩
  ⟨O, B₀, B₁, B, hbound, big_comp_of_proj (B := B) (A := B₀) bp.c₀ bl.c₀,
    big_comp_of_proj (B := B) (A := B₁) bp.c₁ bl.c₁⟩

/-- **The pair of two RPOs is an RPO** (in TR-580, by diagram chasing):
    a mediator's two halves have the same
    nodes (`plg_comp_ctrl`, `lig_comp_ctrl`), so they pair. -/
theorem Big.pairRB_rpo (bp : (PLG S).RelBound A₀.P A₁.P D₀.P D₁.P)
    (bl : (LIG S).RelBound A₀.L A₁.L D₀.L D₁.L)
    (e₀ : bp.h₀.ctrl = bl.h₀.ctrl) (e₁ : bp.h₁.ctrl = bl.h₁.ctrl) (e : bp.h.ctrl = bl.h.ctrl)
    (rpoP : (PLG S).IsRPO bp) (rpoL : (LIG S).IsRPO bl) :
    (BIG S).IsRPO (Big.pairRB bp bl e₀ e₁ e) := by
  intro Kb
  obtain ⟨KO, K₀, K₁, KB, ⟨Y, y₀, y₁⟩, k₀, k₁⟩ := Kb
  obtain ⟨y₀P, y₀L⟩ := big_comp_proj y₀
  obtain ⟨y₁P, y₁L⟩ := big_comp_proj y₁
  obtain ⟨k₀P, k₀L⟩ := big_comp_proj k₀
  obtain ⟨k₁P, k₁L⟩ := big_comp_proj k₁
  obtain ⟨jP, ⟨m₀P, m₁P, m₂P⟩, uP⟩ :=
    rpoP ⟨KO.width, K₀.P, K₁.P, KB.P, ⟨Y.P, y₀P, y₁P⟩, k₀P, k₁P⟩
  obtain ⟨jL, ⟨m₀L, m₁L, m₂L⟩, uL⟩ :=
    rpoL ⟨KO.names, K₀.L, K₁.L, KB.L, ⟨Y.L, y₀L, y₁L⟩, k₀L, k₁L⟩
  have ej : jP.ctrl = jL.ctrl := by
    funext v
    rw [plg_comp_ctrl m₀P v, lig_comp_ctrl m₀L v]
    exact congrFun (offCtrl_congr e₀ K₀.ctrl_eq) v
  let j : Big S (Big.pairRB bp bl e₀ e₁ e).obj KO := ⟨jP, jL, ej⟩
  refine ⟨j, ⟨big_comp_of_proj (B := j) (A := (Big.pairRB bp bl e₀ e₁ e).h₀) m₀P m₀L,
    big_comp_of_proj (B := j) (A := (Big.pairRB bp bl e₀ e₁ e).h₁) m₁P m₁L,
    big_comp_of_proj (B := KB) (A := j) m₂P m₂L⟩, ?_⟩
  intro j' ⟨n₀, n₁, n₂⟩
  obtain ⟨n₀P, n₀L⟩ := big_comp_proj n₀
  obtain ⟨n₁P, n₁L⟩ := big_comp_proj n₁
  obtain ⟨n₂P, n₂L⟩ := big_comp_proj n₂
  exact Big.ext (uP j'.P ⟨n₀P, n₁P, n₂P⟩) (uL j'.L ⟨n₀L, n₁L, n₂L⟩)

/-- The place-graph bound under a bound of bigraphs. -/
theorem Big.isBound_P (hD : (BIG S).IsBound A₀ A₁ D₀ D₁) :
    (PLG S).IsBound A₀.P A₁.P D₀.P D₁.P := by
  obtain ⟨X, h₀, h₁⟩ := hD
  exact ⟨X.P, (big_comp_proj h₀).1, (big_comp_proj h₁).1⟩

/-- The link-graph bound under a bound of bigraphs. -/
theorem Big.isBound_L (hD : (BIG S).IsBound A₀ A₁ D₀ D₁) :
    (LIG S).IsBound A₀.L A₁.L D₀.L D₁.L := by
  obtain ⟨X, h₀, h₁⟩ := hD
  exact ⟨X.L, (big_comp_proj h₀).2, (big_comp_proj h₁).2⟩

end Pair

/-- **TR-580 Corollary 9.6 (RPOs for bigraphs)**, given the link-graph half:
    the place-graph RPO and the link-graph RPO pair into an RPO of bigraphs
    (`Big.pairRB`; computed, with Construction 8.8 for the link half, as
    `Big.rpo`). -/
theorem big_rpo_of (hlink : LinkRPOCtrl S) {I I₀ I₁ K : Face} (A₀ : Big S I I₀)
    (A₁ : Big S I I₁) (D₀ : Big S I₀ K) (D₁ : Big S I₁ K) (hD : (BIG S).IsBound A₀ A₁ D₀ D₁) :
    ∃ b : (BIG S).RelBound A₀ A₁ D₀ D₁, (BIG S).IsRPO b := by
  obtain ⟨bp, rpoP, c₀P, c₁P, cP⟩ := plg_rpo_ctrl A₀.P A₁.P D₀.P D₁.P (Big.isBound_P hD)
  obtain ⟨bl, rpoL, c₀L, c₁L, cL⟩ := hlink A₀.L A₁.L D₀.L D₁.L (Big.isBound_L hD)
  have e₀ : bp.h₀.ctrl = bl.h₀.ctrl := by
    rw [c₀P, c₀L, A₀.ctrl_eq, A₁.ctrl_eq]
  have e₁ : bp.h₁.ctrl = bl.h₁.ctrl := by
    rw [c₁P, c₁L, A₀.ctrl_eq, A₁.ctrl_eq]
  have e : bp.h.ctrl = bl.h.ctrl := by
    rw [cP, cL, A₁.ctrl_eq, D₀.ctrl_eq]
  exact ⟨Big.pairRB bp bl e₀ e₁ e, Big.pairRB_rpo bp bl e₀ e₁ e rpoP rpoL⟩

end Bigraph.Concrete

