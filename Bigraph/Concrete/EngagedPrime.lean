/-
  **Engaged transitions of prime agents** (TR-580 Thm 13.7, Case 1).

  Case 1 of the proof of TR-580 Theorem 13.7 needs that an engaged
  transition `a —L▷ a'` of a prime agent, with a simple redex, is in FPE:
  that its target interface is prime.  The argument, here in ´BIG_h:

  * the leg `L` of an IPO `(L, D)` for `(a, r)` has only nodes of `r`
    (`ipo_node_left`): `L` factors through the leg of an RPO for the bound
    `(L, D)`, and that leg has the nodes of `r` outside `a` (TR-580
    Constructions 7.7 and 8.8, `plg_rpo_ctrl`);
  * so if `a` and `r` are prime and share a node `v`, then every root of `L`
    is the root of `v` in `L ∘ a = D ∘ r` (`width_of_ipo_overlap`): a root of
    the hard `L` has a child, either the one site of `L`, under which `v`
    lies, or a node of `L`, a node of `r`, in the one region of `r` with `v`;
  * an engaged transition has such a `v` (`fpe_of_engaged`): the agent shares
    support with `π(|R|)`, and an open `R` has no edges, so `v` is a node of
    `R`, hence of the ground redex `r`, hence not an edge of `a`.

  `genRule_supp_of_m`: for a parameter-free rule (`m = 0`) the parameter
  `d : ε → ⟨0, ∅⟩ ⊗ ⟨0, X⟩` is empty (width zero, so no nodes; discrete, so
  no edges), and the support of the ground redex is `π(|R|)`.
-/
import Bigraph.Concrete.Parametric

set_option autoImplicit false

namespace Bigraph.Concrete

variable {Ctrl : Type} {S : Sig Ctrl}

namespace EngagedPrime

/-! ## Nodes and roots -/

/-- A node of the inner factor is a node of the composite. -/
theorem node_of_comp_right {I J K : Face} {B : Big S J K} {A : Big S I J} {C : Big S I K}
    (h : (BIG S).Comp B A C) {v : Nat} (hv : A.P.ctrl v ≠ none) : C.P.ctrl v ≠ none := by
  obtain ⟨hd, rfl⟩ := h
  exact PlG.comp_place_A (Big.disjointP hd) (w := .inr v) (fun _ e => by cases e; exact hv) v rfl

/-- A node of the outer factor is a node of the composite. -/
theorem node_of_comp_left {I J K : Face} {B : Big S J K} {A : Big S I J} {C : Big S I K}
    (h : (BIG S).Comp B A C) {v : Nat} (hv : B.P.ctrl v ≠ none) : C.P.ctrl v ≠ none := by
  obtain ⟨hd, rfl⟩ := h
  exact PlG.comp_node_B (Big.disjointP hd) hv

/-- **Every node lies under a root.** -/
theorem rootOf_node {m n : Nat} {P : PlG S m n} {v : Nat} (hv : P.ctrl v ≠ none) :
    ∃ ρ, P.RootOf (.inr v) ρ := by
  obtain ⟨ρ, h⟩ := Inst.nodeRoot_exists hv
  exact ⟨ρ, Inst.nodeRoot_rootOf h⟩

/-- **A place graph with no roots has no nodes.** -/
theorem ctrl_none_of_width_zero {m n : Nat} (P : PlG S m n) (hn : n = 0) (v : Nat) :
    P.ctrl v = none := by
  cases hc : P.ctrl v with
  | none => rfl
  | some c =>
      obtain ⟨ρ, -⟩ := rootOf_node (P := P) (v := v) (by rw [hc]; exact fun h => nomatch h)
      exact absurd (Nat.lt_of_lt_of_eq ρ.isLt hn) (Nat.not_lt_zero _)

/-- A node of `offCtrl c c'` is a node of `c'` and not of `c`. -/
theorem offCtrl_ne_none {c c' : Nat → Option Ctrl} {v : Nat} (h : offCtrl c c' v ≠ none) :
    c v = none ∧ c' v ≠ none := by
  have h' : (match c v with | some _ => none | none => c' v) ≠ none := h
  cases hc : c v with
  | some x => rw [hc] at h'; exact absurd rfl h'
  | none => rw [hc] at h'; exact ⟨rfl, h'⟩

/-! ## The nodes of an IPO's legs -/

/-- **The paired candidate of TR-580 Constructions 7.7 and 8.8 is a relative
    bound**, its leg `B₀` having the nodes `V₁ − V₀`: those of `A₁` that are
    not nodes of `A₀`. -/
theorem big_relBound_ctrl {I I₀ I₁ K : Face} {A₀ : Big S I I₀} {A₁ : Big S I I₁}
    {D₀ : Big S I₀ K} {D₁ : Big S I₁ K} (hD : (BIG S).IsBound A₀ A₁ D₀ D₁) :
    ∃ b : (BIG S).RelBound A₀ A₁ D₀ D₁, b.h₀.P.ctrl = offCtrl A₀.P.ctrl A₁.P.ctrl := by
  obtain ⟨X, h₀, h₁⟩ := hD
  obtain ⟨h₀P, h₀L⟩ := big_comp_proj h₀
  obtain ⟨h₁P, h₁L⟩ := big_comp_proj h₁
  obtain ⟨bp, -, c₀P, c₁P, cP⟩ := plg_rpo_ctrl A₀.P A₁.P D₀.P D₁.P ⟨X.P, h₀P, h₁P⟩
  obtain ⟨bl, -, c₀L, c₁L, cL⟩ := lig_rpo_ctrl A₀.L A₁.L D₀.L D₁.L ⟨X.L, h₀L, h₁L⟩
  have e₀ : bp.h₀.ctrl = bl.h₀.ctrl := by
    rw [c₀P, c₀L, A₀.ctrl_eq, A₁.ctrl_eq]
  have e₁ : bp.h₁.ctrl = bl.h₁.ctrl := by
    rw [c₁P, c₁L, A₀.ctrl_eq, A₁.ctrl_eq]
  have e : bp.h.ctrl = bl.h.ctrl := by
    rw [cP, cL, A₁.ctrl_eq, D₀.ctrl_eq]
  let O : Face := ⟨bp.obj, bl.obj⟩
  let B₀ : Big S I₀ O := ⟨bp.h₀, bl.h₀, e₀⟩
  let B₁ : Big S I₁ O := ⟨bp.h₁, bl.h₁, e₁⟩
  let B : Big S O K := ⟨bp.h, bl.h, e⟩
  have hbound : (BIG S).IsBound A₀ A₁ B₀ B₁ := by
    obtain ⟨xP, x₀P, x₁P⟩ := bp.bound
    obtain ⟨xL, x₀L, x₁L⟩ := bl.bound
    have hx : xP.ctrl = xL.ctrl := comp_ctrl_eq (B := B₀) (A := A₀) x₀P x₀L
    exact ⟨⟨xP, xL, hx⟩, big_comp_mk (B := B₀) hx x₀P x₀L, big_comp_mk (B := B₁) hx x₁P x₁L⟩
  exact ⟨⟨O, B₀, B₁, B, hbound, big_comp_of_proj (B := B) (A := B₀) bp.c₀ bl.c₀,
    big_comp_of_proj (B := B) (A := B₁) bp.c₁ bl.c₁⟩, c₀P⟩

end EngagedPrime

open EngagedPrime

/-- **The nodes of an IPO's legs** in ´BIG_h: a node of `L` is a node of
    `r`, for `(L, D)` an IPO for `(a, r)`. -/
theorem ipo_node_left {I K₀ K : Face} {a : BigH S Face.origin I} {r : BigH S Face.origin K₀}
    {L : BigH S I K} {D : BigH S K₀ K} (hipo : (BIGH S).IsIPO a r L D) {v : Nat}
    (hv : L.big.P.ctrl v ≠ none) : r.big.P.ctrl v ≠ none := by
  obtain ⟨⟨x, hx₀, hx₁⟩, hrpo⟩ := hipo
  have hB : (BIG S).IsBound a.big r.big L.big D.big := ⟨x.big, hx₀, hx₁⟩
  -- the RPO of ´BIG for the bound `(L, D)`, hard, and the paired candidate
  obtain ⟨b, hb⟩ := big_rpo a.big r.big L.big D.big hB
  obtain ⟨c, hc⟩ := big_relBound_ctrl hB
  obtain ⟨j, ⟨hj₀, _, _⟩, _⟩ := hb c
  obtain ⟨hr₀, hr₁⟩ := rpo_legs_roots b hb a.hard.1 r.hard.1
  let M₀ : BigH S I b.obj := ⟨b.h₀, rpo_leg_hard b.c₀ L.hard hr₀⟩
  let M₁ : BigH S K₀ b.obj := ⟨b.h₁, rpo_leg_hard b.c₁ D.hard hr₁⟩
  let M : BigH S b.obj K := ⟨b.h, hard_of_big_comp_left b.c₀ L.hard⟩
  have hbound : (BIGH S).IsBound a r M₀ M₁ := by
    obtain ⟨y, hy₀, hy₁⟩ := b.bound
    obtain ⟨hd, e⟩ := big_comp_P hy₀
    have hy : y.P.Hard := by rw [e]; exact PlG.hard_comp hd a.hard M₀.hard
    exact ⟨⟨y, hy⟩, hy₀, hy₁⟩
  -- the IPO mediates to it: `k ∘ L = M₀`
  obtain ⟨k, ⟨hk₀, _, _⟩, _⟩ := hrpo ⟨b.obj, M₀, M₁, M, hbound, b.c₀, b.c₁⟩
  have h₁ : b.h₀.P.ctrl v ≠ none := node_of_comp_right hk₀ hv
  have h₂ : c.h₀.P.ctrl v ≠ none := node_of_comp_right hj₀ h₁
  rw [hc] at h₂
  exact (offCtrl_ne_none h₂).2

/-- **A prime agent and a prime redex sharing a node have a prime IPO** in
    ´BIG_h (TR-580 Thm 13.7, Case 1). -/
theorem width_of_ipo_overlap {I K₀ K : Face} {a : BigH S Face.origin I}
    {r : BigH S Face.origin K₀} {L : BigH S I K} {D : BigH S K₀ K} (hI : I.width = 1)
    (hK₀ : K₀.width = 1) (hipo : (BIGH S).IsIPO a r L D) {v : Nat}
    (hva : a.big.P.ctrl v ≠ none) (hvr : r.big.P.ctrl v ≠ none) : K.width = 1 := by
  have hnode : ∀ {u}, L.big.P.ctrl u ≠ none → r.big.P.ctrl u ≠ none :=
    fun hu => ipo_node_left hipo hu
  obtain ⟨⟨x, hx₀, hx₁⟩, -⟩ := hipo
  obtain ⟨hd₀, e₀⟩ := big_comp_P hx₀
  obtain ⟨hd₁, e₁⟩ := big_comp_P hx₁
  -- the one site of `L`, and the one root of `r`
  obtain ⟨s₀, hs⟩ : ∃ s₀ : Fin I.width, ∀ s, s = s₀ :=
    ⟨⟨0, by rw [hI]; exact Nat.zero_lt_one⟩, fun s =>
      Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq s.isLt hI))⟩
  have ht : ∀ t t' : Fin K₀.width, t = t' := fun t t' =>
    Fin.ext ((Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq t.isLt hK₀)).trans
      (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq t'.isLt hK₀)).symm)
  -- the root of `v` in `L ∘ a`
  obtain ⟨ρa, hρa⟩ := rootOf_node hva
  rw [hs ρa] at hρa
  have hxa : x.big.P.RootOf (.inr v) (L.big.P.root s₀) := by
    rw [e₀]
    exact PlG.rootOf_comp hd₀ hρa (PlG.root_spec L.big.P s₀) (fun _ e => by cases e; exact hva)
  -- the root of `v` in `D ∘ r`
  obtain ⟨ρv, hρv⟩ := rootOf_node hvr
  have hxv : x.big.P.RootOf (.inr v) (D.big.P.root ρv) := by
    rw [e₁]
    exact PlG.rootOf_comp hd₁ hρv (PlG.root_spec D.big.P ρv) (fun _ e => by cases e; exact hvr)
  -- every root of `L` is the root of `v`
  have key : ∀ ρ : Fin K.width, ρ = L.big.P.root s₀ := by
    intro ρ
    match decEq ρ (L.big.P.root s₀) with
    | isTrue h => exact h
    | isFalse hne =>
        refine absurd (fun w hw hp => hne ?_) (L.hard.1 ρ)
        cases w with
        | inl s =>
            rw [hs s] at hp
            exact (PlG.root_eq (.here hp)).symm
        | inr u =>
            have hu : L.big.P.ctrl u ≠ none := hw u rfl
            have hur := hnode hu
            obtain ⟨ρu, hρu⟩ := rootOf_node hur
            rw [ht ρu ρv] at hρu
            have hxu₁ : x.big.P.RootOf (.inr u) ρ := by
              rw [e₀]
              exact PlG.rootOf_comp_B hd₀ (.here hp) u rfl hu
            have hxu₂ : x.big.P.RootOf (.inr u) (D.big.P.root ρv) := by
              rw [e₁]
              exact PlG.rootOf_comp hd₁ hρu (PlG.root_spec D.big.P ρv)
                (fun _ e => by cases e; exact hur)
            exact (PlG.RootOf.unique hxu₁ hxu₂).trans (PlG.RootOf.unique hxv hxa)
  have hle : K.width ≤ 1 := Nat.le_of_not_lt fun h1 =>
    Nat.zero_ne_one (congrArg Fin.val
      ((key ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩).trans (key ⟨1, h1⟩).symm))
  exact Nat.le_antisymm hle (L.big.P.root s₀).pos

/-- **An engaged transition of a prime agent is in FPE**, for simple
    redexes (TR-580 Thm 13.7, Case 1, where `a′₀` is shown free and prime). -/
theorem fpe_of_engaged {rules : PRule S → Prop} (hs : ∀ ρ, rules ρ → Simple ρ.R)
    {I K : (BRS rules).Obj} {a : (BRS rules).Hom (BRS rules).origin I} {L : (BRS rules).Hom I K}
    {loc : Fin ((BRS rules).width K) → Prop} {a' : (BRS rules).Hom (BRS rules).origin K}
    (hI : (BRS rules).width I = 1) (h : Engaged rules a L loc a') : FPE rules a L loc a' := by
  refine ⟨hI, ?_, h⟩
  obtain ⟨K', r, r', D, y, Rs, hg, -, hipo, -, -, -, v, hva, hRs⟩ := h
  have hipo' : (BIGH S).IsIPO a r L D := hipo
  cases hg with
  | @mk ρ hρ X hX d hd r₀ y₀ hr₀ τ hy π σ r r'' hr hr' Rs' hRs' =>
      subst hr
      -- `v` is a node of the parametric redex: `R` is open
      have hR : ρ.R.big.L.supp (π.g v) = true := (hRs' v).symm.trans hRs
      have hRn : ρ.R.big.P.ctrl (π.g v) ≠ none := by
        rcases LinkRPO.supp_cases hR with hn | he
        · rw [ρ.R.big.ctrl_eq]; exact hn
        · rw [(hs ρ hρ).isOpen (π.g v)] at he; exact nomatch he
      -- so of the ground redex
      have hRX : (ρ.redexX X hX).big.P.ctrl (π.g v) ≠ none := orCtrl_ne_none_left hRn
      have hvr : (r₀.tr π).big.P.ctrl v ≠ none := node_of_comp_left hr₀ hRX
      -- so not an edge of the agent
      have hva' : a.big.P.ctrl v ≠ none := by
        rcases LinkRPO.supp_cases hva with hn | he
        · rw [a.big.ctrl_eq]; exact hn
        · obtain ⟨⟨x, hx₀, hx₁⟩, -⟩ := hipo'
          have hxe : x.big.L.edge v = true := edge_of_comp_right hx₀ he
          have hxn : x.big.L.ctrl v ≠ none := by
            rw [← x.big.ctrl_eq]; exact node_of_comp_right hx₁ hvr
          rw [x.big.L.node_edge v hxn] at hxe
          exact nomatch hxe
      have hK : (ρ.J.tensor ⟨0, X⟩).width = 1 := (hs ρ hρ).prime
      exact width_of_ipo_overlap hI hK hipo' hva' hvr

/-- **Without parameters, a ground redex is its parametric redex**: the
    support of `r` lies in `Rs`. -/
theorem genRule_supp_of_m {rules : PRule S → Prop} (hm : ∀ ρ, rules ρ → ρ.m = 0) {J : Face}
    {r r' : BigH S Face.origin J} {Rs : Nat → Bool} (h : GenRule rules r r' Rs) (v : Nat)
    (hv : r.big.L.supp v = true) : Rs v = true := by
  cases h with
  | @mk ρ hρ X hX d hd r₀ y₀ hr₀ τ hy π σ r r'' hr hr' Rs' hRs =>
      subst hr
      rw [hRs v]
      obtain ⟨hdj, e⟩ := hr₀
      have hv' : ((ρ.redexX X hX).big.L.comp d.big.L hdj).supp (π.g v) = true := by
        have h₀ : r₀.big.L.supp (π.g v) = true := hv
        rw [e] at h₀
        exact h₀
      rcases (LiG.supp_comp_iff _ _ hdj _).mp hv' with h₁ | h₁
      · -- in `R ⊗ id_X`, so in `R`
        have e' : (ρ.redexX X hX).big.L.supp (π.g v) = ρ.R.big.L.supp (π.g v) :=
          (LiG.supp_tensor ρ.R.big.L (Big.id (S := S) ⟨0, X⟩).L (fun _ h => nomatch h.2)
            (NSet.empty_disjoint X) hX (π.g v)).trans
            (Bool.or_false _)
        exact e'.symm.trans h₁
      · -- in the parameter: impossible, `d` being empty
        rcases LinkRPO.supp_cases h₁ with hn | he
        · rw [← d.big.ctrl_eq] at hn
          exact absurd (ctrl_none_of_width_zero d.big.P (hm ρ hρ) (π.g v)) hn
        · rw [hd.1 (π.g v)] at he
          exact nomatch he

end Bigraph.Concrete

