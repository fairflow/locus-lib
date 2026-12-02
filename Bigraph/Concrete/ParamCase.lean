/-
  **Case 3 of TR-580 Theorem 13.7, for linear rules** (round 10, Part B;
  [JM04, §13]): a
  transition of a prime agent that is not engaged, but whose redex meets
  the agent, has the agent inside one region of the parameter.

  In progress. Proved so far:
  * `PreCat.ipo_symm`: an IPO with its two arms exchanged is an IPO;
  * `ipo_node_right` (B1): a node of an IPO's right leg `D` is a node of
    the agent (the mirror of `ipo_node_left`);
  * the redex context `R ⊗ id_X` of a simple rule has every site under a
    node and no two sites siblings (`PRule.redexX_guard`, `redexX_sib`);
  * B2, the shape of a Case 3 square (`ParamCase.Shape`: an IPO `(L, D)`
    for a prime agent `a` and `r = Rh ∘ d`, the agent off `Rh`'s nodes
    and meeting `r`): every node of the agent is a node of the parameter
    (`a_in_d`), with its control (`ctrl_d`) and its inner parents
    (`a_prnt_d`); the agent's top nodes share one parent in `d`, not a
    node of the agent (`top_parent`); `D` has no nodes (`D_nodeless`) and,
    for a prime redex, the outer face is prime (`K_width`).  The argument:
    an agent node and its agent-parent lie on the same side, `r` or `D`
    (`up_r`, `down_r`), the agent's top nodes share their parent in `x`,
    so lie on one side (`top_same`), and the node the agent shares with
    `r` puts that side in `r`.
-/
import Bigraph.Concrete.HardRespect

set_option autoImplicit false

namespace Bigraph.Concrete

universe u v

/-- **An IPO is symmetric**: `(g₀, g₁)` an IPO for `(f₀, f₁)` makes
    `(g₁, g₀)` an IPO for `(f₁, f₀)`. -/
theorem PreCat.ipo_symm {𝒞 : PreCat.{u, v}} {H I₀ I₁ J : 𝒞.Obj} {f₀ : 𝒞.Hom H I₀}
    {f₁ : 𝒞.Hom H I₁} {g₀ : 𝒞.Hom I₀ J} {g₁ : 𝒞.Hom I₁ J} (h : 𝒞.IsIPO f₀ f₁ g₀ g₁) :
    𝒞.IsIPO f₁ f₀ g₁ g₀ := by
  obtain ⟨⟨x, h₀, h₁⟩, hrpo⟩ := h
  refine ⟨⟨x, h₁, h₀⟩, ?_⟩
  rintro ⟨K, k₀, k₁, kh, ⟨y, hy₀, hy₁⟩, kc₀, kc₁⟩
  obtain ⟨j, ⟨m₀, m₁, m₂⟩, hu⟩ := hrpo ⟨K, k₁, k₀, kh, ⟨y, hy₁, hy₀⟩, kc₁, kc₀⟩
  exact ⟨j, ⟨m₁, m₀, m₂⟩, fun j' ⟨n₀, n₁, n₂⟩ => hu j' ⟨n₁, n₀, n₂⟩⟩

variable {Ctrl : Type} {S : Sig Ctrl}

/-- **B1. The nodes of an IPO's right leg are nodes of the agent**: for
    `(L, D)` an IPO for `(a, r)`, a node of `D` is a node of `a`. -/
theorem ipo_node_right {I K₀ K : Face} {a : BigH S Face.origin I} {r : BigH S Face.origin K₀}
    {L : BigH S I K} {D : BigH S K₀ K} (hipo : (BIGH S).IsIPO a r L D) {v : Nat}
    (hv : D.big.P.ctrl v ≠ none) : a.big.P.ctrl v ≠ none :=
  ipo_node_left (PreCat.ipo_symm hipo) hv



/-! ## The redex context of a simple rule -/

namespace PRule

variable (ρ : PRule S) (X : NSet) (hX : ρ.J.names.Disjoint X)

/-- The nodes of `R ⊗ id_X` are those of `R`. -/
theorem redexX_ctrl (v : Nat) : (ρ.redexX X hX).big.P.ctrl v = ρ.R.big.P.ctrl v := by
  show orCtrl ρ.R.big.P.ctrl (Big.id (S := S) ⟨0, X⟩).P.ctrl v = _
  cases hc : ρ.R.big.P.ctrl v with
  | none => rw [orCtrl_of_none hc]; rfl
  | some c => rw [orCtrl_of_some hc]

/-- A site of `R ⊗ id_X` has its parent in `R`. -/
theorem redexX_prnt_site (s : Fin (ρ.m + 0)) :
    (ρ.redexX X hX).big.P.prnt (.inl s) = PlG.embL 0 (ρ.R.big.P.prnt (.inl s)) :=
  PlG.tensorPrnt_site_left ρ.R.big.P (Big.id (S := S) ⟨0, X⟩).P s

variable {ρ} in
/-- **Every site of `R ⊗ id_X` lies under a node**, for a simple `R`. -/
theorem redexX_guard (hs : Simple ρ.R) (s : Fin (ρ.m + 0)) :
    ∃ u, (ρ.redexX X hX).big.P.prnt (.inl s) = .inl u := by
  rw [redexX_prnt_site]
  cases e : ρ.R.big.P.prnt (.inl s) with
  | inl u => exact ⟨u, rfl⟩
  | inr k => exact absurd e (hs.guarding s k)

variable {ρ} in
/-- **No two sites of `R ⊗ id_X` are siblings**, for a simple `R`. -/
theorem redexX_sib (hs : Simple ρ.R) (s s' : Fin (ρ.m + 0))
    (e : (ρ.redexX X hX).big.P.prnt (.inl s) = (ρ.redexX X hX).big.P.prnt (.inl s')) : s = s' := by
  rw [redexX_prnt_site, redexX_prnt_site] at e
  refine hs.noSiblings s s' ?_
  cases h₁ : ρ.R.big.P.prnt (.inl s) with
  | inl u =>
      cases h₂ : ρ.R.big.P.prnt (.inl s') with
      | inl u' => rw [h₁, h₂] at e; exact e
      | inr k' => rw [h₁, h₂] at e; exact nomatch e
  | inr k =>
      cases h₂ : ρ.R.big.P.prnt (.inl s') with
      | inl u' => rw [h₁, h₂] at e; exact nomatch e
      | inr k' =>
          rw [h₁, h₂] at e
          have e' : (Sum.inr (Fin.castAdd 0 k) : Nat ⊕ Fin (ρ.J.width + 0)) = Sum.inr (Fin.castAdd 0 k') := e
          have := congrArg Fin.val (Sum.inr.inj e')
          exact congrArg Sum.inr (Fin.ext this)


/-- A name of `X` is linked by `R ⊗ id_X` to itself. -/
theorem redexX_link_name {z : Nat} (hz : X.mem z = true) :
    (ρ.redexX X hX).big.L.link (.name z) = some (.name z) :=
  (LiG.tensorLink_name_right _ _ rfl).trans (LiG.id_link_name X hz)

/-- A port of `R` is linked by `R ⊗ id_X` as in `R`. -/
theorem redexX_link_port {v : Nat} {c : Ctrl} (h : ρ.R.big.L.ctrl v = some c) (i : Nat) :
    (ρ.redexX X hX).big.L.link (.port v i) = ρ.R.big.L.link (.port v i) :=
  LiG.tensorLink_port_of_some _ _ h i

/-- The edges of `R ⊗ id_X` are `R`'s. -/
theorem redexX_edge (e : Nat) : (ρ.redexX X hX).big.L.edge e = (ρ.R.big.L.edge e || false) := rfl

end PRule

/-! ## B2: the shape of a Case 3 square -/

namespace ParamCase

/-- A node has a control. -/
theorem ex_some {o : Option Ctrl} (h : o ≠ none) : ∃ c, o = some c := by
  cases o with
  | none => exact absurd rfl h
  | some c => exact ⟨c, rfl⟩

/-- **A Case 3 square**: an IPO `(L, D)` for a prime agent `a` and a ground
    redex `r = Rh ∘ d`, where the redex context `Rh` has every site under a
    node and no two sites siblings (as `R ⊗ id_X` has for a simple `R`), the
    agent has no node of `Rh` (the transition is not engaged), and the agent
    meets `r`. -/
structure Shape {I Q K₀ K : Face} (a : BigH S Face.origin I) (Rh : BigH S Q K₀)
    (d : BigH S Face.origin Q) (r : BigH S Face.origin K₀) (L : BigH S I K)
    (D : BigH S K₀ K) : Prop where
  hr : (BIGH S).Comp Rh d r
  ipo : (BIGH S).IsIPO a r L D
  prime : I.width = 1
  guard : ∀ s, ∃ u, Rh.big.P.prnt (.inl s) = .inl u
  sib : ∀ s s', Rh.big.P.prnt (.inl s) = Rh.big.P.prnt (.inl s') → s = s'
  ne : ∀ v, a.big.P.ctrl v ≠ none → Rh.big.P.ctrl v = none
  ov : ∃ v, a.big.P.ctrl v ≠ none ∧ r.big.P.ctrl v ≠ none

namespace Shape

variable {I Q K₀ K : Face} {a : BigH S Face.origin I} {Rh : BigH S Q K₀}
  {d : BigH S Face.origin Q} {r : BigH S Face.origin K₀} {L : BigH S I K} {D : BigH S K₀ K}
  (h : Shape a Rh d r L D) {x : BigH S Face.origin K}
  (hLa : (BIGH S).Comp L a x) (hDr : (BIGH S).Comp D r x)

include h

/-- The place graph of `r` is `Rh`'s after `d`'s. -/
theorem rP : r.big.P = Rh.big.P.comp d.big.P (Big.disjointP h.hr.1) := congrArg Big.P h.hr.2

/-- A node of `d` is a node of `r`, with its control. -/
theorem r_ctrl_d {v : Nat} {c : Ctrl} (hv : d.big.P.ctrl v = some c) : r.big.P.ctrl v = some c := by
  rw [h.rP]; exact PlG.compCtrl_of_some _ _ hv

/-- Off `d`, `r` has the nodes of `Rh`. -/
theorem r_ctrl_Rh {v : Nat} (hv : d.big.P.ctrl v = none) : r.big.P.ctrl v = Rh.big.P.ctrl v := by
  rw [h.rP]; exact PlG.compCtrl_of_none _ _ hv

/-- A node of `d` has its `d`-parent read through `Rh` in `r`. -/
theorem r_prnt_d {v : Nat} {c : Ctrl} (hv : d.big.P.ctrl v = some c) :
    r.big.P.prnt (.inr v) = PlG.lift Rh.big.P (d.big.P.prnt (.inr v)) := by
  rw [h.rP]; exact PlG.compPrnt_of_some _ _ hv

/-- A node of the agent in `r` is a node of `d`. -/
theorem d_of_a {v : Nat} (ha : a.big.P.ctrl v ≠ none) (hr : r.big.P.ctrl v ≠ none) :
    d.big.P.ctrl v ≠ none := fun hd => hr ((h.r_ctrl_Rh hd).trans (h.ne v ha))

/-- **A node of `d` is never at the top of `r`**: its parent there is a node
    (a site of `Rh` lies under a node). -/
theorem d_not_top {v : Nat} {c : Ctrl} (hv : d.big.P.ctrl v = some c) :
    ∃ n, r.big.P.prnt (.inr v) = .inl n := by
  rw [h.r_prnt_d hv]
  cases d.big.P.prnt (.inr v) with
  | inl n => exact ⟨n, rfl⟩
  | inr j =>
      obtain ⟨u, hu⟩ := h.guard j
      exact ⟨u, hu⟩

omit h in
/-- The place graph of `x`, read as `L ∘ a`. -/
theorem xP_La : x.big.P = L.big.P.comp a.big.P (Big.disjointP hLa.1) := congrArg Big.P hLa.2

omit h in
/-- The place graph of `x`, read as `D ∘ r`. -/
theorem xP_Dr : x.big.P = D.big.P.comp r.big.P (Big.disjointP hDr.1) := congrArg Big.P hDr.2

include hLa hDr

/-- A node of the agent is a node of `r` or of `D`. -/
theorem r_or_D {v : Nat} {c : Ctrl} (hv : a.big.P.ctrl v = some c) :
    r.big.P.ctrl v ≠ none ∨ D.big.P.ctrl v = some c := by
  have e : PlG.compCtrl L.big.P a.big.P v = PlG.compCtrl D.big.P r.big.P v :=
    (congrArg (fun P => PlG.ctrl P v) (xP_La hLa)).symm.trans
      (congrArg (fun P => PlG.ctrl P v) (xP_Dr hDr))
  rw [PlG.compCtrl_of_some _ _ hv] at e
  cases hr : r.big.P.ctrl v with
  | some c' => exact .inl (fun e' => nomatch e')
  | none => rw [PlG.compCtrl_of_none _ _ hr] at e; exact .inr e.symm

/-- The parent in `x` of a node of the agent, read as `L ∘ a`. -/
theorem x_prnt_a {v : Nat} {c : Ctrl} (hv : a.big.P.ctrl v = some c) :
    x.big.P.prnt (.inr v) = PlG.lift L.big.P (a.big.P.prnt (.inr v)) := by
  rw [xP_La hLa]; exact PlG.compPrnt_of_some _ _ hv

/-- The parent in `x` of a node of `r`, read as `D ∘ r`. -/
theorem x_prnt_r {v : Nat} {c : Ctrl} (hv : r.big.P.ctrl v = some c) :
    x.big.P.prnt (.inr v) = PlG.lift D.big.P (r.big.P.prnt (.inr v)) := by
  rw [xP_Dr hDr]; exact PlG.compPrnt_of_some _ _ hv

/-- The parent in `x` of a place off `r`, read as `D ∘ r`. -/
theorem x_prnt_D {v : Nat} (hv : r.big.P.ctrl v = none) :
    x.big.P.prnt (.inr v) = D.big.P.prnt (.inr v) := by
  rw [xP_Dr hDr]; exact PlG.compPrnt_of_none _ _ hv

omit h in
/-- `r` and `D` share no node. -/
theorem not_both {v : Nat} (hr : r.big.P.ctrl v ≠ none) (hD : D.big.P.ctrl v ≠ none) : False :=
  Big.disjointP hDr.1 v ⟨hr, hD⟩

omit h in
/-- A node of `D` is not a node of `r`. -/
theorem r_none_of_D {v : Nat} {c : Ctrl} (hD : D.big.P.ctrl v = some c) :
    r.big.P.ctrl v = none := by
  cases e : r.big.P.ctrl v with
  | none => rfl
  | some c' =>
      exact (not_both hLa hDr (by rw [e]; exact fun e' => nomatch e')
        (by rw [hD]; exact fun e' => nomatch e')).elim

/-- **Going up**: the agent-parent of an agent node in `r` is in `r`. -/
theorem up_r {v u : Nat} (ha : a.big.P.ctrl v ≠ none) (hp : a.big.P.prnt (.inr v) = .inl u)
    (hr : r.big.P.ctrl v ≠ none) : r.big.P.ctrl u ≠ none := by
  obtain ⟨c, hc⟩ := ex_some ha
  obtain ⟨cd, hcd⟩ := ex_some (h.d_of_a ha hr)
  obtain ⟨n, hn⟩ := h.d_not_top hcd
  have e := (h.x_prnt_a hLa hDr hc).symm.trans (h.x_prnt_r hLa hDr (h.r_ctrl_d hcd))
  rw [hp, hn] at e
  cases e
  exact r.big.P.closed (.inr v) u (fun y e' => by cases e'; exact hr) hn

/-- **Going down**: an agent node whose agent-parent is in `r` is in `r`. -/
theorem down_r {v u : Nat} (ha : a.big.P.ctrl v ≠ none) (hp : a.big.P.prnt (.inr v) = .inl u)
    (hu : r.big.P.ctrl u ≠ none) : r.big.P.ctrl v ≠ none := by
  obtain ⟨c, hc⟩ := ex_some ha
  rcases h.r_or_D hLa hDr hc with hr | hD
  · exact hr
  · exfalso
    have hrv : r.big.P.ctrl v = none := r_none_of_D hLa hDr hD
    have e := (h.x_prnt_a hLa hDr hc).symm.trans (h.x_prnt_D hLa hDr hrv)
    rw [hp] at e
    have hDu : D.big.P.ctrl u ≠ none :=
      D.big.P.closed (.inr v) u (fun y e' => by cases e'; rw [hD]; exact fun e' => nomatch e')
        e.symm
    exact not_both hLa hDr hu hDu

/-- **The agent's top nodes lie on one side**: two top nodes of the prime
    agent share their parent in `x`, which is a node of `r` for one in `r`
    and a node of `D` or a root for one off `r`. -/
theorem top_same {t t' : Nat} {k k' : Fin I.width} (ht : a.big.P.ctrl t ≠ none)
    (ht' : a.big.P.ctrl t' ≠ none) (hp : a.big.P.prnt (.inr t) = .inr k)
    (hp' : a.big.P.prnt (.inr t') = .inr k') (hr : r.big.P.ctrl t ≠ none) :
    r.big.P.ctrl t' ≠ none := by
  have hk : k = k' := Fin.ext (by
    have h1 := k.isLt
    have h2 := k'.isLt
    have hw := h.prime
    omega)
  subst hk
  obtain ⟨c, hc⟩ := ex_some ht
  obtain ⟨c', hc'⟩ := ex_some ht'
  obtain ⟨cd, hcd⟩ := ex_some (h.d_of_a ht hr)
  obtain ⟨n, hn⟩ := h.d_not_top hcd
  have e₀ : x.big.P.prnt (.inr t) = .inl n := by
    rw [h.x_prnt_r hLa hDr (h.r_ctrl_d hcd), hn]; rfl
  have e₁ : x.big.P.prnt (.inr t) = x.big.P.prnt (.inr t') := by
    rw [h.x_prnt_a hLa hDr hc, h.x_prnt_a hLa hDr hc', hp, hp']
  have hrn : r.big.P.ctrl n ≠ none :=
    r.big.P.closed (.inr t) n (fun y e' => by cases e'; exact hr) hn
  rcases h.r_or_D hLa hDr hc' with hr' | hD
  · exact hr'
  · exfalso
    have hrt' : r.big.P.ctrl t' = none := r_none_of_D hLa hDr hD
    have e₂ := e₁.symm.trans e₀
    rw [h.x_prnt_D hLa hDr hrt'] at e₂
    have hDn : D.big.P.ctrl n ≠ none :=
      D.big.P.closed (.inr t') n (fun y e' => by cases e'; rw [hD]; exact fun e' => nomatch e') e₂
    exact not_both hLa hDr hrn hDn

/-- Up the agent from a node in `r` to a top node in `r`. -/
theorem exists_top_r : ∀ (w : Fin Face.origin.width ⊕ Nat) (k : Fin I.width), a.big.P.RootOf w k →
    ∀ v, w = .inr v → a.big.P.ctrl v ≠ none → r.big.P.ctrl v ≠ none →
      ∃ t k', a.big.P.ctrl t ≠ none ∧ a.big.P.prnt (.inr t) = .inr k' ∧ r.big.P.ctrl t ≠ none := by
  intro w k hw
  induction hw with
  | here hp => intro v e ha hr; cases e; exact ⟨v, _, ha, hp, hr⟩
  | @up w u k hp _ ih =>
      intro v e ha hr
      cases e
      have hau : a.big.P.ctrl u ≠ none :=
        a.big.P.closed (.inr v) u (fun y e' => by cases e'; exact ha) hp
      exact ih u rfl hau (h.up_r hLa hDr ha hp hr)

/-- **Every node of the agent is a node of `r`.** -/
theorem a_in_r {v : Nat} (ha : a.big.P.ctrl v ≠ none) : r.big.P.ctrl v ≠ none := by
  obtain ⟨u₀, hau₀, hru₀⟩ := h.ov
  obtain ⟨k₀, hk₀⟩ := EngagedPrime.rootOf_node hau₀
  obtain ⟨t₀, k₀', ht₀, hpt₀, hrt₀⟩ := h.exists_top_r hLa hDr _ _ hk₀ u₀ rfl hau₀ hru₀
  obtain ⟨k, hk⟩ := EngagedPrime.rootOf_node ha
  have key : ∀ (w : Fin Face.origin.width ⊕ Nat) (k : Fin I.width), a.big.P.RootOf w k →
      ∀ v, w = .inr v → a.big.P.ctrl v ≠ none → r.big.P.ctrl v ≠ none := by
    intro w k hw
    induction hw with
    | here hp =>
        intro v e hav
        cases e
        exact h.top_same hLa hDr ht₀ hav hpt₀ hp hrt₀
    | @up w u k hp _ ih =>
        intro v e hav
        cases e
        have hau : a.big.P.ctrl u ≠ none :=
          a.big.P.closed (.inr v) u (fun y e' => by cases e'; exact hav) hp
        exact h.down_r hLa hDr hav hp (ih u rfl hau)
  exact key _ _ hk v rfl ha

/-- **Every node of the agent is a node of the parameter `d`.** -/
theorem a_in_d {v : Nat} (ha : a.big.P.ctrl v ≠ none) : d.big.P.ctrl v ≠ none :=
  h.d_of_a ha (h.a_in_r hLa hDr ha)

/-- **`D` has no nodes**: a node of `D` is a node of the agent
    (`ipo_node_right`), hence of `r`, which `D` does not share. -/
theorem D_nodeless (v : Nat) : D.big.P.ctrl v = none := by
  cases e : D.big.P.ctrl v with
  | none => rfl
  | some c =>
      have hD : D.big.P.ctrl v ≠ none := by rw [e]; exact fun e' => nomatch e'
      exact (not_both hLa hDr (h.a_in_r hLa hDr (ipo_node_right h.ipo hD)) hD).elim


omit hLa hDr in
/-- **`d`'s parents are told apart through `Rh`**: two parents of nodes of
    `d` with the same image in `r` are equal (a node of `d` is not a node of
    `Rh`; no two sites of `Rh` are siblings). -/
theorem lift_inj {q q' : Nat ⊕ Fin Q.width} (hq : ∀ n, q = .inl n → d.big.P.ctrl n ≠ none)
    (hq' : ∀ n, q' = .inl n → d.big.P.ctrl n ≠ none)
    (e : PlG.lift Rh.big.P q = PlG.lift Rh.big.P q') : q = q' := by
  have hRd : ∀ n j, d.big.P.ctrl n ≠ none → Rh.big.P.prnt (.inl j) ≠ .inl n := by
    intro n j hn hj
    have hRn : Rh.big.P.ctrl n ≠ none := Rh.big.P.closed (.inl j) n (fun _ e => nomatch e) hj
    exact Big.disjointP h.hr.1 n ⟨hn, hRn⟩
  cases q with
  | inl n =>
      cases q' with
      | inl n' =>
          have e' : (Sum.inl n : Nat ⊕ Fin K₀.width) = Sum.inl n' := e
          rw [Sum.inl.inj e']
      | inr j' => exact absurd e.symm (hRd n j' (hq n rfl))
  | inr j =>
      cases q' with
      | inl n' => exact absurd e (hRd n' j (hq' n' rfl))
      | inr j' => exact congrArg Sum.inr (h.sib j j' e)

/-- A node of the agent has its control in `d`. -/
theorem ctrl_d {v : Nat} {c : Ctrl} (hv : a.big.P.ctrl v = some c) : d.big.P.ctrl v = some c := by
  have e : PlG.compCtrl L.big.P a.big.P v = PlG.compCtrl D.big.P r.big.P v :=
    (congrArg (fun P => PlG.ctrl P v) (xP_La hLa)).symm.trans
      (congrArg (fun P => PlG.ctrl P v) (xP_Dr hDr))
  obtain ⟨cr, hcr⟩ := ex_some (h.a_in_r hLa hDr (by rw [hv]; exact fun e' => nomatch e'))
  obtain ⟨cd, hcd⟩ := ex_some (h.a_in_d hLa hDr (by rw [hv]; exact fun e' => nomatch e'))
  rw [PlG.compCtrl_of_some _ _ hv, PlG.compCtrl_of_some _ _ hcr] at e
  rw [hcd]
  exact ((h.r_ctrl_d hcd).symm.trans hcr).trans e.symm

/-- **Inner parents agree**: a node of the agent has its agent-parent as
    its parent in `d`. -/
theorem a_prnt_d {v u : Nat} (ha : a.big.P.ctrl v ≠ none) (hp : a.big.P.prnt (.inr v) = .inl u) :
    d.big.P.prnt (.inr v) = .inl u := by
  obtain ⟨c, hc⟩ := ex_some ha
  have hcd := h.ctrl_d hLa hDr hc
  obtain ⟨n, hn⟩ := h.d_not_top hcd
  have e := (h.x_prnt_a hLa hDr hc).symm.trans (h.x_prnt_r hLa hDr (h.r_ctrl_d hcd))
  rw [hp, hn] at e
  cases e
  have e' := (h.r_prnt_d hcd).symm.trans hn
  cases hd : d.big.P.prnt (.inr v) with
  | inl n' =>
      rw [hd] at e'
      have e'' : (Sum.inl n' : Nat ⊕ Fin K₀.width) = Sum.inl u := e'
      rw [Sum.inl.inj e'']
  | inr j =>
      rw [hd] at e'
      have hRu : Rh.big.P.ctrl u ≠ none := Rh.big.P.closed (.inl j) u (fun _ e => nomatch e) e'
      have hau : a.big.P.ctrl u ≠ none :=
        a.big.P.closed (.inr v) u (fun y e'' => by cases e''; exact ha) hp
      exact absurd (h.ne u hau) hRu

/-- The `r`-parent of a top node of the agent is `L`'s parent of the
    agent's site. -/
theorem r_prnt_top {t : Nat} {k : Fin I.width} (ht : a.big.P.ctrl t ≠ none)
    (hp : a.big.P.prnt (.inr t) = .inr k) :
    ∃ n, r.big.P.prnt (.inr t) = .inl n ∧ L.big.P.prnt (.inl k) = .inl n := by
  obtain ⟨c, hc⟩ := ex_some ht
  have hcd := h.ctrl_d hLa hDr hc
  obtain ⟨n, hn⟩ := h.d_not_top hcd
  have e := (h.x_prnt_a hLa hDr hc).symm.trans (h.x_prnt_r hLa hDr (h.r_ctrl_d hcd))
  rw [hp, hn] at e
  exact ⟨n, hn, e⟩

/-- **The agent's top nodes share one parent `q` in `d`**, which is not a
    node of the agent. -/
theorem top_parent : ∃ q : Nat ⊕ Fin Q.width,
    (∀ t (k : Fin I.width), a.big.P.ctrl t ≠ none → a.big.P.prnt (.inr t) = .inr k →
      d.big.P.prnt (.inr t) = q) ∧
    ∀ n, q = .inl n → d.big.P.ctrl n ≠ none ∧ a.big.P.ctrl n = none := by
  obtain ⟨u₀, hau₀, hru₀⟩ := h.ov
  obtain ⟨k₀, hk₀⟩ := EngagedPrime.rootOf_node hau₀
  obtain ⟨t₀, k₀', ht₀, hpt₀, -⟩ := h.exists_top_r hLa hDr _ _ hk₀ u₀ rfl hau₀ hru₀
  have hdq : ∀ t, a.big.P.ctrl t ≠ none → ∀ n, d.big.P.prnt (.inr t) = .inl n →
      d.big.P.ctrl n ≠ none := fun t ht n hn =>
    d.big.P.closed (.inr t) n (fun y e => by cases e; exact h.a_in_d hLa hDr ht) hn
  refine ⟨d.big.P.prnt (.inr t₀), fun t k ht hp => ?_, fun n hn => ?_⟩
  · have hk : k = k₀' := Fin.ext (by
      have h1 := k.isLt
      have h2 := k₀'.isLt
      have hw := h.prime
      omega)
    subst hk
    obtain ⟨n, hn, hLn⟩ := h.r_prnt_top hLa hDr ht hp
    obtain ⟨n₀, hn₀, hLn₀⟩ := h.r_prnt_top hLa hDr ht₀ hpt₀
    rw [hLn] at hLn₀
    cases hLn₀
    obtain ⟨c, hc⟩ := ex_some (h.a_in_d hLa hDr ht)
    obtain ⟨c₀, hc₀⟩ := ex_some (h.a_in_d hLa hDr ht₀)
    exact h.lift_inj (hdq t ht) (hdq t₀ ht₀)
      ((h.r_prnt_d hc).symm.trans (hn.trans (hn₀.symm.trans (h.r_prnt_d hc₀))))
  · refine ⟨hdq t₀ ht₀ n hn, ?_⟩
    obtain ⟨n₀, hn₀, hLn₀⟩ := h.r_prnt_top hLa hDr ht₀ hpt₀
    obtain ⟨c₀, hc₀⟩ := ex_some (h.a_in_d hLa hDr ht₀)
    have e := (h.r_prnt_d hc₀).symm.trans hn₀
    rw [hn] at e
    cases e
    have hLn : L.big.P.ctrl n ≠ none := L.big.P.closed (.inl k₀') n (fun _ e => nomatch e) hLn₀
    cases ha : a.big.P.ctrl n with
    | none => rfl
    | some c =>
        exact absurd ⟨(show a.big.P.ctrl n ≠ none by rw [ha]; exact fun e => nomatch e), hLn⟩
          (Big.disjointP hLa.1 n)

/-- A site of `D` lies in a root: `D` has no nodes. -/
theorem D_prnt_site (s : Fin K₀.width) : ∃ κ, D.big.P.prnt (.inl s) = .inr κ := by
  cases e : D.big.P.prnt (.inl s) with
  | inr κ => exact ⟨κ, rfl⟩
  | inl u =>
      exact absurd (h.D_nodeless hLa hDr u) (D.big.P.closed (.inl s) u (fun _ e => nomatch e) e)

/-- **The square's outer face is prime**, for a prime redex: `D` is hard and
    has no nodes, so each root of `K` holds the one site of `D`. -/
theorem K_width (hK₀ : K₀.width = 1) : K.width = 1 := by
  let s₀ : Fin K₀.width := ⟨0, by omega⟩
  obtain ⟨κ₀, hκ₀⟩ := h.D_prnt_site hLa hDr s₀
  have hall : ∀ κ : Fin K.width, κ = κ₀ := by
    intro κ
    by_cases e : κ = κ₀
    · exact e
    · refine (D.hard.1 κ (fun w hw hp => ?_)).elim
      cases w with
      | inl s =>
          have hs : s = s₀ := Fin.ext (by have := s.isLt; omega)
          subst hs
          rw [hκ₀] at hp
          exact e (Sum.inr.inj hp).symm
      | inr v => exact hw v rfl (h.D_nodeless hLa hDr v)
  have h1 := κ₀.isLt
  cases hK : K.width with
  | zero => omega
  | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
          have e₀ := hall ⟨0, by omega⟩
          have e₁ := hall ⟨1, by omega⟩
          have := congrArg Fin.val (e₀.trans e₁.symm)
          simp at this

end Shape

end ParamCase

end Bigraph.Concrete

