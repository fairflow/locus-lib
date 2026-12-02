/-
  **Binding RPOs and the congruence of wide bisimilarity for binding
  bigraphs** (TR-580 Construction 11.4, Prop 11.5, Cor 12.4).

  Let `Aᵢ : H → Iᵢ` be binding bigraphs with a bound `Dᵢ : Iᵢ → K`.  The pure
  RPO `(B′₀, B′₁, B′)` for `(A₀ᵘ, A₁ᵘ)` to `(D₀ᵘ, D₁ᵘ)` (`big_rpo_spec`), its interface given the
  locality of Construction 11.4 (`rpoFace`, `BindingRPOLoc.lean`), is a
  binding RPO (`bbg_rpo`).

  **The legs and the top obey the scope rule and the repair** (TR-580
  asserts it without proof; it holds, with the bound's composites as
  evidence):
  * a leg `B₀` (`leg_ok`).  A binding port of `B₀` is at a node of `A₁`
    outside `A₀`, so linked in `A₁` to an edge (`PortsClosed`), and in
    `B₀ ∘ A₀ = B₁ ∘ A₁` that edge is its link in `B₀`.  Its peers in `B₀`
    are its peers in `D₀ = B′ ∘ B₀`, below it in `D₀`, so in `B₀`.  A
    point linked to a local name `x` of the interface is a name `x₀` of
    `I₀`, below the root of `x` by the choice of that root (`rpoLoc_pre`), or
    a port of a node `u` of `A₁`, linked in `A₁` to a name `x₁` with
    `B₁(x₁) = x`: `u` lies in region `loc(x₁)` of `A₁`, so in region `x` of
    `B₁ ∘ A₁ = B₀ ∘ A₀`, so of `B₀`;
  * any `T` with `T ∘ Bᵢ = Cᵢ` binding, for `i = 0, 1` (`top_ok`): the top
    `B′` (`Cᵢ = Dᵢ`) and the mediator to any binding relative bound
    (`Cᵢ` its legs; TR-580's proof of Prop 11.5).  A binding port of `T` is
    a binding port of `C₀`, linked to an edge.  A peer port, or a port linked
    to a local outer name, is so in `C₀`, below in `C₀` so in `T`.  A peer
    name `x`, or a name linked to a local outer name `y`, is linked from a
    name `xᵢ` of `Iᵢ` (`RPOSpec.surj`), every such `xᵢ` is then local by the
    scope rule of `Cᵢ`, so `x` is local at the root of `loc(xᵢ)` in `Bᵢ`
    (`rpoLoc_of_pre`), and `Cᵢ = T ∘ Bᵢ` puts that root where the scope rule
    asks.

  Uniqueness of the mediator is faithfulness of the forgetful functor
  (`BBig.ext`).  So binding bigraphs have RPOs (`bbgw_hasRPOs`, Prop 11.5),
  and wide bisimilarity of binding agents is a congruence
  (`bbg_bisim_congr`, Cor 12.4).
-/
import Bigraph.Concrete.BindingRPOLoc

set_option autoImplicit false

namespace Bigraph.Concrete

variable {Ctrl : Type} {S : Sig Ctrl} {B : Bg.BindSig S}

/-! ## The legs -/

/-- **A leg of the RPO obeys the scope rule and the repair** (Construction
    11.4): `Bᵢ` with `Bᵢ ∘ Aᵢ = Bⱼ ∘ Aⱼ`, `T ∘ Bᵢ = Dᵢ` binding, the nodes of
    `Bᵢ` among those of `Aⱼ`, and every name linked to a local name `x` of
    the interface local below the root of `x`. -/
theorem leg_ok {H Ii Ij T' Of : BFace} (Ai : BBig B H Ii) (Aj : BBig B H Ij)
    (Bi : Big S Ii.face Of.face) (Bj : Big S Ij.face Of.face) (T : Big S Of.face T'.face)
    (Di : BBig B Ii T') (hdi : Ai.big.L.Disjoint Bi.L) (hdj : Aj.big.L.Disjoint Bj.L)
    (hG : Bi.comp Ai.big hdi = Bj.comp Aj.big hdj) (hdT : Bi.L.Disjoint T.L)
    (hD : Di.big = T.comp Bi hdT)
    (hnode : ∀ v, Bi.L.ctrl v ≠ none → Aj.big.L.ctrl v = Bi.L.ctrl v)
    (hloc : ∀ x r (hr : r < Of.face.width), Of.loc x = some r →
      (∀ xi, Bi.L.link (.name xi) = some (.name x) →
        ∃ s : Fin Ii.face.width, Ii.loc xi = some s.val ∧ Bi.P.root s = ⟨r, hr⟩) ∧
      (∀ xj, Bj.L.link (.name xj) = some (.name x) →
        ∃ s : Fin Ij.face.width, Ij.loc xj = some s.val ∧ Bj.P.root s = ⟨r, hr⟩)) :
    ScopeRule (I := Ii) (J := Of) B Bi ∧ PortsClosed B Bi := by
  -- the bound `Bᵢ ∘ Aᵢ = Bⱼ ∘ Aⱼ`, on links and on places
  have hGL : ∀ q, LiG.compLink Bi.L Ai.big.L q = LiG.compLink Bj.L Aj.big.L q :=
    fun q => congrArg (fun G : Big S H.face Of.face => G.L.link q) hG
  have hGP : Bi.P.comp Ai.big.P (Big.disjointP hdi) = Bj.P.comp Aj.big.P (Big.disjointP hdj) :=
    congrArg Big.P hG
  -- a port of a node of `Bᵢ` linked to a name `x` in `Bᵢ` is linked in `Aⱼ`
  -- to a name of `Iⱼ` that `Bⱼ` links to `x`
  have hport : ∀ u j y, Bi.L.link (.port u j) = some (.name y) →
      Aj.big.L.ctrl u ≠ none ∧
        ∃ xj, Aj.big.L.link (.port u j) = some (.name xj) ∧ Bj.L.link (.name xj) = some (.name y) := by
    intro u j y hl
    have hu : Bi.L.ctrl u ≠ none := LiG.ctrl_of_link_port Bi.L hl
    have e := hGL (.port u j)
    rw [LiG.compLink_port_of_none Bi.L Ai.big.L (LiG.ctrl_none_of_disj hdi hu), hl] at e
    have hAj : Aj.big.L.ctrl u ≠ none := fun h => hu ((hnode u hu).symm.trans h)
    cases hc : Aj.big.L.ctrl u with
    | none => exact absurd hc hAj
    | some c =>
        rw [LiG.compLink_port_of_some Bj.L Aj.big.L hc] at e
        rcases LiG.bind_liftL_some Bj.L e.symm with ⟨_, e', he⟩ | ⟨xj, hxj, hBj⟩
        · exact nomatch he
        · exact ⟨(fun h => nomatch h), xj, hxj, hBj⟩
  have closed : PortsClosed B Bi := by
    intro v i y hb hl
    have hv : Bi.L.ctrl v ≠ none := LiG.ctrl_of_link_port Bi.L hl
    obtain ⟨_, xj, hxj, _⟩ := hport v i y hl
    exact Aj.closed v i xj ((bindB_congr B (hnode v hv) i).trans hb) hxj
  -- `Dᵢ = T ∘ Bᵢ`
  have hDP : Di.big.P = T.P.comp Bi.P (Big.disjointP hdT) := congrArg Big.P hD
  refine ⟨⟨?_, ?_⟩, closed⟩
  · intro v i l hb hl p hp hpl
    have hv : Bi.L.ctrl v ≠ none := LiG.ctrl_of_link_port Bi.L hl
    cases l with
    | name y => exact absurd hl (closed v i y hb)
    | edge e =>
        have hDl : ∀ q, (∀ u j, q = .port u j → Bi.L.ctrl u ≠ none) →
            Bi.L.link q = some (.edge e) → Di.big.L.link q = some (.edge e) := by
          intro q hq hql
          have e₁ : Di.big.L.link q = LiG.compLink T.L Bi.L q :=
            congrArg (fun G : Big S Ii.face T'.face => G.L.link q) hD
          rw [e₁, LinkRPO.compLink_pt T.L Bi.L hq, hql]
          rfl
        have hpt : ∀ u j, p = .port u j → Bi.L.ctrl u ≠ none := fun u j hq => by
          subst hq
          exact LiG.ctrl_of_link_port Bi.L hpl
        have hc : Di.big.L.ctrl v = Bi.L.ctrl v := by
          have e₁ : Di.big.L.ctrl v = LiG.compCtrl T.L Bi.L v :=
            congrArg (fun G : Big S Ii.face T'.face => G.L.ctrl v) hD
          cases hcv : Bi.L.ctrl v with
          | none => exact absurd hcv hv
          | some c => rw [e₁, LiG.compCtrl_of_some T.L Bi.L hcv]
        obtain ⟨w, hw, hab⟩ := Di.scope.1 v i (.edge e) ((bindB_congr B hc i).trans hb)
          (hDl _ (fun u j hq => by cases hq; exact hv) hl) p hp (hDl p hpt hpl)
        rw [hDP] at hab
        exact ⟨w, hw, PlG.above_comp_A_inv (Big.disjointP hdT) hab (nodeAt Bi hpt hw)
          (by rw [Bi.ctrl_eq]; exact hv)⟩
  · intro x r hr hx p hpl
    obtain ⟨hLi, hLj⟩ := hloc x r hr hx
    cases p with
    | name xi =>
        obtain ⟨s, hs, hsr⟩ := hLi xi hpl
        refine ⟨.inl s, BFace.ptLoc_name_of_loc hs s.isLt, ?_⟩
        rw [← hsr]
        exact PlG.root_spec Bi.P s
    | port u j =>
        have hu : Bi.L.ctrl u ≠ none := LiG.ctrl_of_link_port Bi.L hpl
        obtain ⟨hAj, xj, hxj, hBj⟩ := hport u j x hpl
        obtain ⟨s, hs, hsr⟩ := hLj xj hBj
        obtain ⟨w, hw, hrt⟩ := Aj.scope.2 xj s.val s.isLt hs (.port u j) hxj
        have ew : Sum.inr u = w := Option.some.inj ((BFace.ptLoc_port H u j).symm.trans hw)
        subst ew
        have hcu : Aj.big.P.ctrl u ≠ none := by rw [Aj.big.ctrl_eq]; exact hAj
        have g := PlG.rootOf_comp (Big.disjointP hdj) hrt (PlG.root_spec Bj.P s)
          (fun x' hx' => by cases hx'; exact hcu)
        rw [hsr, ← hGP] at g
        exact ⟨.inr u, rfl, PlG.rootOf_comp_B_inv (Big.disjointP hdi) g u rfl
          (by rw [Bi.ctrl_eq]; exact hu)⟩

/-! ## The top and the mediators -/

section Top

variable {Ii T' Of : BFace}

/-- In `Cᵢ = T ∘ Bᵢ`, a port of a node of `T` is linked as in `T`, and binds
    as in `T`. -/
theorem side_port (Bi : Big S Ii.face Of.face) (T : Big S Of.face T'.face)
    (Ci : BBig B Ii T') (hd : Bi.L.Disjoint T.L) (hC : Ci.big = T.comp Bi hd) {u i : Nat} {l : Lk} (hu : T.L.link (.port u i) = some l) :
    Ci.big.L.link (.port u i) = some l ∧ ∀ i', bindB B Ci.big.L.ctrl u i' = bindB B T.L.ctrl u i' := by
  have hTu : T.L.ctrl u ≠ none := LiG.ctrl_of_link_port T.L hu
  have hBu : Bi.L.ctrl u = none := LiG.ctrl_none_of_disj hd hTu
  have e₁ : Ci.big.L.link (.port u i) = LiG.compLink T.L Bi.L (.port u i) :=
    congrArg (fun G : Big S Ii.face T'.face => G.L.link (.port u i)) hC
  have e₂ : Ci.big.L.ctrl u = LiG.compCtrl T.L Bi.L u :=
    congrArg (fun G : Big S Ii.face T'.face => G.L.ctrl u) hC
  refine ⟨?_, fun i' => bindB_congr B (e₂.trans (LiG.compCtrl_of_none T.L Bi.L hBu)) i'⟩
  rw [e₁, LiG.compLink_port_of_none T.L Bi.L hBu i, hu]

/-- In `Cᵢ = T ∘ Bᵢ`, a name of `Iᵢ` linked by `Bᵢ` to a name `x` is linked
    as `x` is in `T`. -/
theorem side_name (Bi : Big S Ii.face Of.face) (T : Big S Of.face T'.face)
    (Ci : BBig B Ii T') (hd : Bi.L.Disjoint T.L) (hC : Ci.big = T.comp Bi hd) {xi x : Nat} {l : Lk} (hxi : Bi.L.link (.name xi) = some (.name x))
    (hx : T.L.link (.name x) = some l) : Ci.big.L.link (.name xi) = some l := by
  have e₁ : Ci.big.L.link (.name xi) = LiG.compLink T.L Bi.L (.name xi) :=
    congrArg (fun G : Big S Ii.face T'.face => G.L.link (.name xi)) hC
  rw [e₁]
  show (Bi.L.link (.name xi)).bind (LiG.liftL T.L) = _
  rw [hxi]
  exact hx

/-- **A name of `Iᵢ` linked through `Bᵢ` to a peer of a binding port of `T`
    is local, and the port's node is above the root of its site in `Bᵢ`**
    (the scope rule of `Cᵢ = T ∘ Bᵢ`). -/
theorem side_above (Bi : Big S Ii.face Of.face) (T : Big S Of.face T'.face)
    (Ci : BBig B Ii T') (hd : Bi.L.Disjoint T.L) (hC : Ci.big = T.comp Bi hd) {u i e xi x : Nat} (hb : bindB B T.L.ctrl u i = true)
    (hu : T.L.link (.port u i) = some (.edge e)) (hxi : Bi.L.link (.name xi) = some (.name x))
    (hx : T.L.link (.name x) = some (.edge e)) :
    ∃ s : Fin Ii.face.width, Ii.loc xi = some s.val ∧ T.P.Above (.inl (Bi.P.root s)) u := by
  have hTu : T.L.ctrl u ≠ none := LiG.ctrl_of_link_port T.L hu
  obtain ⟨h1, hbC⟩ := side_port Bi T Ci hd hC hu
  have h2 := side_name Bi T Ci hd hC hxi hx
  obtain ⟨w, hw, hab⟩ := Ci.scope.1 u i (.edge e) ((hbC i).trans hb) h1 (.name xi)
    (fun h => nomatch h) h2
  obtain ⟨s, rfl, hs⟩ := BFace.ptLoc_name hw
  have hCP : Ci.big.P = T.P.comp Bi.P (Big.disjointP hd) := congrArg Big.P hC
  rw [hCP] at hab
  obtain ⟨r, hr, hab'⟩ := PlG.above_comp_root_inv (Big.disjointP hd) hab (fun _ e => nomatch e)
    (by rw [T.ctrl_eq]; exact hTu)
  rw [← PlG.root_eq hr] at hab'
  exact ⟨s, hs, hab'⟩

/-- **A name of `Iᵢ` linked through `Bᵢ` to a local outer name `y` of `T`
    is local, and the root of its site in `Bᵢ` lies in region `y` of `T`**
    (the scope rule of `Cᵢ = T ∘ Bᵢ`). -/
theorem side_root (Bi : Big S Ii.face Of.face) (T : Big S Of.face T'.face)
    (Ci : BBig B Ii T') (hd : Bi.L.Disjoint T.L) (hC : Ci.big = T.comp Bi hd) {xi x y r : Nat} (hr : r < T'.face.width) (hy : T'.loc y = some r)
    (hxi : Bi.L.link (.name xi) = some (.name x)) (hx : T.L.link (.name x) = some (.name y)) :
    ∃ s : Fin Ii.face.width, Ii.loc xi = some s.val ∧ T.P.RootOf (.inl (Bi.P.root s)) ⟨r, hr⟩ := by
  have h2 := side_name Bi T Ci hd hC hxi hx
  obtain ⟨w, hw, hrt⟩ := Ci.scope.2 y r hr hy (.name xi) h2
  obtain ⟨s, rfl, hs⟩ := BFace.ptLoc_name hw
  have hCP : Ci.big.P = T.P.comp Bi.P (Big.disjointP hd) := congrArg Big.P hC
  rw [hCP] at hrt
  have e := PlG.root_eq hrt
  rw [PlG.root_comp] at e
  refine ⟨s, hs, ?_⟩
  rw [← e]
  exact PlG.root_spec T.P _

end Top

/-- **An outer factor of the legs obeys the scope rule and the repair**
    (TR-580's proof of Prop 11.5): `T` with `T ∘ B₀ = C₀`, `T ∘ B₁ = C₁`
    binding, every name of the interface linked from a name of `I₀` or `I₁`,
    and a name to which only local names are linked local at the root of
    their sites.  Both the top of the RPO and its mediators are such. -/
theorem top_ok {I₀ I₁ T' Of : BFace} (B₀ : Big S I₀.face Of.face) (B₁ : Big S I₁.face Of.face)
    (T : Big S Of.face T'.face) (C₀ : BBig B I₀ T') (C₁ : BBig B I₁ T')
    (hd₀ : B₀.L.Disjoint T.L) (hd₁ : B₁.L.Disjoint T.L)
    (hC₀ : C₀.big = T.comp B₀ hd₀) (hC₁ : C₁.big = T.comp B₁ hd₁)
    (hsurj : ∀ x, Of.face.names.mem x = true → ∃ z, legN B₀ B₁ z = some (.name x))
    (hL₀ : ∀ x x₀ (s : Fin I₀.face.width),
      (∀ z, legN B₀ B₁ z = some (.name x) → zLoc I₀ I₁ z ≠ none) →
      B₀.L.link (.name x₀) = some (.name x) → I₀.loc x₀ = some s.val →
      Of.loc x = some (B₀.P.root s).val)
    (hL₁ : ∀ x x₁ (s : Fin I₁.face.width),
      (∀ z, legN B₀ B₁ z = some (.name x) → zLoc I₀ I₁ z ≠ none) →
      B₁.L.link (.name x₁) = some (.name x) → I₁.loc x₁ = some s.val →
      Of.loc x = some (B₁.P.root s).val) :
    ScopeRule (I := Of) (J := T') B T ∧ PortsClosed B T := by
  have closed : PortsClosed B T := by
    intro u i y hb hl
    obtain ⟨h1, hbC⟩ := side_port B₀ T C₀ hd₀ hC₀ hl
    exact C₀.closed u i y ((hbC i).trans hb) h1
  have hC₀P : C₀.big.P = T.P.comp B₀.P (Big.disjointP hd₀) := congrArg Big.P hC₀
  have hmem : ∀ x l, T.L.link (.name x) = some l → Of.face.names.mem x = true := by
    intro x l hl
    rw [← T.L.dom_name x, hl]
    rfl
  refine ⟨⟨?_, ?_⟩, closed⟩
  · intro u i l hb hl p hp hpl
    cases l with
    | name y => exact absurd hl (closed u i y hb)
    | edge e =>
        cases p with
        | port u' j' =>
            -- a peer port: a peer in `C₀`
            have hTu' : T.L.ctrl u' ≠ none := LiG.ctrl_of_link_port T.L hpl
            obtain ⟨h1, hbC⟩ := side_port B₀ T C₀ hd₀ hC₀ hl
            obtain ⟨h2, _⟩ := side_port B₀ T C₀ hd₀ hC₀ hpl
            obtain ⟨w, hw, hab⟩ := C₀.scope.1 u i (.edge e) ((hbC i).trans hb) h1 (.port u' j') hp h2
            have ew : Sum.inr u' = w := Option.some.inj ((BFace.ptLoc_port I₀ u' j').symm.trans hw)
            subst ew
            rw [hC₀P] at hab
            exact ⟨.inr u', rfl, PlG.above_comp_B_inv (Big.disjointP hd₀) hab u' rfl
              (by rw [T.ctrl_eq]; exact hTu')⟩
        | name x =>
            -- a peer name: linked from local names of `I₀`, `I₁`
            obtain ⟨z, hz⟩ := hsurj x (hmem x _ hpl)
            have hall : ∀ z', legN B₀ B₁ z' = some (.name x) → zLoc I₀ I₁ z' ≠ none := by
              intro z' hz'
              cases z' with
              | inl x₀ =>
                  obtain ⟨s, hs, _⟩ := side_above B₀ T C₀ hd₀ hC₀ hb hl hz' hpl
                  show I₀.loc x₀ ≠ none
                  rw [hs]
                  exact fun h => nomatch h
              | inr x₁ =>
                  obtain ⟨s, hs, _⟩ := side_above B₁ T C₁ hd₁ hC₁ hb hl hz' hpl
                  show I₁.loc x₁ ≠ none
                  rw [hs]
                  exact fun h => nomatch h
            cases z with
            | inl x₀ =>
                obtain ⟨s, hs, hab⟩ := side_above B₀ T C₀ hd₀ hC₀ hb hl hz hpl
                exact ⟨.inl (B₀.P.root s),
                  BFace.ptLoc_name_of_loc (hL₀ x x₀ s hall hz hs) (B₀.P.root s).isLt, hab⟩
            | inr x₁ =>
                obtain ⟨s, hs, hab⟩ := side_above B₁ T C₁ hd₁ hC₁ hb hl hz hpl
                exact ⟨.inl (B₁.P.root s),
                  BFace.ptLoc_name_of_loc (hL₁ x x₁ s hall hz hs) (B₁.P.root s).isLt, hab⟩
  · intro y r hr hy p hpl
    cases p with
    | port u' j' =>
        -- a port: in region `y` of `C₀`
        have hTu' : T.L.ctrl u' ≠ none := LiG.ctrl_of_link_port T.L hpl
        obtain ⟨h2, _⟩ := side_port B₀ T C₀ hd₀ hC₀ hpl
        obtain ⟨w, hw, hrt⟩ := C₀.scope.2 y r hr hy (.port u' j') h2
        have ew : Sum.inr u' = w := Option.some.inj ((BFace.ptLoc_port I₀ u' j').symm.trans hw)
        subst ew
        rw [hC₀P] at hrt
        exact ⟨.inr u', rfl, PlG.rootOf_comp_B_inv (Big.disjointP hd₀) hrt u' rfl
          (by rw [T.ctrl_eq]; exact hTu')⟩
    | name x =>
        -- a name: linked from local names of `I₀`, `I₁`
        obtain ⟨z, hz⟩ := hsurj x (hmem x _ hpl)
        have hall : ∀ z', legN B₀ B₁ z' = some (.name x) → zLoc I₀ I₁ z' ≠ none := by
          intro z' hz'
          cases z' with
          | inl x₀ =>
              obtain ⟨s, hs, _⟩ := side_root B₀ T C₀ hd₀ hC₀ hr hy hz' hpl
              show I₀.loc x₀ ≠ none
              rw [hs]
              exact fun h => nomatch h
          | inr x₁ =>
              obtain ⟨s, hs, _⟩ := side_root B₁ T C₁ hd₁ hC₁ hr hy hz' hpl
              show I₁.loc x₁ ≠ none
              rw [hs]
              exact fun h => nomatch h
        cases z with
        | inl x₀ =>
            obtain ⟨s, hs, hrt⟩ := side_root B₀ T C₀ hd₀ hC₀ hr hy hz hpl
            exact ⟨.inl (B₀.P.root s),
              BFace.ptLoc_name_of_loc (hL₀ x x₀ s hall hz hs) (B₀.P.root s).isLt, hrt⟩
        | inr x₁ =>
            obtain ⟨s, hs, hrt⟩ := side_root B₁ T C₁ hd₁ hC₁ hr hy hz hpl
            exact ⟨.inl (B₁.P.root s),
              BFace.ptLoc_name_of_loc (hL₁ x x₁ s hall hz hs) (B₁.P.root s).isLt, hrt⟩

/-! ## Binding RPOs -/

/-- **The forgetful functor on relative bounds**: a binding relative bound's
    underlying pure triple is a pure relative bound. -/
def BBig.forgetRel {H I₀ I₁ K : BFace} {A₀ : BBig B H I₀} {A₁ : BBig B H I₁}
    {D₀ : BBig B I₀ K} {D₁ : BBig B I₁ K} (b : (BBG B).RelBound A₀ A₁ D₀ D₁) :
    (BIG S).RelBound A₀.big A₁.big D₀.big D₁.big :=
  ⟨b.obj.face, b.h₀.big, b.h₁.big, b.h.big,
    (match b.bound with | ⟨x, h₀, h₁⟩ => ⟨x.big, h₀, h₁⟩), b.c₀, b.c₁⟩

/-- **TR-580 Prop 11.5 (binding RPOs), with Construction 11.4**: whenever
    binding bigraphs have a bound, they have an RPO relative to it, and its
    underlying pure triple is a pure RPO. -/
theorem bbg_rpo_forget {H I₀ I₁ K : BFace} (A₀ : BBig B H I₀) (A₁ : BBig B H I₁)
    (D₀ : BBig B I₀ K) (D₁ : BBig B I₁ K) (hD : (BBG B).IsBound A₀ A₁ D₀ D₁) :
    ∃ b : (BBG B).RelBound A₀ A₁ D₀ D₁, (BBG B).IsRPO b ∧ (BIG S).IsRPO (BBig.forgetRel b) := by
  obtain ⟨xb, hx₀, hx₁⟩ := hD
  -- the pure RPO `(B′₀, B′₁, B′)`
  obtain ⟨b, hb, sp⟩ := big_rpo_spec A₀.big A₁.big D₀.big D₁.big ⟨xb.big, hx₀, hx₁⟩
  obtain ⟨_, ⟨hd₀, hG₀⟩, ⟨hd₁, hG₁⟩⟩ := b.bound
  have hG : b.h₀.comp A₀.big hd₀ = b.h₁.comp A₁.big hd₁ := hG₀.symm.trans hG₁
  obtain ⟨hdT₀, hT₀⟩ := b.c₀
  obtain ⟨hdT₁, hT₁⟩ := b.c₁
  -- its interface, with the locality of Construction 11.4
  let OB : BFace := rpoFace b.h₀ b.h₁
  have hloc : ∀ x r (hr : r < OB.face.width), OB.loc x = some r →
      (∀ x₀, b.h₀.L.link (.name x₀) = some (.name x) →
        ∃ s : Fin I₀.face.width, I₀.loc x₀ = some s.val ∧ b.h₀.P.root s = ⟨r, hr⟩) ∧
      (∀ x₁, b.h₁.L.link (.name x₁) = some (.name x) →
        ∃ s : Fin I₁.face.width, I₁.loc x₁ = some s.val ∧ b.h₁.P.root s = ⟨r, hr⟩) := by
    intro x r hr hx
    refine ⟨fun x₀ h₀ => ?_, fun x₁ h₁ => ?_⟩
    · obtain ⟨s, hs, hsr⟩ := rpoLoc_pre b.h₀ b.h₁ A₀ A₁ hd₀ hd₁ hG sp.gen sp.ker hx (.inl x₀) h₀
      obtain ⟨hs', e⟩ := siteRoot_some (P := b.h₀.P) hsr
      exact ⟨⟨s, hs'⟩, hs, Fin.ext e⟩
    · obtain ⟨s, hs, hsr⟩ := rpoLoc_pre b.h₀ b.h₁ A₀ A₁ hd₀ hd₁ hG sp.gen sp.ker hx (.inr x₁) h₁
      obtain ⟨hs', e⟩ := siteRoot_some (P := b.h₁.P) hsr
      exact ⟨⟨s, hs'⟩, hs, Fin.ext e⟩
  have hL₀ : ∀ x x₀ (s : Fin I₀.face.width),
      (∀ z, legN b.h₀ b.h₁ z = some (.name x) → zLoc I₀ I₁ z ≠ none) →
      b.h₀.L.link (.name x₀) = some (.name x) → I₀.loc x₀ = some s.val →
      OB.loc x = some (b.h₀.P.root s).val :=
    fun x x₀ s hall hz hs => (rpoLoc_of_pre b.h₀ b.h₁ A₀ A₁ hd₀ hd₁ hG sp.gen sp.ker (y := x)
      (z := .inl x₀) hall hz hs).trans (siteRoot_of b.h₀.P s)
  have hL₁ : ∀ x x₁ (s : Fin I₁.face.width),
      (∀ z, legN b.h₀ b.h₁ z = some (.name x) → zLoc I₀ I₁ z ≠ none) →
      b.h₁.L.link (.name x₁) = some (.name x) → I₁.loc x₁ = some s.val →
      OB.loc x = some (b.h₁.P.root s).val :=
    fun x x₁ s hall hz hs => (rpoLoc_of_pre b.h₀ b.h₁ A₀ A₁ hd₀ hd₁ hG sp.gen sp.ker (y := x)
      (z := .inr x₁) hall hz hs).trans (siteRoot_of b.h₁.P s)
  -- the legs and the top are binding bigraphs
  have ok₀ := leg_ok (Of := OB) A₀ A₁ b.h₀ b.h₁ b.h D₀ hd₀ hd₁ hG hdT₀ hT₀ sp.node₀ hloc
  have ok₁ := leg_ok (Of := OB) A₁ A₀ b.h₁ b.h₀ b.h D₁ hd₁ hd₀ hG.symm hdT₁ hT₁ sp.node₁
    (fun x r hr hx => ⟨(hloc x r hr hx).2, (hloc x r hr hx).1⟩)
  have okT := top_ok (Of := OB) b.h₀ b.h₁ b.h D₀ D₁ hdT₀ hdT₁ hT₀ hT₁ sp.surj hL₀ hL₁
  let BB₀ : BBig B I₀ OB := ⟨b.h₀, ok₀.1, ok₀.2⟩
  let BB₁ : BBig B I₁ OB := ⟨b.h₁, ok₁.1, ok₁.2⟩
  let BB : BBig B OB K := ⟨b.h, okT.1, okT.2⟩
  have hbound : (BBG B).IsBound A₀ A₁ BB₀ BB₁ := ⟨BBig.comp BB₀ A₀ hd₀, ⟨hd₀, rfl⟩, ⟨hd₁, hG⟩⟩
  refine ⟨⟨OB, BB₀, BB₁, BB, hbound, ⟨hdT₀, hT₀⟩, ⟨hdT₁, hT₁⟩⟩, ?_, hb⟩
  -- the mediator to a binding relative bound is the pure one
  intro k
  obtain ⟨j, ⟨m₀, m₁, m₂⟩, hu⟩ := hb (BBig.forgetRel k)
  obtain ⟨hdj₀, hj₀⟩ := m₀
  obtain ⟨hdj₁, hj₁⟩ := m₁
  have okj := top_ok (Of := OB) b.h₀ b.h₁ j k.h₀ k.h₁ hdj₀ hdj₁ hj₀ hj₁ sp.surj hL₀ hL₁
  refine ⟨⟨j, okj.1, okj.2⟩, ⟨⟨hdj₀, hj₀⟩, ⟨hdj₁, hj₁⟩, m₂⟩, ?_⟩
  intro j' ⟨n₀, n₁, n₂⟩
  exact BBig.ext (hu j'.big ⟨n₀, n₁, n₂⟩)

/-- **TR-580 Prop 11.5 (binding RPOs)**: whenever binding bigraphs have a
    bound, they have an RPO relative to it; its underlying pure triple is a
    pure RPO (`bbg_rpo_forget`). -/
theorem bbg_rpo {H I₀ I₁ K : BFace} (A₀ : BBig B H I₀) (A₁ : BBig B H I₁) (D₀ : BBig B I₀ K)
    (D₁ : BBig B I₁ K) (hD : (BBG B).IsBound A₀ A₁ D₀ D₁) :
    ∃ b : (BBG B).RelBound A₀ A₁ D₀ D₁, (BBG B).IsRPO b := by
  obtain ⟨b, hb, _⟩ := bbg_rpo_forget A₀ A₁ D₀ D₁ hD
  exact ⟨b, hb⟩

/-- **Binding bigraphs have RPOs** (TR-580 Prop 11.5), in the form Theorem
    5.5 asks for. -/
theorem bbgw_hasRPOs
    (R : {J : BFace} → BBig B BFace.origin J → BBig B BFace.origin J → Prop)
    (hR : ∀ {J : BFace} {r r' : BBig B BFace.origin J} (π σ : Perm), R r r' →
      R (r.tr π) (r'.tr σ)) :
    (BBGW B R hR).HasRPOs := by
  intro H I₀ I₁ K f₀ f₁ g₀ g₁ hb
  exact bbg_rpo f₀ f₁ g₀ g₁ hb

/-- **TR-580 Corollary 12.4 (congruence of wide bisimilarity) for binding
    bigraphs**: in any concrete binding BRS, wide bisimilarity of agents is
    a congruence. -/
theorem bbg_bisim_congr
    (R : {J : BFace} → BBig B BFace.origin J → BBig B BFace.origin J → Prop)
    (hR : ∀ {J : BFace} {r r' : BBig B BFace.origin J} (π σ : Perm), R r r' →
      R (r.tr π) (r'.tr σ))
    {I J : BFace} {a₀ a₁ : BBig B BFace.origin I} (C : BBig B I J)
    {x₀ x₁ : BBig B BFace.origin J} (h : (BBGW B R hR).Bisim a₀ a₁)
    (h₀ : (BBGW B R hR).Comp C a₀ x₀) (h₁ : (BBGW B R hR).Comp C a₁ x₁) :
    (BBGW B R hR).Bisim x₀ x₁ :=
  WRS.bisim_congr (bbgw_hasRPOs R hR) C h h₀ h₁

end Bigraph.Concrete

