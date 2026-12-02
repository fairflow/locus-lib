/-
  **The precategory ´BBG of concrete binding bigraphs, and binding bigraphs
  as a wide reactive system** (TR-580 Def 11.3, Prop 12.3).

  TR-580 Def 11.3 defines composition and identities of binding bigraphs as
  those of the underlying pure bigraphs, and asserts without proof that
  they respect the scope rule.  For composition that is false as the rule is
  stated (`ScopeRuleCounter.lean`, where its relation to Milner's own
  correction of his book's scope discipline is recorded); with the repair
  of `Binding.lean`,
  `PortsClosed` (a binding port's link is an edge), it is true
  (`scopeRule_comp`), and the repair is itself preserved
  (`portsClosed_comp`).

  The argument for `scopeRule_comp`, for `C ∘ A` with `A : I → J`,
  `C : J → K`.
  * A binding port of `A`: its link in `A` is an edge `e` of `A`
    (`PortsClosed`), and its link in `C ∘ A` is `e`.  No point of `C` and no
    name of `J` reaches `e` (supports are disjoint), so its peers in `C ∘ A`
    are its peers in `A`, located below it in `A`, so in `C ∘ A`
    (`above_comp_A`).
  * A binding port of `C`, at `v`: its link is an edge `e` of `C`.  A peer
    in `C ∘ A` is a port of `C`, a peer in `C`, located below `v` in `C`, so
    in `C ∘ A` (`above_comp_B`); or a point of `A` (or of `I`) linked in `A`
    to a name `x` of `J` with `C(x) = e`.  Then `x` is a peer of the binder
    in `C`, so local, at a site `s` below `v` in `C`; and, by the rule for
    `A`'s local outer name `x`, the point lies in region `s` of `A`, so
    below `v` in `C ∘ A` (`above_comp_root`).
  * A local outer name `y` of `K`, at the root `r`: a point linked to it in
    `C ∘ A` is a port of `C`, in region `r` of `C` (`rootOf_comp_B`), or a
    point of `A` linked to a name `x` of `J` with `C(x) = y`; `x` is then
    local at a site `s` in region `r` of `C`, and the point lies in region
    `s` of `A`, so in region `r` of `C ∘ A` (`rootOf_comp`).

  Identities obey the rule and the repair (`scopeRule_id`), and so does
  translation (`scopeRule_tr`).  So the binding bigraphs over a binding
  signature form a precategory, ´BBG (`BBG`), with composition that of the
  underlying pure bigraphs (`bbg_comp_iff`), and, with support, width and
  activity those of the underlying pure bigraph, a wide reactive system
  over any ground rules closed under translation (`BBGW`, TR-580 Prop 12.3).
-/
import Bigraph.Concrete.Binding

set_option autoImplicit false

namespace Bigraph.Concrete

variable {Ctrl : Type} {S : Sig Ctrl}

/-! ## Locations -/

namespace BFace

/-- A port is located at its node:
    $$\mathrm{loc}_I(v, i) = v$$ -/
theorem ptLoc_port (I : BFace) (u j : Nat) : I.ptLoc (.port u j) = some (.inr u) := rfl

/-- A located inner name is local, at a site:
    $$\mathrm{loc}_I(x) = w \implies \exists s.\ w = s \wedge \mathrm{loc}(x) = s$$ -/
theorem ptLoc_name {I : BFace} {x : Nat} {w : Fin I.face.width ⊕ Nat}
    (h : I.ptLoc (.name x) = some w) : ∃ s : Fin I.face.width, w = .inl s ∧ I.loc x = some s.val := by
  have h' : (match I.loc x with
      | some s => if hs : s < I.face.width then some (Sum.inl ⟨s, hs⟩) else none
      | none => none) = some w := h
  cases hl : I.loc x with
  | none => rw [hl] at h'; exact nomatch h'
  | some s =>
      rw [hl] at h'
      have h2 : (if hs : s < I.face.width then some (Sum.inl ⟨s, hs⟩ : Fin I.face.width ⊕ Nat)
          else none) = some w := h'
      by_cases hs : s < I.face.width
      · rw [dif_pos hs] at h2
        exact ⟨⟨s, hs⟩, (Option.some.inj h2).symm, rfl⟩
      · rw [dif_neg hs] at h2
        exact nomatch h2

/-- A local inner name is located at its site:
    $$\mathrm{loc}(x) = s < m \implies \mathrm{loc}_I(x) = s$$ -/
theorem ptLoc_name_of_loc {I : BFace} {x s : Nat} (h : I.loc x = some s) (hs : s < I.face.width) :
    I.ptLoc (.name x) = some (.inl ⟨s, hs⟩) := by
  show (match I.loc x with
      | some s => if hs : s < I.face.width then some (Sum.inl ⟨s, hs⟩ : Fin I.face.width ⊕ Nat)
        else none
      | none => none) = _
  rw [h]
  exact dif_pos hs

/-- A point located at a node is a port of it:
    $$\mathrm{loc}_I(p) = u \implies \exists j.\ p = (u, j)$$ -/
theorem ptLoc_inr {I : BFace} {p : Pt} {w : Fin I.face.width ⊕ Nat} (h : I.ptLoc p = some w)
    {x : Nat} (hx : w = .inr x) : ∃ j, p = .port x j := by
  cases p with
  | name y =>
      obtain ⟨s, rfl, _⟩ := ptLoc_name h
      exact nomatch hx
  | port u j =>
      have e : Sum.inr u = w := Option.some.inj h
      subst e
      cases hx
      exact ⟨j, rfl⟩

/-- Locations are read through a translation: a point of `A.tr π` is
    located where its original is, renamed.
    $$\mathrm{loc}_I(\pi^{-1} p) = w \implies \exists w'.\ \mathrm{loc}_I(p) = w' \wedge \pi^{-1} w' = w$$ -/
theorem ptLoc_trPt (π : Perm) {I : BFace} {p : Pt} {w : Fin I.face.width ⊕ Nat}
    (h : I.ptLoc (LiG.trPt π p) = some w) :
    ∃ w', I.ptLoc p = some w' ∧ PlG.trPlace π w' = w := by
  cases p with
  | name x =>
      obtain ⟨s, rfl, _⟩ := ptLoc_name (x := x) h
      exact ⟨.inl s, h, rfl⟩
  | port u j =>
      have e : Sum.inr (π.g u) = w := Option.some.inj h
      subst e
      exact ⟨.inr u, rfl, rfl⟩

end BFace

/-! ## Binding ports -/

/-- Whether `(v, i)` binds reads the control of `v` only. -/
theorem bindB_congr (B : Bg.BindSig S) {c c' : Nat → Option Ctrl} {v : Nat} (h : c v = c' v)
    (i : Nat) : bindB B c v i = bindB B c' v i := by
  unfold bindB
  rw [h]

namespace LiG

/-- A linked port is a port of a node:
    $$\mathrm{link}_A(u, j) = l \implies u \in V_A$$ -/
theorem ctrl_of_link_port {X Y : NSet} (A : LiG S X Y) {u j : Nat} {l : Lk}
    (h : A.link (.port u j) = some l) : A.ctrl u ≠ none :=
  fun hn => nomatch (A.link_port_none hn j).symm.trans h

/-- **A point of `C ∘ A`**: a point of `A` (an inner name, or a port of a
    node of `A`), linked through `C`; or a port of a node of `C`, linked in
    `C`. -/
theorem compLink_cases {X Y Z : NSet} (C : LiG S Y Z) (A : LiG S X Y) {p : Pt} {l : Lk}
    (h : compLink C A p = some l) :
    ((∀ u j, p = .port u j → A.ctrl u ≠ none) ∧ (A.link p).bind (liftL C) = some l) ∨
      (∃ u j, p = .port u j ∧ A.ctrl u = none ∧ C.link (.port u j) = some l) := by
  cases p with
  | name x => exact .inl ⟨fun _ _ e => (nomatch e), h⟩
  | port u j =>
      cases hA : A.ctrl u with
      | some c =>
          refine .inl ⟨fun u' j' e => ?_, (compLink_port_of_some C A hA j).symm.trans h⟩
          cases e
          rw [hA]
          exact fun h' => nomatch h'
      | none => exact .inr ⟨u, j, rfl, hA, (compLink_port_of_none C A hA j).symm.trans h⟩

/-- Renaming links is injective:
    $$\pi\,o = \pi\,o' \implies o = o'$$ -/
theorem renameL_inj (π : Perm) {o o' : Option Lk} (h : renameL π o = renameL π o') : o = o' := by
  cases o with
  | none =>
      cases o' with
      | none => rfl
      | some _ => exact nomatch h
  | some l =>
      cases o' with
      | none => exact nomatch h
      | some l' =>
          cases l with
          | edge e =>
              cases l' with
              | edge e' =>
                  have h' : Lk.edge (π.f e) = Lk.edge (π.f e') := Option.some.inj h
                  rw [WRS.perm_inj π (Lk.edge.inj h')]
              | name _ => exact nomatch h
          | name y =>
              cases l' with
              | edge _ => exact nomatch h
              | name _ => exact h

/-- A point of `A.tr π` read as the port `(π⁻¹ v, i)` of `A` is the port
    `(v, i)`. -/
theorem trPt_eq_port {π : Perm} {p : Pt} {v i : Nat} (h : trPt π p = .port (π.g v) i) :
    p = .port v i := by
  cases p with
  | name _ => exact nomatch h
  | port u j =>
      have h' : Pt.port (π.g u) j = Pt.port (π.g v) i := h
      obtain ⟨hu, hj⟩ := Pt.port.inj h'
      have e : u = v := by
        have := congrArg π.f hu
        rw [π.fg, π.fg] at this
        exact this
      rw [e, hj]

end LiG

/-- A point of `A` located at a node is located at a node of `A`'s place
    graph, when every port it could be is a port of a node of `A`. -/
theorem nodeAt {I : BFace} {J : Face} (A : Big S I.face J) {p : Pt} {w : Fin I.face.width ⊕ Nat}
    (hp : ∀ u j, p = .port u j → A.L.ctrl u ≠ none) (h : I.ptLoc p = some w) :
    ∀ x, w = .inr x → A.P.ctrl x ≠ none := fun x hx => by
  obtain ⟨j, e⟩ := BFace.ptLoc_inr h hx
  rw [A.ctrl_eq]
  exact hp x j e

/-! ## Composition preserves the scope rule, with the repair -/

variable {B : Bg.BindSig S}

/-- **With the repair, composition preserves the scope rule** (TR-580
    Def 11.3, repaired; without `PortsClosed` it fails,
    `ScopeRuleCounter.scopeRule_not_comp`).
    $$\frac{\mathrm{SR}(C) \quad \mathrm{SR}(A) \quad \mathrm{PC}(C) \quad \mathrm{PC}(A)}
      {\mathrm{SR}(C \circ A)}$$ -/
theorem scopeRule_comp {I J K : BFace} (C : Big S J.face K.face) (A : Big S I.face J.face)
    (h : A.L.Disjoint C.L) (hC : ScopeRule B C) (hA : ScopeRule B A) (cC : PortsClosed B C)
    (cA : PortsClosed B A) : ScopeRule B (C.comp A h) := by
  have hd := Big.disjointP h
  refine ⟨?_, ?_⟩
  · intro v i l hb hl p hp hpl
    cases hAv : A.L.ctrl v with
    | some c =>
        -- a binding port of `A`
        have hbA : bindB B A.L.ctrl v i = true :=
          (bindB_congr B ((LiG.compCtrl_of_some C.L A.L hAv).trans hAv.symm) i).symm.trans hb
        have hlA : (A.L.link (.port v i)).bind (LiG.liftL C.L) = some l :=
          (LiG.compLink_port_of_some C.L A.L hAv i).symm.trans hl
        rcases LiG.bind_liftL_some C.L hlA with ⟨hlA', e, rfl⟩ | ⟨y, hy, _⟩
        · have heA : A.L.supp e = true := A.L.supp_of_edge (A.L.cod_edge _ e hlA')
          rcases LiG.compLink_cases C.L A.L hpl with ⟨hpA, hpl'⟩ | ⟨u, j, rfl, _, hCu⟩
          · rcases LiG.bind_liftL_some C.L hpl' with ⟨hpl'', _⟩ | ⟨x, _, hCx⟩
            · obtain ⟨w, hw, hab⟩ := hA.1 v i (.edge e) hbA hlA' p hp hpl''
              exact ⟨w, hw, PlG.above_comp_A hd hab (nodeAt A hpA hw)⟩
            · exact absurd ⟨heA, C.L.supp_of_edge (C.L.cod_edge _ e hCx)⟩ (h e)
          · exact absurd ⟨heA, C.L.supp_of_edge (C.L.cod_edge _ e hCu)⟩ (h e)
        · exact absurd hy (cA v i y hbA)
    | none =>
        -- a binding port of `C`
        have hbC : bindB B C.L.ctrl v i = true :=
          (bindB_congr B (LiG.compCtrl_of_none C.L A.L hAv) i).symm.trans hb
        have hlC : C.L.link (.port v i) = some l :=
          (LiG.compLink_port_of_none C.L A.L hAv i).symm.trans hl
        cases l with
        | name y => exact absurd hlC (cC v i y hbC)
        | edge e =>
            have heC : C.L.supp e = true := C.L.supp_of_edge (C.L.cod_edge _ e hlC)
            rcases LiG.compLink_cases C.L A.L hpl with ⟨hpA, hpl'⟩ | ⟨u, j, rfl, _, hCu⟩
            · rcases LiG.bind_liftL_some C.L hpl' with ⟨hpl'', _⟩ | ⟨x, hx, hCx⟩
              · exact absurd ⟨A.L.supp_of_edge (A.L.cod_edge _ e hpl''), heC⟩ (h e)
              · -- linked through a name `x` of `J`, a peer of the binder in `C`
                obtain ⟨w', hw', hab⟩ :=
                  hC.1 v i (.edge e) hbC hlC (.name x) (fun e' => nomatch e') hCx
                obtain ⟨s, rfl, hxs⟩ := BFace.ptLoc_name hw'
                obtain ⟨w, hw, hr⟩ := hA.2 x s.val s.isLt hxs p hx
                exact ⟨w, hw, PlG.above_comp_root hd hr hab (nodeAt A hpA hw)⟩
            · -- a port of `C`, a peer of the binder in `C`
              obtain ⟨w, hw, hab⟩ := hC.1 v i (.edge e) hbC hlC (.port u j) hp hCu
              have e' : Sum.inr u = w := Option.some.inj hw
              subst e'
              exact ⟨.inr u, rfl, PlG.above_comp_B hd hab u rfl
                (by rw [C.ctrl_eq]; exact LiG.ctrl_of_link_port C.L hCu)⟩
  · intro y r hr hy p hpl
    rcases LiG.compLink_cases C.L A.L hpl with ⟨hpA, hpl'⟩ | ⟨u, j, rfl, _, hCu⟩
    · rcases LiG.bind_liftL_some C.L hpl' with ⟨_, e, he⟩ | ⟨x, hx, hCx⟩
      · exact nomatch he
      · -- linked through a name `x` of `J`
        obtain ⟨w', hw', hr'⟩ := hC.2 y r hr hy (.name x) hCx
        obtain ⟨s, rfl, hxs⟩ := BFace.ptLoc_name hw'
        obtain ⟨w, hw, hrA⟩ := hA.2 x s.val s.isLt hxs p hx
        exact ⟨w, hw, PlG.rootOf_comp hd hrA hr' (nodeAt A hpA hw)⟩
    · -- a port of `C`
      obtain ⟨w, hw, hr'⟩ := hC.2 y r hr hy (.port u j) hCu
      have e' : Sum.inr u = w := Option.some.inj hw
      subst e'
      exact ⟨.inr u, rfl, PlG.rootOf_comp_B hd hr' u rfl
        (by rw [C.ctrl_eq]; exact LiG.ctrl_of_link_port C.L hCu)⟩

/-- **Composition preserves the repair**: binding ports linked to edges.
    $$\frac{\mathrm{PC}(C) \quad \mathrm{PC}(A)}{\mathrm{PC}(C \circ A)}$$ -/
theorem portsClosed_comp {I J K : Face} (C : Big S J K) (A : Big S I J) (h : A.L.Disjoint C.L)
    (cC : PortsClosed B C) (cA : PortsClosed B A) : PortsClosed B (C.comp A h) := by
  intro v i y hb hl
  cases hAv : A.L.ctrl v with
  | some c =>
      have hbA : bindB B A.L.ctrl v i = true :=
        (bindB_congr B ((LiG.compCtrl_of_some C.L A.L hAv).trans hAv.symm) i).symm.trans hb
      have hlA : (A.L.link (.port v i)).bind (LiG.liftL C.L) = some (.name y) :=
        (LiG.compLink_port_of_some C.L A.L hAv i).symm.trans hl
      rcases LiG.bind_liftL_some C.L hlA with ⟨_, e, he⟩ | ⟨x, hx, _⟩
      · exact nomatch he
      · exact cA v i x hbA hx
  | none =>
      exact cC v i y ((bindB_congr B (LiG.compCtrl_of_none C.L A.L hAv) i).symm.trans hb)
        ((LiG.compLink_port_of_none C.L A.L hAv i).symm.trans hl)

/-! ## Identities -/

/-- **Identities obey the scope rule**: no binding port, and a point linked
    to a local outer name `y` is the inner name `y`, at the same site.
    $$\mathrm{SR}(\mathrm{id}_I)$$ -/
theorem scopeRule_id (I : BFace) : ScopeRule B (Big.id I.face : Big S I.face I.face) := by
  refine ⟨fun _ _ _ hb => (nomatch hb), ?_⟩
  intro y r hr hy p hp
  cases p with
  | name x =>
      have hp' : (if I.face.names.mem x = true then some (Lk.name x) else none) = some (Lk.name y) :=
        hp
      obtain ⟨_, e⟩ := LiG.ite_some hp'
      cases e
      exact ⟨.inl ⟨r, hr⟩, BFace.ptLoc_name_of_loc hy hr, .here rfl⟩
  | port _ _ => exact nomatch hp

/-- **Identities obey the repair**: they have no binding port.
    $$\mathrm{PC}(\mathrm{id}_I)$$ -/
theorem portsClosed_id (I : Face) : PortsClosed B (Big.id I : Big S I I) :=
  fun _ _ _ hb => nomatch hb

/-! ## Translation -/

/-- **Translation keeps the scope rule**: peers, binders and locations are
    renamed together.
    $$\frac{\mathrm{SR}(A)}{\mathrm{SR}(\pi \bullet A)}$$ -/
theorem scopeRule_tr (π : Perm) {I J : BFace} (A : Big S I.face J.face) (hA : ScopeRule B A) :
    ScopeRule B (A.tr π) := by
  refine ⟨?_, ?_⟩
  · intro v i l hb hl p hp hpl
    have hb' : bindB B A.L.ctrl (π.g v) i = true := hb
    have hl' : LiG.renameL π (A.L.link (.port (π.g v) i)) = some l := hl
    have hpl' : LiG.renameL π (A.L.link (LiG.trPt π p)) = some l := hpl
    cases hl0 : A.L.link (.port (π.g v) i) with
    | none => rw [hl0] at hl'; exact nomatch hl'
    | some l0 =>
        have hp0 : A.L.link (LiG.trPt π p) = some l0 :=
          (LiG.renameL_inj π (hpl'.trans hl'.symm)).trans hl0
        have hne : LiG.trPt π p ≠ .port (π.g v) i := fun e => hp (LiG.trPt_eq_port e)
        obtain ⟨w, hw, hab⟩ := hA.1 (π.g v) i l0 hb' hl0 _ hne hp0
        obtain ⟨w', hw', e⟩ := BFace.ptLoc_trPt π hw
        refine ⟨w', hw', ?_⟩
        have hab' := PlG.above_of_tr π hab w' e
        rw [π.fg] at hab'
        exact hab'
  · intro y r hr hy p hpl
    have hpl' : LiG.renameL π (A.L.link (LiG.trPt π p)) = some (.name y) := hpl
    obtain ⟨w, hw, hrt⟩ := hA.2 y r hr hy _ (LiG.renameL_eq_name π hpl')
    obtain ⟨w', hw', e⟩ := BFace.ptLoc_trPt π hw
    exact ⟨w', hw', PlG.rootOf_tr π hrt w' e⟩

/-- **Translation keeps the repair.**
    $$\frac{\mathrm{PC}(A)}{\mathrm{PC}(\pi \bullet A)}$$ -/
theorem portsClosed_tr (π : Perm) {I J : Face} (A : Big S I J) (cA : PortsClosed B A) :
    PortsClosed B (A.tr π) := by
  intro v i y hb hl
  have hl' : LiG.renameL π (A.L.link (.port (π.g v) i)) = some (.name y) := hl
  exact cA (π.g v) i y hb (LiG.renameL_eq_name π hl')

/-! ## The precategory ´BBG -/

namespace BBig

/-- **The identity** of `I`: the pure identity of `I^u`. -/
def id (I : BFace) : BBig B I I := ⟨Big.id I.face, scopeRule_id I, portsClosed_id I.face⟩

/-- **Composition** `C ∘ A`: the pure composite, for disjoint supports. -/
def comp {I J K : BFace} (C : BBig B J K) (A : BBig B I J) (h : A.big.L.Disjoint C.big.L) :
    BBig B I K :=
  ⟨C.big.comp A.big h, scopeRule_comp C.big A.big h C.scope A.scope C.closed A.closed,
    portsClosed_comp C.big A.big h C.closed A.closed⟩

/-- **Support translation** `π • A`: the pure translate. -/
def tr (π : Perm) {I J : BFace} (A : BBig B I J) : BBig B I J :=
  ⟨A.big.tr π, scopeRule_tr π A.big A.scope, portsClosed_tr π A.big A.closed⟩

end BBig

variable (B)

/-- **The precategory ´BBG** (TR-580 Def 11.3): binding interfaces, binding
    bigraphs, composition and identities those of the underlying pure
    bigraphs. -/
def BBG : PreCat.{0, 0} where
  Obj := BFace
  Hom := BBig B
  id := BBig.id
  Comp := fun C A X => ∃ h : A.big.L.Disjoint C.big.L, X.big = C.big.comp A.big h
  comp_fun := fun ⟨_, h⟩ ⟨_, h'⟩ => BBig.ext (h.trans h'.symm)
  id_left := fun A => ⟨Big.disjoint_id_left A.big, (Big.comp_id_left A.big _).symm⟩
  id_right := fun A => ⟨Big.disjoint_id_right A.big, (Big.comp_id_right A.big _).symm⟩
  assoc := by
    intro a b c d f g k x
    constructor
    · rintro ⟨gf, ⟨h₁, e₁⟩, ⟨h₂, e₂⟩⟩
      obtain ⟨kg, ⟨h₃, e₃⟩, ⟨h₄, e₄⟩⟩ :=
        ((BIG S).assoc f.big g.big k.big x.big).mp ⟨gf.big, ⟨h₁, e₁⟩, ⟨h₂, e₂⟩⟩
      subst e₃
      exact ⟨BBig.comp k g h₃, ⟨h₃, rfl⟩, ⟨h₄, e₄⟩⟩
    · rintro ⟨kg, ⟨h₁, e₁⟩, ⟨h₂, e₂⟩⟩
      obtain ⟨gf, ⟨h₃, e₃⟩, ⟨h₄, e₄⟩⟩ :=
        ((BIG S).assoc f.big g.big k.big x.big).mpr ⟨kg.big, ⟨h₁, e₁⟩, ⟨h₂, e₂⟩⟩
      subst e₃
      exact ⟨BBig.comp g f h₃, ⟨h₃, rfl⟩, ⟨h₄, e₄⟩⟩

variable {B}

/-- **The forgetful functor on composites**: `C ∘ A = X` in ´BBG iff
    `C^u ∘ A^u = X^u` in ´BIG. -/
theorem bbg_comp_iff {I J K : BFace} (C : BBig B J K) (A : BBig B I J) (X : BBig B I K) :
    (BBG B).Comp C A X ↔ (BIG S).Comp C.big A.big X.big :=
  Iff.rfl

/-! ## The wide reactive system -/

namespace BBig

/-- `|C ∘ A| = |C| ⊎ |A|`, for binding bigraphs. -/
theorem supp_comp_iff {I J K : BFace} {C : BBig B J K} {A : BBig B I J} {X : BBig B I K}
    (hX : (BBG B).Comp C A X) (v : Nat) :
    X.big.L.supp v = true ↔ C.big.L.supp v = true ∨ A.big.L.supp v = true := by
  obtain ⟨hd, e⟩ := hX
  rw [e]
  exact LiG.supp_comp_iff C.big.L A.big.L hd v

/-- **Translation commutes with composition**, for binding bigraphs. -/
theorem tr_comp (π : Perm) {I J K : BFace} {C : BBig B J K} {A : BBig B I J} {X : BBig B I K}
    (hX : (BBG B).Comp C A X) : (BBG B).Comp (C.tr π) (A.tr π) (X.tr π) := by
  obtain ⟨hd, e⟩ := hX
  refine ⟨LiG.disjoint_tr π hd, ?_⟩
  show X.big.tr π = (C.big.tr π).comp (A.big.tr π) (LiG.disjoint_tr π hd)
  rw [e]
  exact Big.tr_comp_eq π C.big A.big hd

/-- **The width of a composite**, for binding bigraphs. -/
theorem root_comp {I J K : BFace} {C : BBig B J K} {A : BBig B I J} {X : BBig B I K}
    (hX : (BBG B).Comp C A X) (s : Fin I.face.width) :
    X.big.P.root s = C.big.P.root (A.big.P.root s) := by
  obtain ⟨hd, e⟩ := hX
  rw [e]
  exact PlG.root_comp C.big.P A.big.P (Big.disjointP hd) s

/-- **Activity of a composite**, for binding bigraphs. -/
theorem activeAt_comp {I J K : BFace} {C : BBig B J K} {A : BBig B I J} {X : BBig B I K}
    (hX : (BBG B).Comp C A X) (s : Fin I.face.width) :
    X.big.P.ActiveAt s ↔ A.big.P.ActiveAt s ∧ C.big.P.ActiveAt (A.big.P.root s) := by
  obtain ⟨hd, e⟩ := hX
  rw [e]
  exact PlG.activeAt_comp C.big.P A.big.P (Big.disjointP hd) s

/-- `C ∘ A` is defined in ´BBG iff `C` and `A` share no node or edge. -/
theorem defined_iff {I J K : BFace} (C : BBig B J K) (A : BBig B I J) :
    (∃ X, (BBG B).Comp C A X) ↔ ∀ v, ¬ (C.big.L.supp v = true ∧ A.big.L.supp v = true) :=
  ⟨fun ⟨_, hd, _⟩ v ⟨hC, hA⟩ => hd v ⟨hA, hC⟩,
    fun h => ⟨BBig.comp C A (fun v ⟨hA, hC⟩ => h v ⟨hC, hA⟩), _, rfl⟩⟩

end BBig

/-- **Binding bigraphs as a wide reactive system** (TR-580 Prop 12.3), over
    ground rules `R` closed under translation: support, width and activity
    are those of the underlying pure bigraph, as in `BIGW`. -/
def BBGW (B : Bg.BindSig S) (R : {J : BFace} → BBig B BFace.origin J → BBig B BFace.origin J → Prop)
    (hR : ∀ {J : BFace} {r r' : BBig B BFace.origin J} (π σ : Perm), R r r' →
      R (r.tr π) (r'.tr σ)) : WRS.{0, 0} where
  Obj := BFace
  Hom := BBig B
  id := BBig.id
  Comp := fun C A X => ∃ h : A.big.L.Disjoint C.big.L, X.big = C.big.comp A.big h
  comp_fun := (BBG B).comp_fun
  id_left := (BBG B).id_left
  id_right := (BBG B).id_right
  assoc := (BBG B).assoc
  supp := fun A v => A.big.L.supp v
  supp_bound := fun A => ⟨A.big.L.bound, fun _ hv => A.big.L.lt_bound hv⟩
  defined_iff := fun C A => BBig.defined_iff C A
  supp_comp := fun hX v => BBig.supp_comp_iff hX v
  supp_id := fun _ _ => rfl
  tr := fun π A => A.tr π
  tr_comp := fun {_ _ _} π {_ _ _} hX => BBig.tr_comp π hX
  tr_fix := fun π A h => BBig.ext (Big.tr_fix_eq π A.big h)
  tr_mul := fun π σ A => BBig.ext (Big.tr_mul_eq π σ A.big)
  supp_tr := fun π A v => LiG.supp_tr π A.big.L v
  width := fun I => I.face.width
  wid := fun A => A.big.P.root
  wid_id := fun _ _ => PlG.root_eq (.here rfl)
  wid_comp := fun hX s => BBig.root_comp hX s
  wid_tr := fun π A s => PlG.root_tr π A.big.P s
  act := fun A => A.big.P.ActiveAt
  act_id := fun I s => PlG.activeAt_id I.face.width s
  act_comp := fun hX s => BBig.activeAt_comp hX s
  act_tr := fun π A s => PlG.activeAt_tr π A.big.P s
  origin := BFace.origin
  origin_width := rfl
  Rule := R
  rule_tr := hR

end Bigraph.Concrete

