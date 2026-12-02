/-
  **Right cancellation of ground bigraphs** in ´BIG_h, and the trivial IPO
  it gives (TR-580 Prop 9.8, the containment pushout, for an epi redex).

  A ground bigraph `r : ε → J` cancels on the right — `f ∘ r = g ∘ r`
  forces `f = g` — as soon as every root of `J` has a node of `r` directly
  in it and every outer name of `J` is linked by a port of `r`: then `r`
  shows every site and every inner name of the context `f`, and `f` has
  the nodes, edges and links of the composite outside `r`.  This is the
  usual "an epi redex": for a hard ground `r` the first condition is its
  hardness, the second its having no idle names.  With it, a reaction
  `D ∘ r ⟶ D ∘ r'` is a transition labelled by the identity
  (`PreCat.ipo_id_of_rcancel`, `Example6.lean`).
-/
import Bigraph.Concrete.Hard
import Bigraph.Concrete.Example6

set_option autoImplicit false

namespace Bigraph.Concrete

variable {Ctrl : Type} {S : Sig Ctrl}

/-- **A ground bigraph whose roots each hold a node and whose names are each
    linked by a port is right-cancellable** in ´BIG_h. -/
theorem rcancel_ground {J : Face} (r : BigH S Face.origin J)
    (hroot : ∀ j : Fin J.width, ∃ v, r.big.P.ctrl v ≠ none ∧ r.big.P.prnt (.inr v) = .inr j)
    (hname : ∀ y, J.names.mem y = true → ∃ v i, r.big.L.link (.port v i) = some (.name y))
    {K : Face} (f g : BigH S J K) (x : BigH S Face.origin K)
    (hf : (BIGH S).Comp f r x) (hg : (BIGH S).Comp g r x) : f = g := by
  obtain ⟨hdf, ef⟩ := hf
  obtain ⟨hdg, eg⟩ := hg
  have heq : f.big.comp r.big hdf = g.big.comp r.big hdg := ef.symm.trans eg
  have hP : (f.big.comp r.big hdf).P = (g.big.comp r.big hdg).P := congrArg Big.P heq
  have hL : (f.big.comp r.big hdf).L = (g.big.comp r.big hdg).L := congrArg Big.L heq
  -- off the nodes of `r`, the contexts agree; on them, both have none
  have nodeR : ∀ v, r.big.P.ctrl v ≠ none → f.big.P.ctrl v = none ∧ g.big.P.ctrl v = none := by
    intro v hv
    have hrs : r.big.L.supp v = true := r.big.L.supp_of_node (r.big.node_L hv)
    refine ⟨?_, ?_⟩
    · cases h : f.big.P.ctrl v with
      | none => rfl
      | some c =>
          exact absurd ⟨hrs, f.big.L.supp_of_node (f.big.node_L (by rw [h]; exact fun e => nomatch e))⟩
            (hdf v)
    · cases h : g.big.P.ctrl v with
      | none => rfl
      | some c =>
          exact absurd ⟨hrs, g.big.L.supp_of_node (g.big.node_L (by rw [h]; exact fun e => nomatch e))⟩
            (hdg v)
  have hc : f.big.P.ctrl = g.big.P.ctrl := by
    funext v
    cases hr : r.big.P.ctrl v with
    | some c =>
        have := nodeR v (by rw [hr]; exact fun e => nomatch e)
        rw [this.1, this.2]
    | none =>
        have := congrArg (fun P => PlG.ctrl P v) hP
        change PlG.compCtrl f.big.P r.big.P v = PlG.compCtrl g.big.P r.big.P v at this
        rwa [PlG.compCtrl_of_none _ _ hr, PlG.compCtrl_of_none _ _ hr] at this
  have hp : f.big.P.prnt = g.big.P.prnt := by
    funext w
    cases w with
    | inl s =>
        obtain ⟨v, hv, hpv⟩ := hroot s
        obtain ⟨c, hcv⟩ : ∃ c, r.big.P.ctrl v = some c := by
          cases h : r.big.P.ctrl v with
          | none => exact absurd h hv
          | some c => exact ⟨c, rfl⟩
        have := congrArg (fun P => PlG.prnt P (.inr v)) hP
        change PlG.compPrnt f.big.P r.big.P (.inr v) = PlG.compPrnt g.big.P r.big.P (.inr v) at this
        rw [PlG.compPrnt_of_some _ _ hcv, PlG.compPrnt_of_some _ _ hcv, hpv] at this
        exact this
    | inr v =>
        cases hr : r.big.P.ctrl v with
        | some c =>
            have := nodeR v (by rw [hr]; exact fun e => nomatch e)
            rw [f.big.P.junk v this.1, g.big.P.junk v this.2]
        | none =>
            have := congrArg (fun P => PlG.prnt P (.inr v)) hP
            change PlG.compPrnt f.big.P r.big.P (.inr v) = PlG.compPrnt g.big.P r.big.P (.inr v)
              at this
            rwa [PlG.compPrnt_of_none _ _ hr, PlG.compPrnt_of_none _ _ hr] at this
  have hcL : f.big.L.ctrl = g.big.L.ctrl := by rw [← f.big.ctrl_eq, ← g.big.ctrl_eq, hc]
  have he : f.big.L.edge = g.big.L.edge := by
    funext e
    have := congrArg (fun L => LiG.edge L e) hL
    change (r.big.L.edge e || f.big.L.edge e) = (r.big.L.edge e || g.big.L.edge e) at this
    cases hre : r.big.L.edge e with
    | false => rw [hre] at this; exact this
    | true =>
        have hrs : r.big.L.supp e = true := r.big.L.supp_of_edge hre
        cases h1 : f.big.L.edge e with
        | true => exact absurd ⟨hrs, f.big.L.supp_of_edge h1⟩ (hdf e)
        | false =>
            cases h2 : g.big.L.edge e with
            | true => exact absurd ⟨hrs, g.big.L.supp_of_edge h2⟩ (hdg e)
            | false => rfl
  have hl : f.big.L.link = g.big.L.link := by
    funext p
    cases p with
    | name y =>
        cases hy : J.names.mem y with
        | false => rw [f.big.L.link_name_none hy, g.big.L.link_name_none hy]
        | true =>
            obtain ⟨v, i, hvi⟩ := hname y hy
            obtain ⟨c, hcv⟩ : ∃ c, r.big.L.ctrl v = some c := by
              cases h : r.big.L.ctrl v with
              | none => rw [r.big.L.link_port_none h i] at hvi; exact nomatch hvi
              | some c => exact ⟨c, rfl⟩
            have := congrArg (fun L => LiG.link L (.port v i)) hL
            change LiG.compLink f.big.L r.big.L (.port v i) = LiG.compLink g.big.L r.big.L (.port v i)
              at this
            rw [LiG.compLink_port_of_some _ _ hcv i, LiG.compLink_port_of_some _ _ hcv i, hvi] at this
            exact this
    | port v i =>
        cases hr : r.big.L.ctrl v with
        | some c =>
            have := nodeR v (by rw [r.big.ctrl_eq, hr]; exact fun e => nomatch e)
            rw [f.big.L.link_port_none (by rw [← f.big.ctrl_eq]; exact this.1) i,
              g.big.L.link_port_none (by rw [← g.big.ctrl_eq]; exact this.2) i]
        | none =>
            have := congrArg (fun L => LiG.link L (.port v i)) hL
            change LiG.compLink f.big.L r.big.L (.port v i) = LiG.compLink g.big.L r.big.L (.port v i)
              at this
            rwa [LiG.compLink_port_of_none _ _ hr i, LiG.compLink_port_of_none _ _ hr i] at this
  exact BigH.ext (Big.ext (PlG.ext hc hp) (LiG.ext hcL he hl))

end Bigraph.Concrete

