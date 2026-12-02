/-
  locus — RELATIVE PUSHOUTS, BY CONSTRUCTION, and the congruence theorem.

  `Locus/RPO.lean` states Milner's definitions — bound, refinement, RPO,
  IPO, the derived transition system — and leaves two things OPEN: that
  enough RPOs exist, and that bisimilarity over the IPO-derived LTS is a
  congruence.  This file discharges both, for locus's context category and
  for an ARBITRARY rule set.

  THE CONSTRUCTION, AND WHY IT IS ONE.  A context here is a path into a
  term, written outermost-former first, and `after G K` nests `G` inside
  `K`, so the head constructor of `after G K` is `K`'s whenever `K` is not
  the hole.  Two contexts making the same term therefore agree on an outer
  prefix and then diverge, and the RPO is exactly the point of divergence.
  `ctx_factor` is that statement and it is proved by a double induction on
  the two contexts — forty-nine cases, of which thirty-five are impossible
  by constructor clash.  Nothing is assumed: `enough_rpos` builds the RPO.

  NO `DecidableEq`, NO `Classical.choice`.  Both would be the wrong tools.
  The side data on a former is never COMPARED; it is FORCED equal by the
  bound's own equation, through constructor injectivity of `BMor` — from
  `comp f₁ X = comp f₂ Y` one reads off `f₁ = f₂`.  The pins in
  `LocusGate/Axioms.lean` record that `propext` is the whole of it.

  THE SHARP CHARACTERISATION, which was not expected and is the reason the
  congruence proof is short.  `isIPO_iff_headDisjoint`:

      a bound is an IPO  ⟺  its two legs have different head formers
                            (or one of them is the hole)

  So minimality in this category is a one-symbol test.  Milner's IPO
  condition is a quantified statement about all refining bounds; here it
  collapses to the observation that a common outer former could be peeled
  off, and nothing else can be.

  WHAT THE HEAD CASES MEAN, in Milner's terms.  The hole cases are the
  redex sitting exactly at the agent.  `precomp` against `postcomp`, and
  `tensL` against `tensR`, are the redex and the agent at DISJOINT
  positions, and those bounds are minimal because there is nothing outside
  both of them to remove.  Equal heads are the redex and the agent on a
  common path, and then the shared former belongs in the mediator, not in
  the label.

  THE CONGRUENCE THEOREM.  `dbisim_cong`: bisimilarity over the derived
  LTS is preserved by every context.  This is Leifer and Milner, CONCUR
  2000, and it is NOT `Locus/LTS.lean`'s `bisim_cong`, whose labels are
  arbitrary contexts and whose congruence is therefore almost definitional.
  The argument is the one RPOs exist for: a transition of `plug K p` is
  factored by `bound_factors` into a MINIMAL transition of `p` at a smaller
  label plus a residual context `M`; the simulation is applied there; and
  the answer is replayed inside `M`.  That the replayed bound is again an
  IPO is `headDisjoint_transfer_hole` and `headDisjoint_transfer_ne`,
  which is where the characterisation above is spent.

  WHAT IS NOT HERE.  The derived LTS ignores ACTIVITY — a `DTrans` may
  put its redex inside a passive control, because `Bound` knows nothing
  about `ActiveC`.  `Locus/RPO.lean`'s `DStep` has the same gap and this
  file does not close it; an activity-respecting derived LTS is a
  different definition and would need the IPO analysis redone with the
  activity condition carried along.  Reaction is still a sub-relation of
  the derived LTS at the hole label (`reacts_dtrans`), which is the sanity
  check the definitions have to pass, but the converse fails for a passive
  control and is not claimed.
-/
import Locus.RPO
import Locus.Fragment

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

variable {C B : Type} {S : BSig C B} {a b : BTy C B}

/-! ## The head of a context

Composition rebuilds the outer context around the inner one, so the
outermost former of `after G K` is `K`'s — unless `K` is the hole.  That
one fact carries the whole construction. -/

/-- The outermost former of a context, as a tag: `0` for the hole. -/
def chead : {c d : BTy C B} → Ctx S a b c d → Nat
  | _, _, .hole         => 0
  | _, _, .precomp _ _  => 1
  | _, _, .postcomp _ _ => 2
  | _, _, .tensL _ _    => 3
  | _, _, .tensR _ _    => 4
  | _, _, .ctrl _ _     => 5
  | _, _, .cmap _       => 6

/-- **Nesting does not change the outer former.**  Everything in this file
    that says "the two legs cannot agree" is this lemma. -/
theorem chead_after {c d e f : BTy C B} (G : Ctx S a b c d) (K : Ctx S c d e f)
    (h : chead K ≠ 0) : chead (after G K) = chead K := by
  cases K with
  | hole => exact absurd rfl h
  | precomp _ _ => rfl
  | postcomp _ _ => rfl
  | tensL _ _ => rfl
  | tensR _ _ => rfl
  | ctrl _ _ => rfl
  | cmap _ => rfl

/-- **Nesting is injective in the inner context.**  Uniqueness of the
    mediator is nothing more than this. -/
theorem after_cancel {c d : BTy C B} {G G' : Ctx S a b c d} :
    ∀ {e f : BTy C B} (K : Ctx S c d e f), after G K = after G' K → G = G' := by
  intro e f K
  induction K with
  | hole => exact id
  | precomp _ _ ih => intro h; exact ih (by injection h)
  | postcomp _ _ ih => intro h; exact ih (by injection h)
  | tensL _ _ ih => intro h; exact ih (by injection h)
  | tensR _ _ ih => intro h; exact ih (by injection h)
  | ctrl _ _ ih => intro h; exact ih (by injection h)
  | cmap _ ih => intro h; exact ih (by injection h)

/-! ## The factorisation

The technical heart.  Two contexts that nest onto a common one, with the
inner pair sharing no head former, factor through each other — which is
the existence and the uniqueness of a mediator at once. -/

section Factor
variable {ι X x y p q : BTy C B}

/-- If both legs of a bound nest through one non-trivial context then they
    share its head former, and a head-disjoint pair cannot. -/
theorem head_absurd {PL : Ctx S ι X p q} {PD : Ctx S x y p q}
    (hd : chead PL = 0 ∨ chead PD = 0 ∨ chead PL ≠ chead PD)
    {p' q' : BTy C B} {P'L : Ctx S ι X p' q'} {P'D : Ctx S x y p' q'}
    {N' : Ctx S p' q' p q} (hn : chead N' ≠ 0)
    (hL : PL = after P'L N') (hD : PD = after P'D N') : False := by
  have e1 : chead PL = chead N' := by rw [hL, chead_after _ _ hn]
  have e2 : chead PD = chead N' := by rw [hD, chead_after _ _ hn]
  rcases hd with h | h | h
  · exact hn (by rw [← e1]; exact h)
  · exact hn (by rw [← e2]; exact h)
  · exact h (e1.trans e2.symm)

/-- **The longest common outer prefix, as a factorisation.**  Given a
    head-disjoint pair `(PL, PD)`, any other pair nesting onto the same two
    contexts factors through it: `N'` is an outer part of `M`, and the rest
    of `M` is the mediator.

    The induction is on `M` with a case on `N'`.  Of the forty-nine
    combinations, thirty-five are impossible by constructor clash, seven
    are `N' = hole` (nothing to peel), and the remaining seven peel one
    former off both and recurse — the equation between the two nestings
    forcing the former's side data equal, by injectivity, with no
    comparison of morphisms anywhere. -/
theorem ctx_factor (PL : Ctx S ι X p q) (PD : Ctx S x y p q)
    (hd : chead PL = 0 ∨ chead PD = 0 ∨ chead PL ≠ chead PD) :
    ∀ {d c : BTy C B} (M : Ctx S p q d c) {p' q' : BTy C B}
      (P'L : Ctx S ι X p' q') (P'D : Ctx S x y p' q') (N' : Ctx S p' q' d c),
      after PL M = after P'L N' → after PD M = after P'D N' →
      ∃ N : Ctx S p q p' q', after N N' = M ∧ after PL N = P'L ∧ after PD N = P'D := by
  intro d c M
  induction M with
  | hole =>
      intro p' q' P'L P'D N' hL hD
      cases N' with
      | hole => exact ⟨Ctx.hole, rfl, hL, hD⟩
      | precomp _ _  => exact absurd (head_absurd hd (by simp [chead]) hL hD) not_false
      | postcomp _ _ => exact absurd (head_absurd hd (by simp [chead]) hL hD) not_false
      | tensL _ _    => exact absurd (head_absurd hd (by simp [chead]) hL hD) not_false
      | tensR _ _    => exact absurd (head_absurd hd (by simp [chead]) hL hD) not_false
      | ctrl _ _     => exact absurd (head_absurd hd (by simp [chead]) hL hD) not_false
      | cmap _       => exact absurd (head_absurd hd (by simp [chead]) hL hD) not_false
  | precomp u M₀ ih =>
      intro p' q' P'L P'D N' hL hD
      cases N' with
      | hole => exact ⟨Ctx.precomp u M₀, rfl, hL, hD⟩
      | precomp u' N₀ =>
          injection hL with h1 _ _ h2 h3
          subst h1
          cases eq_of_heq h2
          have hDD : after PD M₀ = after P'D N₀ := by injection hD
          obtain ⟨N, hN1, hN2, hN3⟩ := ih P'L P'D N₀ (eq_of_heq h3) hDD
          exact ⟨N, by simp only [after, hN1], hN2, hN3⟩
      | postcomp _ _ => exact absurd hL (by intro hh; injection hh)
      | tensL _ _    => exact absurd hL (by intro hh; injection hh)
      | tensR _ _    => exact absurd hL (by intro hh; injection hh)
      | ctrl _ _     => exact absurd hL (by intro hh; injection hh)
      | cmap _       => exact absurd hL (by intro hh; injection hh)
  | postcomp u M₀ ih =>
      intro p' q' P'L P'D N' hL hD
      cases N' with
      | hole => exact ⟨Ctx.postcomp u M₀, rfl, hL, hD⟩
      | postcomp u' N₀ =>
          injection hL with _ h1 _ h2 h3
          subst h1
          cases eq_of_heq h2
          obtain ⟨N, hN1, hN2, hN3⟩ := ih P'L P'D N₀ (eq_of_heq h3) (by injection hD)
          exact ⟨N, by simp only [after, hN1], hN2, hN3⟩
      | precomp _ _ => exact absurd hL (by intro hh; injection hh)
      | tensL _ _   => exact absurd hL (by intro hh; injection hh)
      | tensR _ _   => exact absurd hL (by intro hh; injection hh)
      | ctrl _ _    => exact absurd hL (by intro hh; injection hh)
      | cmap _      => exact absurd hL (by intro hh; injection hh)
  | tensL u M₀ ih =>
      intro p' q' P'L P'D N' hL hD
      cases N' with
      | hole => exact ⟨Ctx.tensL u M₀, rfl, hL, hD⟩
      | tensL u' N₀ =>
          have hu : u = u' := by injection hL
          subst hu
          obtain ⟨N, hN1, hN2, hN3⟩ := ih P'L P'D N₀ (by injection hL) (by injection hD)
          exact ⟨N, by simp only [after, hN1], hN2, hN3⟩
      | precomp _ _  => exact absurd hL (by intro hh; injection hh)
      | postcomp _ _ => exact absurd hL (by intro hh; injection hh)
      | tensR _ _    => exact absurd hL (by intro hh; injection hh)
  | tensR u M₀ ih =>
      intro p' q' P'L P'D N' hL hD
      cases N' with
      | hole => exact ⟨Ctx.tensR u M₀, rfl, hL, hD⟩
      | tensR u' N₀ =>
          have hu : u = u' := by injection hL
          subst hu
          obtain ⟨N, hN1, hN2, hN3⟩ := ih P'L P'D N₀ (by injection hL) (by injection hD)
          exact ⟨N, by simp only [after, hN1], hN2, hN3⟩
      | precomp _ _  => exact absurd hL (by intro hh; injection hh)
      | postcomp _ _ => exact absurd hL (by intro hh; injection hh)
      | tensL _ _    => exact absurd hL (by intro hh; injection hh)
  | ctrl k M₀ ih =>
      intro p' q' P'L P'D N' hL hD
      cases N' with
      | hole => exact ⟨Ctx.ctrl k M₀, rfl, hL, hD⟩
      | ctrl _ N₀ =>
          obtain ⟨N, hN1, hN2, hN3⟩ := ih P'L P'D N₀ (by injection hL) (by injection hD)
          exact ⟨N, by simp only [after, hN1], hN2, hN3⟩
      | precomp _ _  => exact absurd hL (by intro hh; injection hh)
      | postcomp _ _ => exact absurd hL (by intro hh; injection hh)
  | cmap M₀ ih =>
      intro p' q' P'L P'D N' hL hD
      cases N' with
      | hole => exact ⟨Ctx.cmap M₀, rfl, hL, hD⟩
      | cmap N₀ =>
          obtain ⟨N, hN1, hN2, hN3⟩ := ih P'L P'D N₀ (by injection hL) (by injection hD)
          exact ⟨N, by simp only [after, hN1], hN2, hN3⟩
      | precomp _ _  => exact absurd hL (by intro hh; injection hh)
      | postcomp _ _ => exact absurd hL (by intro hh; injection hh)

end Factor

/-! ## Enough RPOs -/

section RPO
variable {ι X x y : BTy C B}

/-- A bound whose two legs share no outermost former.  Nothing can be
    peeled off it, which is what minimality means here. -/
def HeadDisjoint {t : BMor S ι X} {r : BMor S x y} (P : Bound t r) : Prop :=
  chead P.L = 0 ∨ chead P.D = 0 ∨ chead P.L ≠ chead P.D

/-- **A head-disjoint bound refining `Q` is an RPO for `Q`.**  Existence of
    the mediator is `ctx_factor`; uniqueness is `after_cancel`. -/
theorem isRPO_of_headDisjoint {t : BMor S ι X} {r : BMor S x y}
    {P Q : Bound t r} (hd : HeadDisjoint P) (ρ : Refines P Q) : IsRPO P Q ρ := by
  intro P' ρ'
  obtain ⟨N, hN1, hN2, hN3⟩ := ctx_factor P.L P.D hd ρ.M P'.L P'.D ρ'.M
    (ρ.hL.trans ρ'.hL.symm) (ρ.hD.trans ρ'.hD.symm)
  refine ⟨N, ⟨hN2, hN3, hN1⟩, ?_⟩
  intro N2 hm
  exact after_cancel ρ'.M (hm.2.2.trans hN1.symm)

/-- A head-disjoint bound is minimal on its own account. -/
theorem isIPO_of_headDisjoint {t : BMor S ι X} {r : BMor S x y}
    {Q : Bound t r} (hd : HeadDisjoint Q) : IsIPO Q :=
  isRPO_of_headDisjoint hd (Refines.id' Q)

/-- **Every bound factors through a head-disjoint one.**  The recursion is
    on the left leg: a shared former is peeled into the mediator, a clash
    of formers or a hole stops the recursion, and the equation of the bound
    is what forces the shared former's data to agree. -/
theorem bound_factors (t : BMor S ι X) (r : BMor S x y) :
    ∀ {d c : BTy C B} (L : Ctx S ι X d c) (D : Ctx S x y d c) (_ : plug L t = plug D r),
      ∃ (P : Bound t r) (M : Ctx S P.tdom P.tcod d c),
        HeadDisjoint P ∧ after P.L M = L ∧ after P.D M = D := by
  intro d c L
  induction L with
  | hole =>
      intro D eq
      exact ⟨⟨ι, X, Ctx.hole, D, eq⟩, Ctx.hole, Or.inl rfl, rfl, rfl⟩
  | precomp f L' ih =>
      intro D eq
      cases D with
      | precomp g D' =>
          injection eq with _ h1 _ h2 h3
          subst h1
          cases eq_of_heq h2
          obtain ⟨P, M₀, hdj, hML, hMD⟩ := ih D' (eq_of_heq h3)
          exact ⟨P, after M₀ (Ctx.precomp f Ctx.hole), hdj,
            by rw [← after_assoc3, hML]; rfl, by rw [← after_assoc3, hMD]; rfl⟩
      | _ => exact ⟨⟨_, _, _, _, eq⟩, Ctx.hole, by simp [HeadDisjoint, chead], rfl, rfl⟩
  | postcomp f L' ih =>
      intro D eq
      cases D with
      | postcomp g D' =>
          injection eq with _ h1 _ h2 h3
          subst h1
          cases eq_of_heq h3
          obtain ⟨P, M₀, hdj, hML, hMD⟩ := ih D' (eq_of_heq h2)
          exact ⟨P, after M₀ (Ctx.postcomp f Ctx.hole), hdj,
            by rw [← after_assoc3, hML]; rfl, by rw [← after_assoc3, hMD]; rfl⟩
      | _ => exact ⟨⟨_, _, _, _, eq⟩, Ctx.hole, by simp [HeadDisjoint, chead], rfl, rfl⟩
  | tensL f L' ih =>
      intro D eq
      cases D with
      | tensL g D' =>
          have hf : f = g := by injection eq
          subst hf
          obtain ⟨P, M₀, hdj, hML, hMD⟩ := ih D' (by injection eq)
          exact ⟨P, after M₀ (Ctx.tensL f Ctx.hole), hdj,
            by rw [← after_assoc3, hML]; rfl, by rw [← after_assoc3, hMD]; rfl⟩
      | _ => exact ⟨⟨_, _, _, _, eq⟩, Ctx.hole, by simp [HeadDisjoint, chead], rfl, rfl⟩
  | tensR f L' ih =>
      intro D eq
      cases D with
      | tensR g D' =>
          have hf : f = g := by injection eq
          subst hf
          obtain ⟨P, M₀, hdj, hML, hMD⟩ := ih D' (by injection eq)
          exact ⟨P, after M₀ (Ctx.tensR f Ctx.hole), hdj,
            by rw [← after_assoc3, hML]; rfl, by rw [← after_assoc3, hMD]; rfl⟩
      | _ => exact ⟨⟨_, _, _, _, eq⟩, Ctx.hole, by simp [HeadDisjoint, chead], rfl, rfl⟩
  | ctrl k L' ih =>
      intro D eq
      cases D with
      | ctrl _ D' =>
          obtain ⟨P, M₀, hdj, hML, hMD⟩ := ih D' (by injection eq)
          exact ⟨P, after M₀ (Ctx.ctrl k Ctx.hole), hdj,
            by rw [← after_assoc3, hML]; rfl, by rw [← after_assoc3, hMD]; rfl⟩
      | _ => exact ⟨⟨_, _, _, _, eq⟩, Ctx.hole, by simp [HeadDisjoint, chead], rfl, rfl⟩
  | cmap L' ih =>
      intro D eq
      cases D with
      | cmap D' =>
          obtain ⟨P, M₀, hdj, hML, hMD⟩ := ih D' (by injection eq)
          exact ⟨P, after M₀ (Ctx.cmap Ctx.hole), hdj,
            by rw [← after_assoc3, hML]; rfl, by rw [← after_assoc3, hMD]; rfl⟩
      | _ => exact ⟨⟨_, _, _, _, eq⟩, Ctx.hole, by simp [HeadDisjoint, chead], rfl, rfl⟩

/-- **ENOUGH RPOs.**  Every bound in locus's context category has a
    relative pushout, and the proof BUILDS it: no hypothesis, no choice, no
    decidable equality.  This is the condition Leifer and Milner's theory
    asks a reactive system for, and `Locus/RPO.lean` left open. -/
theorem enough_rpos {t : BMor S ι X} {r : BMor S x y} (Q : Bound t r) :
    ∃ (P : Bound t r) (ρ : Refines P Q), IsRPO P Q ρ := by
  obtain ⟨P, M, hdj, hML, hMD⟩ := bound_factors t r Q.L Q.D Q.eq
  exact ⟨P, ⟨M, hML, hMD⟩, isRPO_of_headDisjoint hdj _⟩

/-- The converse of `isIPO_of_headDisjoint`: a minimal bound has nothing
    to peel, so its legs differ at the head. -/
theorem headDisjoint_of_isIPO {t : BMor S ι X} {r : BMor S x y}
    {Q : Bound t r} (h : IsIPO Q) : HeadDisjoint Q := by
  obtain ⟨qd, qc, QL, QD, qeq⟩ := Q
  obtain ⟨P, M, hdj, hML, hMD⟩ := bound_factors t r QL QD qeq
  obtain ⟨pd, pc, PL, PD, peq⟩ := P
  obtain ⟨_, hm, -⟩ := h ⟨pd, pc, PL, PD, peq⟩ ⟨M, hML, hMD⟩
  cases M with
  | hole =>
      have e1 : PL = QL := hML
      have e2 : PD = QD := hMD
      simp only [HeadDisjoint] at hdj ⊢
      rw [← e1, ← e2]; exact hdj
  | precomp _ _  => exact absurd hm.2.2 (by intro hh; injection hh)
  | postcomp _ _ => exact absurd hm.2.2 (by intro hh; injection hh)
  | tensL _ _    => exact absurd hm.2.2 (by intro hh; injection hh)
  | tensR _ _    => exact absurd hm.2.2 (by intro hh; injection hh)
  | ctrl _ _     => exact absurd hm.2.2 (by intro hh; injection hh)
  | cmap _       => exact absurd hm.2.2 (by intro hh; injection hh)

/-- **MINIMALITY IS A ONE-SYMBOL TEST.**  A bound is an idem pushout
    exactly when its two legs begin with different formers, or one of them
    is the empty context.  Milner's condition is a quantification over all
    refining bounds; in this category it is a look at two head
    constructors. -/
theorem isIPO_iff_headDisjoint {t : BMor S ι X} {r : BMor S x y} {Q : Bound t r} :
    IsIPO Q ↔ HeadDisjoint Q :=
  ⟨headDisjoint_of_isIPO, isIPO_of_headDisjoint⟩

/-! ### The characterisation has teeth

`IsIPO` is a real restriction and not a property every bound happens to
have: a bound whose legs agree at the head is NOT an idem pushout, and
here is one, kernel-checked. -/

/-- **A bound with a shared outer former is not minimal.**  Both legs
    begin `precomp f`, so `f` can be peeled off into the mediator, and the
    bound is not an IPO.  Without this the congruence theorem would be
    about a vacuous condition. -/
theorem shared_head_not_isIPO {t : BMor S ι X} (u : BMor S x ι) :
    ¬ IsIPO (⟨x, X, Ctx.precomp u Ctx.hole, Ctx.precomp u Ctx.hole, rfl⟩ :
      Bound t t) := by
  intro h
  have := headDisjoint_of_isIPO h
  simp only [HeadDisjoint, chead] at this
  simp at this

end RPO

/-! ## Transferring minimality

Two arithmetic lemmas about `chead`, and they are the only content in the
congruence proof that is not bookkeeping: they say that when a transition
of `plug K p` is factored and replayed, the replayed bound is minimal
again.  The residual context `M` decides which argument applies. -/

section Transfer
variable {ι X : BTy C B}

/-- `M` is the empty context: the label did not move, so minimality of the
    inner bound transfers directly. -/
theorem headDisjoint_transfer_hole {e f su sv d c : BTy C B}
    {L : Ctx S ι X d c} {L₀ : Ctx S e f d c} {D₁ : Ctx S su sv d c} {K : Ctx S e f ι X}
    (hL : chead L ≠ 0)
    (hL0D1 : chead L₀ = 0 ∨ chead D₁ = 0 ∨ chead L₀ ≠ chead D₁)
    (hML : L₀ = after K L) :
    chead L = 0 ∨ chead D₁ = 0 ∨ chead L ≠ chead D₁ := by
  have e1 : chead L₀ = chead L := by rw [hML, chead_after K L hL]
  rcases hL0D1 with h | h | h
  · exact absurd (e1.symm.trans h) hL
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (fun hh => h (e1.trans hh)))

/-- `M` is not empty: then it supplies the head of both the old and the new
    right leg, and minimality of the OUTER bound is what transfers. -/
theorem headDisjoint_transfer_ne {ru rv su sv pd pc d c : BTy C B}
    {L : Ctx S ι X d c} {D : Ctx S ru rv d c} {D₀ : Ctx S ru rv pd pc}
    {D₁ : Ctx S su sv pd pc} {M : Ctx S pd pc d c}
    (hL : chead L ≠ 0) (hM : chead M ≠ 0)
    (hLD : chead L = 0 ∨ chead D = 0 ∨ chead L ≠ chead D)
    (hMD : after D₀ M = D) :
    chead L = 0 ∨ chead (after D₁ M) = 0 ∨ chead L ≠ chead (after D₁ M) := by
  have e2 : chead (after D₁ M) = chead M := chead_after D₁ M hM
  have e3 : chead D = chead M := by rw [← hMD, chead_after D₀ M hM]
  rcases hLD with h | h | h
  · exact absurd h hL
  · exact absurd (e3.symm.trans h) hM
  · exact Or.inr (Or.inr (fun hh => h (hh.trans (e2.trans e3.symm))))

end Transfer

/-! ## The IPO-derived transition system, and its bisimilarity

The labels are the MINIMAL contexts in which a redex appears, so the
transition system is far coarser than `Locus/LTS.lean`'s, whose labels are
all contexts.  That is the whole point of the construction, and the price
is that congruence is now a theorem. -/

/-- `t --L--> t'`: in the minimal context `L` a rule fires, and `t'` is
    what the same decomposition leaves behind.  Minimality is `IsIPO`, so
    a label can carry no more of the surroundings than the redex needs. -/
def DTrans (R : RuleSet S) {ι X : BTy C B} (t : BMor S ι X) {d c : BTy C B}
    (L : Ctx S ι X d c) (t' : BMor S d c) : Prop :=
  ∃ (u v : BTy C B) (red rea : BMor S u v) (D : Ctx S u v d c)
    (hb : plug L t = plug D red),
      R.Rule red rea ∧ IsIPO (⟨d, c, L, D, hb⟩ : Bound t red) ∧ t' = plug D rea

/-- **Reaction is a derived transition at the empty label.**  The sanity
    check the definitions have to pass: cutting the labels down to the
    minimal ones does not lose the silent steps.  The converse is FALSE
    for a passive control, because a `Bound` does not know about
    activity. -/
theorem reacts_dtrans {R : RuleSet S} {act : C → Prop} {ι X : BTy C B}
    {t t' : BMor S ι X} (hr : Reacts R act t t') : DTrans R t Ctx.hole t' := by
  obtain ⟨u, v, K, red, rea, _, hrule, ht, rfl⟩ := (reacts_iff_context R act t t').mp hr
  exact ⟨u, v, red, rea, K, ht, hrule, hole_bound_isIPO K ht, rfl⟩

/-- The converse of a relation. -/
def BRel.op (Rel : BRel S) : BRel S := fun x y p q => Rel x y q p

/-- `Rel` simulates: every derived transition of the left term is matched
    by one of the right AT THE SAME LABEL, landing in `Rel` again. -/
def DSimulates (R : RuleSet S) (Rel : BRel S) : Prop :=
  ∀ (ι X : BTy C B) (t u : BMor S ι X), Rel ι X t u →
    ∀ (d c : BTy C B) (L : Ctx S ι X d c) (t' : BMor S d c), DTrans R t L t' →
      ∃ u' : BMor S d c, DTrans R u L u' ∧ Rel d c t' u'

/-- A bisimulation for the derived LTS: it and its converse both
    simulate. -/
def IsDBisim (R : RuleSet S) (Rel : BRel S) : Prop :=
  DSimulates R Rel ∧ DSimulates R (BRel.op Rel)

/-- **Bisimilarity over the IPO-derived LTS.**  Leifer and Milner's
    equivalence — not `Locus/LTS.lean`'s `Bisim`, whose labels are
    arbitrary contexts. -/
def DBisim (R : RuleSet S) {ι X : BTy C B} (t u : BMor S ι X) : Prop :=
  ∃ Rel : BRel S, IsDBisim R Rel ∧ Rel ι X t u

section Bisim
variable {R : RuleSet S}

theorem DSimulates.transport {Rel Rel' : BRel S}
    (hi : ∀ (d c : BTy C B) (p q : BMor S d c), Rel d c p q ↔ Rel' d c p q)
    (h : DSimulates R Rel) : DSimulates R Rel' := by
  intro ι X t u hr d c L t' htr
  obtain ⟨u', h1, h2⟩ := h ι X t u ((hi _ _ _ _).mpr hr) d c L t' htr
  exact ⟨u', h1, (hi _ _ _ _).mp h2⟩

theorem dbisim_refl {ι X : BTy C B} (t : BMor S ι X) : DBisim R t t := by
  refine ⟨fun _ _ p q => p = q, ⟨?_, ?_⟩, rfl⟩ <;>
    · rintro _ _ p q rfl d c L p' htr
      exact ⟨p', htr, rfl⟩

theorem dbisim_symm {ι X : BTy C B} {t u : BMor S ι X} (h : DBisim R t u) :
    DBisim R u t := by
  obtain ⟨Rel, ⟨hf, hb⟩, hr⟩ := h
  exact ⟨BRel.op Rel, ⟨hb, DSimulates.transport (fun _ _ _ _ => Iff.rfl) hf⟩, hr⟩

theorem dbisim_trans {ι X : BTy C B} {t u v : BMor S ι X}
    (h1 : DBisim R t u) (h2 : DBisim R u v) : DBisim R t v := by
  obtain ⟨Rel1, ⟨f1, b1⟩, r1⟩ := h1
  obtain ⟨Rel2, ⟨f2, b2⟩, r2⟩ := h2
  refine ⟨fun x y p q => ∃ w, Rel1 x y p w ∧ Rel2 x y w q, ⟨?_, ?_⟩, u, r1, r2⟩
  · rintro ι X p q ⟨w, hw1, hw2⟩ d c L p' htr
    obtain ⟨w', hw', hr1⟩ := f1 ι X p w hw1 d c L p' htr
    obtain ⟨q', hq', hr2⟩ := f2 ι X w q hw2 d c L w' hw'
    exact ⟨q', hq', w', hr1, hr2⟩
  · rintro ι X p q ⟨w, hw1, hw2⟩ d c L p' htr
    obtain ⟨w', hw', hr2⟩ := b2 ι X p w hw2 d c L p' htr
    obtain ⟨q', hq', hr1⟩ := b1 ι X w q hw1 d c L w' hw'
    exact ⟨q', hq', w', hr1, hr2⟩

/-! ## The congruence theorem -/

/-- The closure of a relation under contexts. -/
def ctxClosure (Rel : BRel S) : BRel S :=
  fun d c p q => ∃ (e f : BTy C B) (K : Ctx S e f d c) (p₀ q₀ : BMor S e f),
    Rel e f p₀ q₀ ∧ p = plug K p₀ ∧ q = plug K q₀

theorem ctxClosure_op (Rel : BRel S) (d c : BTy C B) (p q : BMor S d c) :
    ctxClosure (BRel.op Rel) d c p q ↔ BRel.op (ctxClosure Rel) d c p q := by
  constructor
  · rintro ⟨e, f, K, p₀, q₀, hr, rfl, rfl⟩; exact ⟨e, f, K, q₀, p₀, hr, rfl, rfl⟩
  · rintro ⟨e, f, K, p₀, q₀, hr, rfl, rfl⟩; exact ⟨e, f, K, q₀, p₀, hr, rfl, rfl⟩

/-- **The context closure of a simulation is a simulation**, and this is
    the whole of Leifer and Milner's argument.

    A transition of `plug K p₀` decomposes its redex against the composite
    context `after K L`.  `bound_factors` splits that bound into a MINIMAL
    one for `p₀` — a genuine transition of `p₀`, at a smaller label — and a
    residual context `M`.  The simulation is applied there, and its answer
    is replayed inside `M`.  The only thing that has to be checked is that
    the replayed bound is minimal again, and that is the two `chead`
    lemmas: if `M` is empty the inner bound's minimality transfers, and if
    it is not, `M` supplies the head of both right legs and the OUTER
    bound's minimality does. -/
theorem ctxClosure_sim {Rel : BRel S} (h : DSimulates R Rel) :
    DSimulates R (ctxClosure Rel) := by
  rintro ι X p q ⟨e, f, K, p₀, q₀, hrel, rfl, rfl⟩ d c L p' htr
  obtain ⟨ru, rv, red, rea, D, hb, hrule, hipo, rfl⟩ := htr
  have hb' : plug (after K L) p₀ = plug D red := (plug_after K L p₀).trans hb
  obtain ⟨P, M, hdj, hML, hMD⟩ := bound_factors p₀ red (after K L) D hb'
  obtain ⟨pd, pc, L₀, D₀, e₀⟩ := P
  obtain ⟨q', hq'tr, hq'rel⟩ :=
    h e f p₀ q₀ hrel pd pc L₀ (plug D₀ rea)
      ⟨ru, rv, red, rea, D₀, e₀, hrule, isIPO_of_headDisjoint hdj, rfl⟩
  obtain ⟨su, sv, s, s', D₁, h₁, hsrule, hsipo, rfl⟩ := hq'tr
  have hb2 : plug L (plug K q₀) = plug (after D₁ M) s := by
    rw [← plug_after K L q₀, ← hML, plug_after L₀ M q₀, h₁, ← plug_after D₁ M s]
  have hLD : chead L = 0 ∨ chead D = 0 ∨ chead L ≠ chead D := headDisjoint_of_isIPO hipo
  have hL0D1 : chead L₀ = 0 ∨ chead D₁ = 0 ∨ chead L₀ ≠ chead D₁ :=
    headDisjoint_of_isIPO hsipo
  have hnew : HeadDisjoint (⟨d, c, L, after D₁ M, hb2⟩ : Bound (plug K q₀) s) := by
    show chead L = 0 ∨ chead (after D₁ M) = 0 ∨ chead L ≠ chead (after D₁ M)
    by_cases hL : chead L = 0
    · exact Or.inl hL
    cases M with
    | hole =>
        have hML' : L₀ = after K L := hML
        exact headDisjoint_transfer_hole hL hL0D1 hML'
    | precomp _ _  => exact headDisjoint_transfer_ne hL (by simp [chead]) hLD hMD
    | postcomp _ _ => exact headDisjoint_transfer_ne hL (by simp [chead]) hLD hMD
    | tensL _ _    => exact headDisjoint_transfer_ne hL (by simp [chead]) hLD hMD
    | tensR _ _    => exact headDisjoint_transfer_ne hL (by simp [chead]) hLD hMD
    | ctrl _ _     => exact headDisjoint_transfer_ne hL (by simp [chead]) hLD hMD
    | cmap _       => exact headDisjoint_transfer_ne hL (by simp [chead]) hLD hMD
  refine ⟨plug (after D₁ M) s', ⟨su, sv, s, s', after D₁ M, hb2, hsrule,
    isIPO_of_headDisjoint hnew, rfl⟩, ?_⟩
  refine ⟨pd, pc, M, plug D₀ rea, plug D₁ s', hq'rel, ?_, ?_⟩
  · rw [← hMD, plug_after D₀ M rea]
  · rw [plug_after D₁ M s']

/-- **BISIMILARITY OVER THE DERIVED LTS IS A CONGRUENCE.**  Leifer and
    Milner, CONCUR 2000, for locus: bisimilar terms stay bisimilar in every
    context, with the labels cut down to the minimal ones.

    `Locus/LTS.lean`'s `bisim_cong` is the easy half of this — there every
    context is a label, so congruence is `plug_after` and the equivalence
    is too fine to be worth having.  Here the label set is the IPOs, and
    congruence costs the whole RPO construction. -/
theorem dbisim_cong {ι X : BTy C B} {t u : BMor S ι X}
    {d c : BTy C B} (G : Ctx S ι X d c) (h : DBisim R t u) :
    DBisim R (plug G t) (plug G u) := by
  obtain ⟨Rel, ⟨hf, hb⟩, hr⟩ := h
  refine ⟨ctxClosure Rel, ⟨ctxClosure_sim hf, ?_⟩, ι, X, G, t, u, hr, rfl, rfl⟩
  exact DSimulates.transport (ctxClosure_op Rel) (ctxClosure_sim hb)

end Bisim

/-! ## A derived transition that reaction cannot see

Worth exhibiting, because it is the difference between the two transition
systems.  `id` is a normal form of the ◯-free fragment — nothing reduces
it — and yet it has a derived transition: put it in the context `− ; g`
and `idL` fires.  The label records exactly that much of the surroundings
and no more, which is what an IPO label is for. -/

namespace L

/-- **An irreducible term with a transition.**  `id a` does not react, and
    `id a --(− ; g)--> g` is a transition of the derived LTS: the label is
    the minimal context that makes a rule apply. -/
theorem id_dtrans {a bb : BTy String Unit} (g : BMor lSig a bb) :
    DTrans pureRules (BMor.id a) (Ctx.postcomp g Ctx.hole) g :=
  ⟨a, bb, .comp (.id a) g, g, Ctx.hole, rfl, step_to_rule (.idL g),
    isIPO_of_headDisjoint (Or.inr (Or.inl rfl)), rfl⟩

/-- And it is genuinely more than reaction, since `id a` is a normal
    form. -/
theorem id_dtrans_not_reaction {act : String → Prop} (a : BTy String Unit) :
    NormalForm pureRules act (BMor.id a : BMor lSig a a) :=
  id_normal a

/-! ### And the bisimilarity is not the everything-relation

A congruence theorem about a relation that holds of every pair would be
worth nothing.  `id a` and `id a ; id a` are NOT bisimilar over the
derived LTS, and the witness is the empty label: the second has a
transition there and the first has none. -/

/-- **`id a` has no transition at the empty label.**  The empty label adds
    no surroundings, so a transition there would need a redex inside `id a`
    itself, and `id a` is a leaf that no rule matches. -/
theorem no_hole_dtrans {a : BTy String Unit} {t' : BMor lSig a a} :
    ¬ DTrans pureRules (BMor.id a) Ctx.hole t' := by
  rintro ⟨u, v, red, rea, D, hb, hrule, -, rfl⟩
  cases D with
  | hole =>
      have hb' : BMor.id a = red := hb
      subst hb'
      cases pure_rule_iff.mp hrule
  | precomp _ _  => exact absurd hb (by intro hh; injection hh)
  | postcomp _ _ => exact absurd hb (by intro hh; injection hh)
  | tensL _ _    => exact absurd hb (by intro hh; injection hh)
  | tensR _ _    => exact absurd hb (by intro hh; injection hh)
  | ctrl _ _     => exact absurd hb (by intro hh; injection hh)
  | cmap _       => exact absurd hb (by intro hh; injection hh)

/-- **Two terms the derived bisimilarity separates.**  So `DBisim` is a
    proper relation and `dbisim_cong` is not a theorem about the total
    one. -/
theorem id_not_dbisim_idid (a : BTy String Unit) :
    ¬ DBisim pureRules (BMor.id a : BMor lSig a a) (.comp (.id a) (.id a)) := by
  rintro ⟨Rel, ⟨-, hb⟩, hr⟩
  obtain ⟨t', ht', -⟩ :=
    hb a a (BMor.comp (BMor.id a) (BMor.id a)) (BMor.id a) hr a a Ctx.hole (BMor.id a)
      (reacts_dtrans (act := fun _ => True) (.rule (step_to_rule (.idL (BMor.id a)))))
  exact no_hole_dtrans ht'

end L

end Locus
