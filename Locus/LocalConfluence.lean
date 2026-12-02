/-
  locus — LOCAL CONFLUENCE of the full rule set, `◯` and all.

  `Locus/Confluence.lean` reduced confluence of locus to local confluence,
  and `Locus/Terminate.lean` discharged the termination side.  This file
  attacks what is left.  Its state is recorded honestly at the bottom.

  THE SHAPE OF THE PROOF.  Given two reactions out of the same term,
  induct on the first and case on the second.  Three kinds of pair:

    congruence / congruence at the SAME position   — the induction
                 hypothesis, lifted back through the former;
    congruence / congruence at INDEPENDENT positions — `comp_indep`,
                 `tens_indep`, already proved;
    anything involving a RULE at the root — the critical pairs, which is
                 the whole of the difficulty.

  So the first thing needed is that joinability survives every congruence
  former, and the second is enough inversion to say what a redex can look
  like.  Both are below.
-/
import Locus.Confluence

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

variable {C B : Type} {S : BSig C B} {R : RuleSet S} {act : C → Prop}

/-! ## Enough inversion to see a redex

Every rule's redex is a composite or a `◯`-map, so a term whose head is
neither admits no reaction at all.  That one fact kills most of the case
analysis below, because the parameters of the rules that have them are
leaves in every case that matters. -/

inductive Head where
  | comp | tens | cmapH | ctrlH | leaf
deriving DecidableEq, Repr

def head : {a b : BTy C B} → BMor S a b → Head
  | _, _, .comp _ _  => .comp
  | _, _, .tens _ _  => .tens
  | _, _, .cmap _    => .cmapH
  | _, _, .cmapC _ _ => .ctrlH
  | _, _, _          => .leaf

/-- `head` cannot separate `η` from `id`, and the two modal rules that
    matter turn on exactly that distinction, so two finer tests. -/
def isId : {a b : BTy C B} → BMor S a b → Bool
  | _, _, .id _ => true
  | _, _, _     => false

def isEta : {a b : BTy C B} → BMor S a b → Bool
  | _, _, .eta _ => true
  | _, _, _      => false

def sndIsEta : {a b : BTy C B} → BMor S a b → Bool
  | _, _, .comp _ v => isEta v
  | _, _, _         => false

namespace L

variable {act : String → Prop}

theorem data_redex_head {a b : BTy String Unit} {f g : BMor lSig a b}
    (h : (ruleSetOf lPRules).Rule f g) : head f = Head.comp := by
  obtain ⟨i, hf⟩ := h
  cases i <;> cases hf <;> subst_vars <;> rfl

theorem admin_redex_head {a b : BTy String Unit} {f g : BMor lSig a b}
    (h : (adminRules lSig).Rule f g) : head f = Head.comp := by
  cases h <;> rfl

theorem monad_redex_head {a b : BTy String Unit} {f g : BMor lSig a b}
    (h : (monadRules lSig).Rule f g) : head f = Head.comp ∨ head f = Head.cmapH := by
  cases h
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Leaves are normal.**  Every rule's redex is a composite or a
    `◯`-map, and every congruence case of `Reacts` needs one of the four
    formers, so nothing whose head is a leaf reduces at all. -/
theorem reacts_head_ne_leaf {a b : BTy String Unit} {f g : BMor lSig a b}
    (h : Reacts lRuleSet act f g) : head f ≠ Head.leaf := by
  cases h with
  | rule hr =>
      rcases hr with hr | hr | hr
      · rw [data_redex_head hr]; exact fun hh => by cases hh
      · rcases monad_redex_head hr with hh | hh <;> rw [hh] <;> exact fun x => by cases x
      · rw [admin_redex_head hr]; exact fun hh => by cases hh
  | compL _ _ => exact fun hh => by cases hh
  | compR _ _ => exact fun hh => by cases hh
  | tensL _ _ => exact fun hh => by cases hh
  | tensR _ _ => exact fun hh => by cases hh
  | cmap _ => exact fun hh => by cases hh
  | ctrl _ _ _ => exact fun hh => by cases hh

/-- In particular the identity is normal, which is what the two
    administrative rules need: their parameters cannot move. -/
theorem l_id_normal {a : BTy String Unit} {g : BMor lSig a a}
    (h : Reacts lRuleSet act (BMor.id a) g) : False :=
  reacts_head_ne_leaf h rfl

/-! ## The root critical pairs: there are none

Stronger than joinable — if two rules apply at the ROOT of the same term
they give the **same** reduct.  All eighty-one pairs, the five modal rules
included.

The hand analysis predicted one root overlap, `idL`/`idR` on `id ; id`,
with both giving `id`.  That is the pair `rfl` closes in `admin_root`; the
prediction was right, and every other pair is vacuous. -/

theorem monad_root {a b : BTy String Unit} {f g₁ g₂ : BMor lSig a b}
    (h1 : (monadRules lSig).Rule f g₁) (h2 : (monadRules lSig).Rule f g₂) : g₁ = g₂ := by
  cases h1 <;> cases h2 <;> rfl

theorem admin_root {a b : BTy String Unit} {f g₁ g₂ : BMor lSig a b}
    (h1 : (adminRules lSig).Rule f g₁) (h2 : (adminRules lSig).Rule f g₂) : g₁ = g₂ := by
  cases h1 <;> cases h2 <;> rfl

theorem monad_admin_root {a b : BTy String Unit} {f g₁ g₂ : BMor lSig a b}
    (h1 : (monadRules lSig).Rule f g₁) (h2 : (adminRules lSig).Rule f g₂) : g₁ = g₂ := by
  cases h1 <;> cases h2 <;> rfl

theorem data_monad_root {a b : BTy String Unit} {f g₁ g₂ : BMor lSig a b}
    (h1 : (ruleSetOf lPRules).Rule f g₁) (h2 : (monadRules lSig).Rule f g₂) : g₁ = g₂ := by
  obtain ⟨i, hf⟩ := h1
  rcases i with ⟨d, u, v⟩ | ⟨d, u, v⟩ <;> cases hf <;> subst_vars <;> cases h2

theorem data_admin_root {a b : BTy String Unit} {f g₁ g₂ : BMor lSig a b}
    (h1 : (ruleSetOf lPRules).Rule f g₁) (h2 : (adminRules lSig).Rule f g₂) : g₁ = g₂ := by
  obtain ⟨i, hf⟩ := h1
  rcases i with ⟨d, u, v⟩ | ⟨d, u, v⟩ <;> cases hf <;> subst_vars <;> cases h2

theorem data_root {a b : BTy String Unit} {f g₁ g₂ : BMor lSig a b}
    (h1 : (ruleSetOf lPRules).Rule f g₁) (h2 : (ruleSetOf lPRules).Rule f g₂) : g₁ = g₂ := by
  obtain ⟨i1, hf1⟩ := h1
  obtain ⟨i2, hf2⟩ := h2
  -- The collision of the two redexes is now a hypothesis `h` rather than
  -- something the family imposed.  `cases h` runs the same dependent
  -- unification the slimed family ran implicitly: mismatched rules clash,
  -- matching ones identify their parameters.  (Not `simp`: its injectivity
  -- lemma for `comp`, whose middle object is hidden, has to say `≍`.)
  rcases i1 with ⟨d, u, v⟩ | ⟨d, u, v⟩ <;> rcases hf1 with ⟨⟨o1, w1⟩, rfl, rfl⟩ <;>
    rcases i2 with ⟨d', u', v'⟩ | ⟨d', u', v'⟩ <;> rcases hf2 with ⟨⟨o2, w2⟩, h, rfl⟩ <;>
    cases h <;> rfl

/-- **No root critical pairs at all.**  Two rules applying at the root of
    one term agree on the reduct — so the whole of the divergence
    question is a rule against a reduction INSIDE its own redex. -/
theorem root_determined {a b : BTy String Unit} {f g₁ g₂ : BMor lSig a b}
    (h1 : lRuleSet.Rule f g₁) (h2 : lRuleSet.Rule f g₂) : g₁ = g₂ := by
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · exact data_root h1 h2
  · exact data_monad_root h1 h2
  · exact data_admin_root h1 h2
  · exact (data_monad_root h2 h1).symm
  · exact monad_root h1 h2
  · exact monad_admin_root h1 h2
  · exact (data_admin_root h2 h1).symm
  · exact (monad_admin_root h2 h1).symm
  · exact admin_root h1 h2

/-! ## Enough inversion for the nested overlaps

A rule at the root, against a reduction inside its own redex.  These are
the shape facts that decide each case. -/

theorem rule_head {a b : BTy String Unit} {f g : BMor lSig a b} (h : lRuleSet.Rule f g) :
    head f = Head.comp ∨ head f = Head.cmapH := by
  rcases h with h | h | h
  · exact Or.inl (data_redex_head h)
  · exact monad_redex_head h
  · exact Or.inl (admin_redex_head h)

theorem tens_not_redex {a b c d : BTy String Unit} {u : BMor lSig a b} {v : BMor lSig c d}
    {g : BMor lSig (.tensor a c) (.tensor b d)}
    (h : lRuleSet.Rule (BMor.tens u v) g) : False := by
  rcases rule_head h with hh | hh <;> cases hh

theorem ctrl_not_redex {k : String} {a b : BTy String Unit} {u : BMor lSig a b}
    {g : BMor lSig (.ctrl k a) (.ctrl k b)}
    (h : lRuleSet.Rule (BMor.cmapC k u) g) : False := by
  rcases rule_head h with hh | hh <;> cases hh

/-- **Only `cmapId` has a `◯`-map redex**, so the argument of a reducible
    `◯`-map is an identity.  This is what separates `◯η ; μ` from
    `◯(f;η) ; μ`, and it is why `head` was not enough. -/
theorem cmap_redex_isId {a b : BTy String Unit} {u : BMor lSig a b}
    {g : BMor lSig (.circ a) (.circ b)}
    (h : lRuleSet.Rule (BMor.cmap u) g) : isId u = true := by
  rcases h with ⟨i, hf⟩ | h | h
  · rcases i with ⟨d, p, q⟩ | ⟨d, p, q⟩ <;> rcases hf with ⟨⟨o, w⟩, h, -⟩ <;> cases h
  · cases h; rfl
  · cases h

/-- No data redex has `η` as its second factor — the δ rule wants a box
    there and the pairing rule a tensor. -/
theorem data_redex_sndNotEta {a b : BTy String Unit} {f g : BMor lSig a b}
    (h : (ruleSetOf lPRules).Rule f g) : sndIsEta f = false := by
  obtain ⟨i, hf⟩ := h
  cases i <;> cases hf <;> subst_vars <;> rfl

theorem lit_not_redex {d c : BTy String Unit} {v : Arith.NLit c} {g : BMor lSig d c}
    (h : lRuleSet.Rule (BMor.comp (BMor.del d) (BMor.box (Sum.inl (DBox.lit v)))) g) : False := by
  rcases h with ⟨i, hf⟩ | h | h
  · rcases i with ⟨d', p, q⟩ | ⟨d', p, q⟩ <;> rcases hf with ⟨⟨o, w⟩, h, -⟩ <;> cases h
  · cases h
  · cases h

/-- **A literal is normal.**  `del d ; lit v` is what the compiler emits
    for a literal, and nothing rewrites it: not a redex, and both its
    factors are leaves. -/
theorem lit_normal {d c : BTy String Unit} {v : Arith.NLit c} {g : BMor lSig d c}
    (h : Reacts lRuleSet act (BMor.comp (BMor.del d) (BMor.box (Sum.inl (DBox.lit v)))) g) :
    False := by
  cases h with
  | rule hr => exact lit_not_redex hr
  | compL _ hh => exact reacts_head_ne_leaf hh rfl
  | compR _ hh => exact reacts_head_ne_leaf hh rfl

abbrev rM {a b : BTy String Unit} {f g : BMor lSig a b}
    (h : MonadStep lSig f g) : lRuleSet.Rule f g := Or.inr (Or.inl h)
abbrev rA {a b : BTy String Unit} {f g : BMor lSig a b}
    (h : AdminStep lSig f g) : lRuleSet.Rule f g := Or.inr (Or.inr h)

/-- Nothing reduces inside a reducible `◯`-map: its argument is an
    identity, and an identity is normal. -/
theorem cmap_arg_normal {a b : BTy String Unit} {u u' : BMor lSig a b}
    {g : BMor lSig (.circ a) (.circ b)}
    (hr : lRuleSet.Rule (BMor.cmap u) g) (hI : Reacts lRuleSet act u u') : False := by
  have hu := cmap_redex_isId hr
  cases u with
  | id _ => exact l_id_normal hI
  | _ => exact absurd hu (by simp [isId])

/-! ## A rule at the root against a reduction inside it

The whole of the remaining difficulty, the nested
overlaps.  Most cases are impossible because the redex has no reducible
subterm; four are real and all four join.  The one that needed the
`cmapId` rule is the `retBind` case below where the parameter is an
identity — exactly the divergence `crit_diverges` exhibits. -/

theorem root_vs_any {a b : BTy String Unit} {f g₁ g₂ : BMor lSig a b}
    (h1 : lRuleSet.Rule f g₁) (h2 : Reacts lRuleSet act f g₂) :
    Joinable lRuleSet act g₁ g₂ := by
  cases h2 with
  | rule hr2 => exact Joinable.of_eq (root_determined h1 hr2)
  | tensL _ _ => exact absurd h1 tens_not_redex
  | tensR _ _ => exact absurd h1 tens_not_redex
  | ctrl _ _ _ => exact absurd h1 ctrl_not_redex
  | cmap hI => exact absurd (cmap_arg_normal h1 hI) (fun x => x)
  | compL g hL =>
      rcases h1 with hd | hm | ha
      · obtain ⟨i, hf⟩ := hd
        rcases i with ⟨d, p, q⟩ | ⟨d, p, q⟩ <;> rcases hf with ⟨⟨o, w⟩, h, rfl⟩ <;> cases h
        · exact absurd hL lit_normal
        · exact absurd rfl (reacts_head_ne_leaf hL)
      · cases hm with
        | etaMu c => exact absurd rfl (reacts_head_ne_leaf hL)
        | cmapEtaMu c =>
            cases hL with
            | rule hr => exact absurd (cmap_redex_isId hr) (by simp [isId])
            | cmap hI => exact absurd rfl (reacts_head_ne_leaf hI)
        | cmapFuse u₀ v =>
            cases hL with
            | rule hr =>
                have hu := cmap_redex_isId hr
                cases u₀ with
                | id c =>
                    have hu' : _ = _ := root_determined hr (rM (MonadStep.cmapId _))
                    subst hu'
                    exact ⟨.cmap v, .one (.cmap (.rule (rA (AdminStep.idL v)))),
                            .one (.rule (rA (AdminStep.idL (BMor.cmap v))))⟩
                | _ => exact absurd hu (by simp [isId])
            | cmap hI =>
                exact ⟨.cmap (.comp _ v), .one (.cmap (.compL v hI)),
                        .one (.rule (rM (MonadStep.cmapFuse _ v)))⟩
        | retBind u₀ =>
            cases hL with
            | rule hr => exact absurd (cmap_redex_isId hr) (by simp [isId])
            | cmap hI =>
                cases hI with
                | rule hr' =>
                    rcases hr' with hx | hx | hx
                    · exact absurd (data_redex_sndNotEta hx) (by simp [sndIsEta, isEta])
                    · cases hx
                    · cases hx with
                      | idL v =>
                          exact ⟨.id _, .one (.rule (rM (MonadStep.cmapId _))),
                                  .one (.rule (rM (MonadStep.cmapEtaMu _)))⟩
                | compL _ hh =>
                    exact ⟨.cmap _, .one (.cmap hh), .one (.rule (rM (MonadStep.retBind _)))⟩
                | compR _ hh => exact absurd rfl (reacts_head_ne_leaf hh)
      · cases ha with
        | idL v => exact absurd hL l_id_normal
        | idR v => exact ⟨_, .one hL, .one (.rule (rA (AdminStep.idR _)))⟩
  | compR u hR =>
      rcases h1 with hd | hm | ha
      · obtain ⟨i, hf⟩ := hd
        rcases i with ⟨d, p, q⟩ | ⟨d, p, q⟩ <;> rcases hf with ⟨⟨o, w⟩, h, rfl⟩ <;> cases h
        · exact absurd rfl (reacts_head_ne_leaf hR)
        · cases hR with
          | rule hr => exact absurd hr tens_not_redex
          | tensL _ hh => exact absurd hh lit_normal
          | tensR _ hh => exact absurd hh lit_normal
      · cases hm with
        | etaMu c => exact absurd rfl (reacts_head_ne_leaf hR)
        | cmapEtaMu c => exact absurd rfl (reacts_head_ne_leaf hR)
        | cmapFuse u₀ v₀ =>
            cases hR with
            | rule hr =>
                have hv := cmap_redex_isId hr
                cases v₀ with
                | id c =>
                    have hv' : _ = _ := root_determined hr (rM (MonadStep.cmapId _))
                    subst hv'
                    exact ⟨.cmap u₀, .one (.cmap (.rule (rA (AdminStep.idR u₀)))),
                            .one (.rule (rA (AdminStep.idR (BMor.cmap u₀))))⟩
                | _ => exact absurd hv (by simp [isId])
            | cmap hI =>
                exact ⟨.cmap (.comp u₀ _), .one (.cmap (.compR u₀ hI)),
                        .one (.rule (rM (MonadStep.cmapFuse u₀ _)))⟩
        | retBind u₀ => exact absurd rfl (reacts_head_ne_leaf hR)
      · cases ha with
        | idL v => exact ⟨_, .one hR, .one (.rule (rA (AdminStep.idL _)))⟩
        | idR v => exact absurd hR l_id_normal

/-! ## The results -/

/-- **LOCAL CONFLUENCE of the whole rule set.**  Every divergence joins:
    the congruence cases by the induction hypothesis or by independence,
    and everything involving a rule by `root_vs_any`. -/
theorem l_local_confluence : LocallyConfluent lRuleSet act :=
  locallyConfluent_of_rootJoins root_vs_any

/-- **CONFLUENCE**, by Newman from local confluence and termination. -/
theorem l_confluent : Confluent lRuleSet act :=
  newman (fun a b => l_wf a b) l_local_confluence

end L

/-! ## Unique normal forms -/

namespace L

/-- **UNIQUE NORMAL FORMS FOR LOCUS.**  Terminating, confluent, and
    therefore every program has at most one normal form — and by
    termination, at least one.  The meaning of a program is well defined
    by its reduction, not merely preserved by it. -/
theorem l_unique_normal_form {act : String → Prop} {a b : BTy String Unit}
    {f n₁ n₂ : BMor lSig a b}
    (h1 : RTC lRuleSet act f n₁) (h2 : RTC lRuleSet act f n₂)
    (hn1 : NormalForm lRuleSet act n₁) (hn2 : NormalForm lRuleSet act n₂) : n₁ = n₂ :=
  nf_unique l_confluent h1 h2 hn1 hn2

end L

end Locus
