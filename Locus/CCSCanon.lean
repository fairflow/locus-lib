/-
  locus — CANONICAL FORMS, and CCS reduction with them.

  THE PROBLEM.  `Reacts` runs on raw terms.  `BMEq` is a separate equational
  theory it does not consult, and it could not state what is needed anyway,
  because it has no way to impose laws on a signature's PRIMITIVES and `par`
  has to be a commutative monoid.  So `Locus/CCS.lean` agrees with RIGID CCS
  reduction only, and `Locus/L3.lean` showed what that costs: the agent

      D  =  ā.0  |  a.0  |  a.(b.0 | b̄.0)

  has two futures in CCS and exactly one in the encoding.

  THE ROUTE TAKEN.  Not a change to `BMEq` and not a quotient — a CANONICAL
  FORM plus a matcher that searches it.  Two halves:

    * a canonical shape: the top-level components of a process, flattened
      out of whatever association they were written in, right-nested, with
      a trailing `0`.  `canon` on processes, `ccanon` on encodings.
    * a rule that communicates AT A DISTANCE: the head component against
      ANY component of the tail, not just the next one.  The partner is
      replaced by `0` where it stood and the two continuations are spliced
      in at the front, so the reactum is canonical again.

  Congruence supplies the rest: reaction descends the right spine, so at the
  i-th suffix the head is the i-th component, and the matcher's search of
  the tail covers every pair (i, j) with i < j — each exactly once, which is
  what the right-nesting buys.

  CANONICALISATION IS LAZY.  `comps` does not go under a prefix: a prefix is
  ONE component whatever its body looks like.  That is not a shortcut, it is
  forced — this file's `SC` is closed under `par` and not under prefixing,
  so rewriting a prefix body would not be justified by `≡`.  Nothing is
  lost: when a prefix fires, its body's components are spliced at that
  point, which is exactly when they first become visible.

  WHAT IS PROVED.

    redcAt_sound, stepsC_sound   every step is a genuine CCS reduction,
                                 `Red` with the structural rule — so nothing
                                 has been invented.
    stepsC_enc                   the matcher on encodings computes exactly
                                 the process-level relation.
    encC_reflect                 every reaction on an encoded process is an
                                 encoded CCS reduction.
    l3c_two_steps                L3 TAKES BOTH STEPS.
    ccsC_not_confluent           and they lead to two different agents that
                                 neither can leave.
    canon_adequate               ADEQUACY: whenever `Red` can move at all,
                                 the canonical matcher has a step.
    red_normalises               every CCS reduction is a RIGID one with
                                 `≡` at each end.
    canon_complete               COMPLETENESS: every `Red p q` is matched,
                                 reduct and all — some step of `canon p`
                                 lands on `q` up to `≡`.
    canon_exact                  and with soundness, both ways:

        (∃ r ∈ stepsC (canon p), SC q r)  ↔  Red p q

                                 The canonical form has EXACTLY CCS's
                                 reductions.  No more, no fewer.

  HOW COMPLETENESS GOES, since an earlier draft of this header said it
  needed a true canonical form and sorting.  It needs neither.
  `red_normalises` puts every reduction in the shape `≡ ; rigid ; ≡`, so
  the only permutation reasoning left is that `≡` permutes the COMPONENTS
  (`sc_comps`) and that a permutation of the components is a `≡` of the
  forest (`sc_rebuild_perm`).  Everything else is positional, and
  `List.append_of_mem` with `List.perm_middle` hands the positions over.
  `canon` is still not a canonical form in the strict sense — it fixes the
  association but not the order — and it does not need to be.

  AND TERMINATION IS GONE, on purpose.  `ccsRulesC` is not contracting and
  is not confluent, and that is the correct behaviour for a concurrency rule
  set: the theorem a concurrent language wants is not unique normal forms
  but congruence of bisimilarity, which `Locus/Pushout.lean` proves for an
  arbitrary rule set over an arbitrary signature.
-/
import Locus.L3

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus
namespace CCS

/-! ## Canonical form, on processes -/

/-- Top-level components.  Does NOT go under a prefix. -/
def comps : Proc → List Proc
  | .nil     => []
  | .pre α p => [.pre α p]
  | .par p q => comps p ++ comps q

/-- Right-nested, with a trailing `0`. -/
def rebuild : List Proc → Proc
  | []      => .nil
  | c :: cs => .par c (rebuild cs)

def canon (p : Proc) : Proc := rebuild (comps p)

theorem sc_rebuild_append (l m : List Proc) :
    SC (rebuild (l ++ m)) (.par (rebuild l) (rebuild m)) := by
  induction l with
  | nil => exact .symm (.trans (.parComm _ _) (.parNil _))
  | cons c cs ih => exact .trans (.parCong (.refl c) ih) (.symm (.parAssoc _ _ _))

/-- **Canonicalising is a structural congruence.**  So it changes the term
    and not the agent. -/
theorem sc_canon (p : Proc) : SC p (canon p) := by
  induction p with
  | nil => exact .refl _
  | pre α p _ => exact .symm (.parNil _)
  | par p q ip iq =>
      exact .trans (.parCong ip iq) (.symm (sc_rebuild_append (comps p) (comps q)))

/-! ## Communication at a distance -/

/-- Find a component offering `co α`; return its continuation and what is
    left when that component is replaced by `0`. -/
def takeCoP (α : Act) : Proc → List (Proc × Proc)
  | .nil     => []
  | .pre β b => if β = co α then [(b, .nil)] else []
  | .par l r => (takeCoP α l).map (fun t => (t.1, .par t.2 r))
              ++ (takeCoP α r).map (fun t => (t.1, .par l t.2))

theorem sc_takeCoP {α : Act} : ∀ {p b m : Proc}, (b, m) ∈ takeCoP α p →
    SC p (.par (.pre (co α) b) m) := by
  intro p
  induction p with
  | nil => intro b m h; simp [takeCoP] at h
  | pre β c _ =>
      intro b m h
      by_cases hb : β = co α
      · subst hb
        simp [takeCoP] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .symm (.parNil _)
      · simp [takeCoP, hb] at h
  | par l r il ir =>
      intro b m h
      rcases List.mem_append.mp h with h' | h'
      · obtain ⟨⟨b', m'⟩, hm, he⟩ := List.mem_map.mp h'
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact .trans (.parCong (il hm) (.refl r)) (.parAssoc _ _ _)
      · obtain ⟨⟨b', m'⟩, hm, he⟩ := List.mem_map.mp h'
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine .trans (.parCong (.refl l) (ir hm)) ?_
        exact .trans (.symm (.parAssoc _ _ _))
          (.trans (.parCong (.parComm _ _) (.refl _)) (.parAssoc _ _ _))

/-- The rule at the root of a canonical term: the head component
    communicates with ANY component of the tail, and the result is put back
    into canonical form. -/
def redcAt : Proc → List Proc
  | .par (.pre α a) r => (takeCoP α r).map (fun t => canon (.par (.par a t.1) t.2))
  | _ => []

/-- **Every step is a real CCS reduction**, structural rule and all.  This
    is what says the canonical form has not invented behaviour. -/
theorem redcAt_sound : ∀ {p q : Proc}, q ∈ redcAt p → Red p q := by
  intro p
  match p with
  | .nil => intro q h; simp [redcAt] at h
  | .pre _ _ => intro q h; simp [redcAt] at h
  | .par .nil _ => intro q h; simp [redcAt] at h
  | .par (.par _ _) _ => intro q h; simp [redcAt] at h
  | .par (.pre α a) r =>
      intro q h
      simp [redcAt] at h
      obtain ⟨b, m, hm, rfl⟩ := h
      refine .struct ?_ (.parL m (.comm α a b rfl)) (sc_canon _)
      exact .trans (.parCong (.refl _) (sc_takeCoP hm)) (.symm (.parAssoc _ _ _))

/-- The whole one-step relation, root and congruence, at the process level.
    `stepsC_enc` below says the encoding computes exactly this. -/
def stepsC : Proc → List Proc
  | .par l r => redcAt (.par l r)
                  ++ ((stepsC l).map (fun l' => .par l' r)
                      ++ (stepsC r).map (fun r' => .par l r'))
  | _ => []

theorem stepsC_sound : ∀ {p q : Proc}, q ∈ stepsC p → Red p q := by
  intro p
  induction p with
  | nil => intro q h; simp [stepsC] at h
  | pre _ _ _ => intro q h; simp [stepsC] at h
  | par l r il ir =>
      intro q h
      rcases List.mem_append.mp h with h' | h'
      · exact redcAt_sound h'
      rcases List.mem_append.mp h' with h'' | h''
      · obtain ⟨l', hl, rfl⟩ := List.mem_map.mp h''
        exact .parL r (il hl)
      · obtain ⟨r', hr, rfl⟩ := List.mem_map.mp h''
        exact .parR l (ir hr)

/-! ## Adequacy: the canonical form never gets stuck when CCS can move

The finding `Locus/CCS.lean` recorded was `P0`: CCS reduces it and the
encoding had no reaction at all.  This is the general repair — not "P0 now
works", but **whenever `Red` can move, the canonical matcher finds a
step**.

The argument is the `topActs` invariant again.  A reduction needs two
complementary actions on offer; `≡` permutes what is on offer and cannot
enlarge it; canonicalising is a `≡`; and on a canonical term the search at
the head of each suffix covers every pair.  So the two partners meet. -/

/-- An action is never its own complement. -/
theorem co_ne (α : Act) : co α ≠ α := by cases α <;> simp [co]

/-- **The search finds a partner wherever it is.**  If anything on offer
    complements `α`, `takeCoP` returns it — and this holds for any shape,
    not just a canonical one, because `takeCoP` walks the whole forest. -/
theorem takeCoP_ne_nil : ∀ {p : Proc} {α : Act}, co α ∈ topActs p → takeCoP α p ≠ [] := by
  intro p
  induction p with
  | nil => intro α h; simp [topActs] at h
  | pre β x _ =>
      intro α h
      simp [topActs] at h
      subst h
      simp [takeCoP]
  | par l r il ir =>
      intro α h
      simp only [topActs, List.mem_append] at h
      intro hnil
      rw [takeCoP] at hnil
      have hs := List.append_eq_nil_iff.mp hnil
      rcases h with h | h
      · exact il h (List.map_eq_nil_iff.mp hs.1)
      · exact ir h (List.map_eq_nil_iff.mp hs.2)

/-- Every component is a prefix — `comps` stops at one and `nil` yields
    none at all. -/
theorem comps_are_prefixes : ∀ {p : Proc}, ∀ c ∈ comps p, ∃ β x, c = .pre β x := by
  intro p
  induction p with
  | nil => intro c h; simp [comps] at h
  | pre β x _ => intro c h; simp [comps] at h; exact ⟨β, x, h⟩
  | par l r il ir =>
      intro c h
      rcases List.mem_append.mp h with h' | h'
      · exact il c h'
      · exact ir c h'

/-- **On a canonical forest, two complementary actions on offer means a
    step.**  The head of each suffix searches the rest, so whichever of the
    two comes first finds the other. -/
theorem stepsC_rebuild_ne_nil : ∀ (l : List Proc) (α : Act),
    (∀ c ∈ l, ∃ β x, c = .pre β x) →
    α ∈ topActs (rebuild l) → co α ∈ topActs (rebuild l) →
    stepsC (rebuild l) ≠ [] := by
  intro l
  induction l with
  | nil => intro α _ h _; simp [rebuild, topActs] at h
  | cons c cs ih =>
      intro α hpre h1 h2
      obtain ⟨β, x, rfl⟩ := hpre c (List.mem_cons_self ..)
      have hcs : ∀ d ∈ cs, ∃ γ y, d = .pre γ y := fun d hd => hpre d (List.mem_cons_of_mem _ hd)
      simp only [rebuild, topActs, List.cons_append, List.nil_append,
        List.mem_cons] at h1 h2 ⊢
      by_cases hb : β = co α
      · subst hb
        have : takeCoP (co α) (rebuild cs) ≠ [] := by
          refine takeCoP_ne_nil ?_
          rw [co_co]
          rcases h1 with h1 | h1
          · exact absurd h1.symm (co_ne α)
          · exact h1
        intro hnil
        rw [stepsC] at hnil
        have hr : redcAt (.par (.pre (co α) x) (rebuild cs)) = [] := by
          have := List.append_eq_nil_iff.mp hnil
          exact this.1
        simp [redcAt] at hr
        exact this hr
      by_cases hb' : β = α
      · subst hb'
        have : takeCoP β (rebuild cs) ≠ [] := by
          refine takeCoP_ne_nil ?_
          rcases h2 with h2 | h2
          · exact absurd h2 (fun e => hb e.symm)
          · exact h2
        intro hnil
        rw [stepsC] at hnil
        have hr : redcAt (.par (.pre β x) (rebuild cs)) = [] :=
          (List.append_eq_nil_iff.mp hnil).1
        simp [redcAt] at hr
        exact this hr
      · have k1 : α ∈ topActs (rebuild cs) := by
          rcases h1 with h1 | h1
          · exact absurd h1.symm hb'
          · exact h1
        have k2 : co α ∈ topActs (rebuild cs) := by
          rcases h2 with h2 | h2
          · exact absurd h2.symm hb
          · exact h2
        have := ih α hcs k1 k2
        intro hnil
        rw [stepsC] at hnil
        have h3 := (List.append_eq_nil_iff.mp hnil).2
        have h4 := (List.append_eq_nil_iff.mp h3).2
        exact this (List.map_eq_nil_iff.mp h4)

/-- **ADEQUACY.**  If CCS can reduce `p` at all, the canonical matcher has
    a step on `canon p`.  Not "P0 now works" — whenever `Red` moves, the
    encoding moves.

    That is the general form of the repair.  `Locus/CCS.lean` refuted this
    for `ccsRules`: `P0` reduced in CCS and had no reaction at all. -/
theorem canon_adequate {p q : Proc} (h : Red p q) : stepsC (canon p) ≠ [] := by
  obtain ⟨α, h1, h2⟩ := red_complement h
  have hperm := sc_topActs (sc_canon p)
  refine stepsC_rebuild_ne_nil (comps p) α comps_are_prefixes ?_ ?_
  · exact hperm.mem_iff.mp h1
  · exact hperm.mem_iff.mp h2

/-- and the step it finds is itself a CCS reduction, by `stepsC_sound`. -/
theorem canon_adequate_sound {p q : Proc} (h : Red p q) :
    ∃ r, r ∈ stepsC (canon p) ∧ Red (canon p) r := by
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ (canon_adequate h)
  exact ⟨r, hr, stepsC_sound hr⟩

/-! ## `Red` normalises

Every CCS reduction is a rigid one with structural congruence at each end.
That is what makes "the whole of the non-confluence is the structural rule"
a statement one can act on, and it is the shape completeness would be
proved against. -/

theorem red_normalises {p q : Proc} (h : Red p q) :
    ∃ p' q', SC p p' ∧ RedRigid p' q' ∧ SC q' q := by
  induction h with
  | comm α a b hβ => subst hβ; exact ⟨_, _, .refl _, .comm α a b rfl, .refl _⟩
  | parL q₀ _ ih =>
      obtain ⟨p', q', h1, h2, h3⟩ := ih
      exact ⟨.par p' q₀, .par q' q₀, .parCong h1 (.refl _), .parL _ h2,
        .parCong h3 (.refl _)⟩
  | parR p₀ _ ih =>
      obtain ⟨p', q', h1, h2, h3⟩ := ih
      exact ⟨.par p₀ p', .par p₀ q', .parCong (.refl _) h1, .parR _ h2,
        .parCong (.refl _) h3⟩
  | struct hs _ hs' ih =>
      obtain ⟨p', q', h1, h2, h3⟩ := ih
      exact ⟨p', q', hs.trans h1, h2, h3.trans hs'⟩

/-! ## Completeness: every CCS reduction is found, reduct and all

Adequacy says the matcher moves when CCS can.  This says it makes the RIGHT
move: for every `Red p q` there is a step of `canon p` whose result is `q`
up to `≡`.

The route does not need a true canonical form and does not need sorting.
`red_normalises` puts every reduction in the shape `≡ ; rigid ; ≡`, so the
only permutation reasoning left is that `≡` permutes the COMPONENTS
(`sc_comps`) and that a permutation of the components is a `≡` of the
rebuild (`sc_rebuild_perm`).  Everything else is positional, and positions
are what `List.append_of_mem` and `List.perm_middle` hand over. -/

/-- `≡` permutes the components. -/
theorem sc_comps {p q : Proc} (h : SC p q) : (comps p).Perm (comps q) := by
  induction h with
  | refl p => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ i1 i2 => exact i1.trans i2
  | parNil p => simp [comps]
  | parComm p q => exact List.perm_append_comm
  | parAssoc p q r => simp [comps, List.append_assoc]
  | parCong _ _ i1 i2 => exact i1.append i2

/-- and a permutation of the components is a `≡` of the forest. -/
theorem sc_rebuild_perm : ∀ {l l' : List Proc}, l.Perm l' → SC (rebuild l) (rebuild l') := by
  intro l l' h
  induction h with
  | nil => exact .refl _
  | cons x _ ih => exact .parCong (.refl x) ih
  | swap x y l =>
      exact .trans (.symm (.parAssoc _ _ _))
        (.trans (.parCong (.parComm _ _) (.refl _)) (.parAssoc _ _ _))
  | trans _ _ i1 i2 => exact i1.trans i2

/-- **The search finds a named partner, wherever it sits**, and what it
    leaves is the forest without it. -/
theorem takeCoP_finds {α : Act} {b : Proc} : ∀ (l₂ l₃ : List Proc),
    ∃ m, (b, m) ∈ takeCoP α (rebuild (l₂ ++ (.pre (co α) b :: l₃)))
          ∧ SC m (rebuild (l₂ ++ l₃)) := by
  intro l₂
  induction l₂ with
  | nil =>
      intro l₃
      refine ⟨.par .nil (rebuild l₃), ?_, .trans (.parComm _ _) (.parNil _)⟩
      show (b, _) ∈ takeCoP α (.par (.pre (co α) b) (rebuild l₃))
      rw [takeCoP]
      refine List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨(b, .nil), ?_, rfl⟩))
      show (b, Proc.nil) ∈ (if co α = co α then [(b, Proc.nil)] else [])
      rw [if_pos rfl]; exact List.Mem.head _
  | cons c cs ih =>
      intro l₃
      obtain ⟨m, hm, hsc⟩ := ih l₃
      refine ⟨.par c m, ?_, .parCong (.refl c) hsc⟩
      show (b, _) ∈ takeCoP α (.par c (rebuild (cs ++ _)))
      rw [takeCoP]
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(b, m), hm, rfl⟩))

/-- **and the matcher finds any complementary pair, wherever the two sit.**
    The head of the `l₁`-th suffix is the first partner; `takeCoP_finds`
    supplies the second. -/
theorem search_finds {α : Act} {a b : Proc} : ∀ (l₁ l₂ l₃ : List Proc),
    ∃ r ∈ stepsC (rebuild (l₁ ++ (.pre α a :: (l₂ ++ (.pre (co α) b :: l₃))))),
      SC r (.par (.par a b) (rebuild (l₁ ++ (l₂ ++ l₃)))) := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ l₃
      obtain ⟨m, hm, hsc⟩ := takeCoP_finds (α := α) (b := b) l₂ l₃
      refine ⟨canon (.par (.par a b) m), ?_, ?_⟩
      · show canon (.par (.par a b) m)
              ∈ stepsC (.par (.pre α a) (rebuild (l₂ ++ (.pre (co α) b :: l₃))))
        rw [stepsC]
        refine List.mem_append.mpr (Or.inl ?_)
        show canon (.par (.par a b) m)
              ∈ (takeCoP α (rebuild (l₂ ++ (.pre (co α) b :: l₃)))).map
                  (fun t => canon (.par (.par a t.1) t.2))
        exact List.mem_map.mpr ⟨(b, m), hm, rfl⟩
      · exact .trans (.symm (sc_canon _)) (.parCong (.refl _) hsc)
  | cons c cs ih =>
      intro l₂ l₃
      obtain ⟨r, hr, hsc⟩ := ih l₂ l₃
      refine ⟨.par c r, ?_, ?_⟩
      · show (.par c r : Proc) ∈ stepsC (.par c (rebuild (cs ++ _)))
        rw [stepsC]
        refine List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr ?_)))
        exact List.mem_map.mpr ⟨r, hr, rfl⟩
      · refine .trans (.parCong (.refl c) hsc) ?_
        exact .trans (.symm (.parAssoc _ _ _))
          (.trans (.parCong (.parComm _ _) (.refl _)) (.parAssoc _ _ _))

/-- A rigid reduction names its two partners and what it leaves. -/
theorem redRigid_decomp : ∀ {p q : Proc}, RedRigid p q →
    ∃ (α : Act) (a b : Proc) (m : List Proc),
      (comps p).Perm (.pre α a :: (.pre (co α) b :: m))
        ∧ SC q (.par (.par a b) (rebuild m)) := by
  intro p q h
  induction h with
  | comm α a b hβ => subst hβ; exact ⟨α, a, b, [], .refl _, .symm (.parNil _)⟩
  | parL q₀ _ ih =>
      obtain ⟨α, a, b, m, hp, hsc⟩ := ih
      refine ⟨α, a, b, m ++ comps q₀, hp.append (.refl _), ?_⟩
      refine .trans (.parCong hsc (sc_canon q₀)) ?_
      exact .trans (.parAssoc _ _ _)
        (.parCong (.refl _) (.symm (sc_rebuild_append m (comps q₀))))
  | parR p₀ _ ih =>
      obtain ⟨α, a, b, m, hp, hsc⟩ := ih
      refine ⟨α, a, b, comps p₀ ++ m, ?_, ?_⟩
      · refine ((List.Perm.refl (comps p₀)).append hp).trans ?_
        refine List.perm_middle.trans (.cons _ ?_)
        exact List.perm_middle
      · refine .trans (.parCong (sc_canon p₀) hsc) ?_
        refine .trans (.symm (.parAssoc _ _ _)) ?_
        refine .trans (.parCong (.parComm _ _) (.refl _)) ?_
        exact .trans (.parAssoc _ _ _)
          (.parCong (.refl _) (.symm (sc_rebuild_append (comps p₀) m)))

/-- Two elements of a permuted list sit somewhere in it, in one order or
    the other. -/
theorem perm_two_decomp {x y : Proc} {l m : List Proc}
    (h : l.Perm (x :: (y :: m))) :
    ∃ l₁ l₂ l₃ : List Proc,
      (l = l₁ ++ (x :: (l₂ ++ (y :: l₃))) ∨ l = l₁ ++ (y :: (l₂ ++ (x :: l₃))))
        ∧ (l₁ ++ (l₂ ++ l₃)).Perm m := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem (h.mem_iff.mpr (List.Mem.head _))
  have hst : (s ++ t).Perm (y :: m) :=
    (List.perm_middle.symm.trans h).cons_inv
  rcases List.mem_append.mp (hst.mem_iff.mpr (List.Mem.head _)) with hy | hy
  · obtain ⟨u, v, rfl⟩ := List.append_of_mem hy
    refine ⟨u, v, t, Or.inr ?_, ?_⟩
    · rw [List.append_assoc]; rfl
    · have h2 : ((u ++ (y :: (v ++ t))).Perm (y :: (u ++ (v ++ t)))) := List.perm_middle
      rw [List.append_assoc] at hst
      exact (h2.symm.trans hst).cons_inv
  · obtain ⟨u, v, rfl⟩ := List.append_of_mem hy
    refine ⟨s, u, v, Or.inl rfl, ?_⟩
    have h2 : ((s ++ (u ++ (y :: v))).Perm (y :: (s ++ (u ++ v)))) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_middle
    exact (h2.symm.trans hst).cons_inv

/-- **COMPLETENESS.**  Every CCS reduction is matched: for every `Red p q`
    the canonical matcher has a step out of `canon p` whose result is `q`
    up to `≡`.

    With `stepsC_sound` — every step IS a `Red` — the canonical form has
    exactly CCS's reductions, no more and no fewer. -/
theorem canon_complete {p q : Proc} (h : Red p q) :
    ∃ r ∈ stepsC (canon p), SC q r := by
  obtain ⟨p', q', hpp, hrig, hqq⟩ := red_normalises h
  obtain ⟨α, a, b, m, hperm, hsc⟩ := redRigid_decomp hrig
  have hall : (comps p).Perm (.pre α a :: (.pre (co α) b :: m)) :=
    (sc_comps hpp).trans hperm
  obtain ⟨l₁, l₂, l₃, hdec, hrest⟩ := perm_two_decomp hall
  rcases hdec with hd | hd
  · obtain ⟨r, hr, hrsc⟩ := search_finds (α := α) (a := a) (b := b) l₁ l₂ l₃
    refine ⟨r, ?_, ?_⟩
    · show r ∈ stepsC (rebuild (comps p)); rw [hd]; exact hr
    · refine (hqq.symm.trans hsc).trans ?_
      refine .symm (hrsc.trans ?_)
      exact .parCong (.refl _) (sc_rebuild_perm hrest)
  · obtain ⟨r, hr, hrsc⟩ :=
      search_finds (α := co α) (a := b) (b := a) l₁ l₂ l₃
    rw [co_co] at hr
    refine ⟨r, ?_, ?_⟩
    · show r ∈ stepsC (rebuild (comps p)); rw [hd]; exact hr
    · refine (hqq.symm.trans hsc).trans ?_
      refine .symm ((hrsc.trans ?_))
      exact .trans (.parCong (.parComm _ _) (.refl _))
        (.parCong (.refl _) (sc_rebuild_perm hrest))

/-- **SOUND AND COMPLETE.**  A term is a one-step reduct of `canon p` up to
    `≡` exactly when CCS reduces `p` to it.  No more steps than CCS has,
    and no fewer.

    Soundness is `stepsC_sound`, completeness is `canon_complete`, and
    `sc_canon` moves between `p` and its canonical form — which is legal
    precisely because canonicalising is a structural congruence. -/
theorem canon_exact {p q : Proc} :
    (∃ r ∈ stepsC (canon p), SC q r) ↔ Red p q := by
  constructor
  · rintro ⟨r, hr, hsc⟩
    exact .struct (sc_canon p) (stepsC_sound hr) hsc.symm
  · exact canon_complete

/-- Display. -/
def pstr : Proc → String
  | .nil     => "0"
  | .pre α p => toString α ++ "." ++ pstr p
  | .par p q => "(" ++ pstr p ++ " | " ++ pstr q ++ ")"

end CCS

/-! ## The same, on encodings -/

open CCS

/-- The top-level components of an encoded process. -/
def cparts : {x y : BTy Act String} → BMor ccsSig x y → List PMor
  | _, _, .comp (.lunit' .unit) (.comp (.tens l r) (.box .par)) => cparts l ++ cparts r
  | _, _, .comp (.box (.enter β)) (.comp (.cmapC _ b) (.box (.close _))) => [encPre β b]
  | _, _, _ => []

def crebuild : List PMor → PMor
  | []      => .box .nil
  | c :: cs => encPar c (crebuild cs)

def ccanon (m : PMor) : PMor := crebuild (cparts m)

def takeCo (α : Act) : {x y : BTy Act String} → BMor ccsSig x y → List (PMor × PMor)
  | _, _, .comp (.lunit' .unit) (.comp (.tens l r) (.box .par)) =>
      (takeCo α l).map (fun t => (t.1, encPar t.2 r))
        ++ (takeCo α r).map (fun t => (t.1, encPar l t.2))
  | _, _, .comp (.box (.enter β)) (.comp (.cmapC _ b) (.box (.close _))) =>
      if β = co α then [(b, .box .nil)] else []
  | _, _, _ => []

/-- The matcher.  Only at the process interface, only at a par node whose
    head component is a prefix; the search of the tail is `takeCo`. -/
def ccsFireC : {x y : BTy Act String} → BMor ccsSig x y → List (BMor ccsSig x y)
  | .unit, .base "P", .comp (.lunit' .unit) (.comp (.tens l r) (.box .par)) =>
      match asPre l with
      | some ⟨(α, a), _⟩ => (takeCo α r).map (fun t => ccanon (encPar (encPar a t.1) t.2))
      | none => []
  | _, _, _ => []

def ccsRulesC : Rules ccsSig := ⟨ccsFireC⟩

/-! ### The encoding computes the process-level relation -/

theorem cparts_enc : ∀ p : Proc, cparts (enc p) = (comps p).map enc
  | .nil => rfl
  | .pre _ _ => rfl
  | .par p q => by
      show cparts (enc p) ++ cparts (enc q) = _
      rw [cparts_enc p, cparts_enc q, show comps (.par p q) = comps p ++ comps q from rfl,
        List.map_append]

theorem crebuild_map : ∀ l : List Proc, crebuild (l.map enc) = enc (rebuild l)
  | [] => rfl
  | c :: cs => by
      show encPar (enc c) (crebuild (cs.map enc)) = _
      rw [crebuild_map cs]; rfl

theorem ccanon_enc (p : Proc) : ccanon (enc p) = enc (canon p) := by
  show crebuild (cparts (enc p)) = _
  rw [cparts_enc, crebuild_map]; rfl

theorem takeCo_enc (α : Act) : ∀ p : Proc,
    takeCo α (enc p) = (takeCoP α p).map (fun t => (enc t.1, enc t.2))
  | .nil => rfl
  | .pre β b => by
      show (if β = co α then [(enc b, (BMor.box .nil : PMor))] else []) = _
      by_cases h : β = co α <;> simp [takeCoP, h] <;> rfl
  | .par l r => by
      show (takeCo α (enc l)).map _ ++ (takeCo α (enc r)).map _ = _
      rw [takeCo_enc α l, takeCo_enc α r]
      simp only [takeCoP, List.map_append, List.map_map, Function.comp_def]
      rfl

theorem ccsFireC_enc : ∀ p : Proc, ccsFireC (enc p) = (redcAt p).map enc
  | .nil => rfl
  | .pre _ _ => rfl
  | .par .nil _ => rfl
  | .par (.par _ _) _ => rfl
  | .par (.pre α a) r => by
      show (takeCo α (enc r)).map (fun t => ccanon (encPar (encPar (enc a) t.1) t.2)) = _
      rw [takeCo_enc α r]
      simp only [List.map_map, Function.comp_def, redcAt]
      refine List.map_congr_left ?_
      intro t _
      show ccanon (enc (.par (.par a t.1) t.2)) = _
      exact ccanon_enc _

/-! ### What `steps` computes -/

theorem ccsFireC_lunit' :
    ccsFireC (.lunit' .unit : BMor ccsSig .unit (.tensor .unit .unit)) = [] := rfl
theorem ccsFireC_tens (u v : PMor) :
    ccsFireC (.tens u v : BMor ccsSig (.tensor .unit .unit) (.tensor PTy PTy)) = [] := rfl
theorem ccsFireC_tensPar (u v : PMor) :
    ccsFireC (.comp (.tens u v) (.box .par) : BMor ccsSig (.tensor .unit .unit) PTy) = [] := rfl
theorem ccsFireC_boxPar :
    ccsFireC (.box .par : BMor ccsSig (.tensor PTy PTy) PTy) = [] := rfl

theorem stepsC_encPre (α : Act) (u : PMor) : steps ccsFireC ccsAct (encPre α u) = [] := rfl

theorem stepsC_encPar (u v : PMor) :
    steps ccsFireC ccsAct (encPar u v)
      = ccsFireC (encPar u v)
        ++ ((steps ccsFireC ccsAct u).map (fun u' => encPar u' v)
            ++ (steps ccsFireC ccsAct v).map (fun v' => encPar u v')) := by
  simp [steps, stepsAt, encPar, ccsFireC_lunit', ccsFireC_tens, ccsFireC_tensPar,
    ccsFireC_boxPar, List.map_append, List.map_map, Function.comp_def]

/-- **The search on encodings is the process-level relation, exactly.** -/
theorem stepsC_enc : ∀ p : Proc,
    steps ccsFireC ccsAct (enc p) = (stepsC p).map enc
  | .nil => rfl
  | .pre α p => by
      show steps ccsFireC ccsAct (encPre α (enc p)) = _
      rw [stepsC_encPre]; rfl
  | .par p q => by
      show steps ccsFireC ccsAct (encPar (enc p) (enc q)) = _
      rw [stepsC_encPar]
      show ccsFireC (enc (.par p q)) ++ _ = _
      rw [ccsFireC_enc, stepsC_enc p, stepsC_enc q]
      show _ = (redcAt (.par p q) ++ _).map enc
      simp only [List.map_append, List.map_map, Function.comp_def]
      rfl

/-- **The encoding invents nothing.**  Every reaction on an encoded process
    is an encoded CCS reduction — `Red`, with the structural rule. -/
theorem encC_reflect (p : Proc) {m : PMor}
    (h : Reacts ccsRulesC.rel (fun k => ccsAct k = true) (enc p) m) :
    ∃ q, m = enc q ∧ Red p q := by
  have hm : m ∈ steps ccsFireC ccsAct (enc p) :=
    rules_steps_complete (P := ccsRulesC) (actB := ccsAct) h
  rw [stepsC_enc] at hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  exact ⟨q, rfl, stepsC_sound hq⟩

/-! ## L3, canonicalised — and it takes both steps

The components of `D` flattened and right-nested:

    Dcanon  =  ā.0 | (a.0 | (a.(b.0 | b̄.0) | 0))

and the matcher at the root pairs the head `ā.0` with EITHER of the two
`a`-components in the tail.  Both reducts are computed below, and the
`#eval`s are what produced the terms named here. -/

/-- `D` in canonical form. -/
def Dcanon : Proc := canon CCS.D

/-- **L3C** — L3 canonicalised. -/
def L3C : PMor := enc Dcanon

/-- The greedy schedule: `a.0` takes the resource, both sides vanish, and
    the sealed component is left with no partner for ever. -/
def Dwasted : Proc := .par (.pre aS BB) .nil

/-- The other one: `a.(b.0 | b̄.0)` takes it, and its body's components are
    spliced into the forest — which is where canonicalisation earns its
    keep, because they now sit beside everything else. -/
def Dopened : Proc := .par (.pre bS .nil) (.par (.pre bR .nil) (.par (.pre aS .nil) .nil))

/-- and the communication that unlocked. -/
def Dspent : Proc := .par (.pre aS .nil) .nil

/-- info: "(?0.0 | (!0.0 | (!0.(!1.0 | ?1.0) | 0)))" -/
#guard_msgs in #eval pstr Dcanon
/-- info: ["(!0.(!1.0 | ?1.0) | 0)", "(!1.0 | (?1.0 | (!0.0 | 0)))"] -/
#guard_msgs in #eval (stepsC Dcanon).map pstr
/-- info: [[], ["(!0.0 | 0)"]] -/
#guard_msgs in #eval ((stepsC Dcanon).map stepsC).map (fun l => l.map pstr)

/-! ### The two steps, as theorems -/

/-- **L3 TAKES BOTH STEPS.**  Two reactions out of one term, and `steps` is
    complete for a matcher-given rule set, so these are all of them. -/
theorem l3c_two_steps :
    steps ccsFireC ccsAct L3C = [enc Dwasted, enc Dopened] := by
  show steps ccsFireC ccsAct (enc Dcanon) = _
  rw [stepsC_enc]; rfl

theorem l3c_to_wasted : Reacts ccsRulesC.rel ccsActP L3C (enc Dwasted) :=
  rules_steps_sound (P := ccsRulesC) (actB := ccsAct)
    (by show enc Dwasted ∈ steps ccsFireC ccsAct L3C
        rw [l3c_two_steps]; exact List.Mem.head _)

theorem l3c_to_opened : Reacts ccsRulesC.rel ccsActP L3C (enc Dopened) :=
  rules_steps_sound (P := ccsRulesC) (actB := ccsAct)
    (by show enc Dopened ∈ steps ccsFireC ccsAct L3C
        rw [l3c_two_steps]; exact List.Mem.tail _ (List.Mem.head _))

theorem opened_to_spent : Reacts ccsRulesC.rel ccsActP (enc Dopened) (enc Dspent) :=
  rules_steps_sound (P := ccsRulesC) (actB := ccsAct)
    (by show enc Dspent ∈ steps ccsFireC ccsAct (enc Dopened)
        rw [stepsC_enc]; exact List.Mem.head _)

/-- Nothing at all reduces a term whose computed step set is empty —
    completeness of `steps`, not a failed search. -/
theorem normal_of_stepsC_nil {p : Proc} (h : stepsC p = []) (m : PMor) :
    ¬ Reacts ccsRulesC.rel ccsActP (enc p) m := by
  intro hr
  have hm : m ∈ steps ccsFireC ccsAct (enc p) :=
    rules_steps_complete (P := ccsRulesC) (actB := ccsAct) hr
  rw [stepsC_enc, h] at hm
  exact absurd hm List.not_mem_nil

theorem wasted_normal (m : PMor) : ¬ Reacts ccsRulesC.rel ccsActP (enc Dwasted) m :=
  normal_of_stepsC_nil rfl m

theorem spent_normal (m : PMor) : ¬ Reacts ccsRulesC.rel ccsActP (enc Dspent) m :=
  normal_of_stepsC_nil rfl m

theorem wasted_ne_spent : enc Dwasted ≠ enc Dspent := by
  intro h; exact absurd (enc_inj h) (by decide)

/-- **AND THE TWO BRANCHES DO NOT MEET.**  CCS's non-confluence, now inside
    locus: one reaction to a term nothing can move, one to a term that moves
    once more and then stops, and the two ends are different.

    So `ccsRulesC` is NOT confluent and NOT terminating in the sense the
    other rule sets are — which is correct.  A concurrency rule set is not
    supposed to have unique normal forms; what it is supposed to have is
    congruence of bisimilarity, and `dbisim_cong` holds for it as for any
    other. -/
theorem ccsC_not_confluent :
    Reacts ccsRulesC.rel ccsActP L3C (enc Dwasted)
    ∧ RTC ccsRulesC.rel ccsActP L3C (enc Dspent)
    ∧ enc Dwasted ≠ enc Dspent
    ∧ (∀ m, ¬ Reacts ccsRulesC.rel ccsActP (enc Dwasted) m)
    ∧ (∀ m, ¬ Reacts ccsRulesC.rel ccsActP (enc Dspent) m) :=
  ⟨l3c_to_wasted,
   .head l3c_to_opened (.one opened_to_spent),
   wasted_ne_spent, wasted_normal, spent_normal⟩

/-- Both branches are genuine CCS reductions, not artefacts of the
    canonical form: `stepsC_sound` says so for every step, and these are
    the two the page shows. -/
theorem l3c_branches_are_ccs :
    Red Dcanon Dwasted ∧ Red Dcanon Dopened ∧ Red Dopened Dspent :=
  ⟨stepsC_sound (by decide), stepsC_sound (by decide), stepsC_sound (by decide)⟩

/-! ### The original counterexample, repaired

`Locus/CCS.lean` refuted adequacy at `P0 = (a.0 | 0) | ā.0`: CCS reduces it
and the encoding had NO reaction, because the partners are not siblings.
Canonicalising drops the `0` and brings them together. -/

/-- info: "(!0.0 | (?0.0 | 0))" -/
#guard_msgs in #eval pstr (canon P0)
/-- info: ["0"] -/
#guard_msgs in #eval (stepsC (canon P0)).map pstr

/-- **The step `P0` was missing.**  Both partners are consumed and the
    canonical form of what is left is `0` itself. -/
theorem p0_repaired :
    steps ccsFireC ccsAct (enc (canon P0)) = [enc .nil] := by
  show steps ccsFireC ccsAct (enc (canon P0)) = _
  rw [stepsC_enc]; rfl

end Locus
