/-
  locus — CCS with choice, restriction and replicated prefixes, on its own
  terms: the referent for the second stage of the bigraph CCS check.

  THE CALCULUS is Milner's finite CCS of *Pure bigraphs* ([Mil05, §11],
  UCAM-CL-TR-614) with replicated prefixes added:

      P ::= 0 | P | P | νP | M | !α.P        M ::= α.P | M + M

  * Restriction is written with de Bruijn indices: a channel is a free name
    `free n`, or `bound i`, the name bound by the `i`-th enclosing `ν`.  So
    α-equivalent processes are equal, and scope extrusion
    `P | νQ ≡ ν(↑P | Q)` shifts the indices of `P` instead of renaming.
  * Recursion is by replicated prefixes `!α.P` (the form chosen on
    2026-10-01): `!α.P | ᾱ.Q + N → !α.P | P | Q`, one step to one step.
  * The fragment forbids restriction inside a replicated body (`WF`): pure
    bigraphs cannot give each copy a private name.  Lifting that is stage 2
    (binding bigraphs; `Bigraph/CCSBind.lean`).

  Structural congruence is a congruence for every construct, with the
  monoid laws for `|` and `+` and scope extrusion.  It leaves out
  Milner's `νx P ≡ P` for unused `x`: with it, `!α.P ≡ !α.(ν0 | P)` would
  move a `ν` into a replicated body, and the fragment below would not be
  closed under congruence.  Neither direction of the correspondence needs
  it, and the bigraph encoding identifies the two anyway (an unused name's
  edge is idle).  Reduction
  picks a summand with `InSum`, so it needs no rearranging of sums.

  `Locus/CCSRef.lean`, the finite fragment, is left as it is: locus's own
  encoding is proved against it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus.CCSFull

/-- A channel: a free name, or the name bound by the `i`-th enclosing `ν`. -/
inductive Chan where
  | free (n : Nat)
  | bound (i : Nat)
deriving DecidableEq, Repr

inductive Act where
  | snd (c : Chan)
  | rcv (c : Chan)
deriving DecidableEq, Repr

def Act.chan : Act → Chan
  | .snd c => c
  | .rcv c => c

def co : Act → Act
  | .snd c => .rcv c
  | .rcv c => .snd c

theorem co_co (α : Act) : co (co α) = α := by cases α <;> rfl

theorem chan_co (α : Act) : (co α).chan = α.chan := by cases α <;> rfl

mutual
inductive Proc where
  | nil : Proc
  | par : Proc → Proc → Proc
  | res : Proc → Proc
  | sum : Sum → Proc
  | rep : Act → Proc → Proc
inductive Sum where
  | pre : Act → Proc → Sum
  | plus : Sum → Sum → Sum
end

/-! ## Shifting, for scope extrusion -/

/-- Indices at or above the cutoff `k` move up by one. -/
def Chan.shift (k : Nat) : Chan → Chan
  | .free n => .free n
  | .bound i => if i < k then .bound i else .bound (i + 1)

def Act.shift (k : Nat) : Act → Act
  | .snd c => .snd (c.shift k)
  | .rcv c => .rcv (c.shift k)

mutual
def Proc.shift (k : Nat) : Proc → Proc
  | .nil => .nil
  | .par p q => .par (p.shift k) (q.shift k)
  | .res p => .res (p.shift (k + 1))
  | .sum m => .sum (m.shift k)
  | .rep α p => .rep (α.shift k) (p.shift k)
def Sum.shift (k : Nat) : Sum → Sum
  | .pre α p => .pre (α.shift k) (p.shift k)
  | .plus m n => .plus (m.shift k) (n.shift k)
end

/-! ## Structural congruence -/

mutual
/-- Structural congruence of processes.  Scope extrusion carries the shifted
    process as a field, not in the index: an index `p.shift 0` could not be
    inverted by `cases` (the `slime` rule). -/
inductive SC : Proc → Proc → Prop where
  | refl (p) : SC p p
  | symm {p q} : SC p q → SC q p
  | trans {p q r} : SC p q → SC q r → SC p r
  | parNil (p) : SC (.par p .nil) p
  | parComm (p q) : SC (.par p q) (.par q p)
  | parAssoc (p q r) : SC (.par (.par p q) r) (.par p (.par q r))
  | parCong {p p' q q'} : SC p p' → SC q q' → SC (.par p q) (.par p' q')
  | resCong {p p'} : SC p p' → SC (.res p) (.res p')
  | sumCong {m m'} : SCS m m' → SC (.sum m) (.sum m')
  | repCong (α) {p p'} : SC p p' → SC (.rep α p) (.rep α p')
  | resPar (p q) {p'} (h : p' = p.shift 0) : SC (.par p (.res q)) (.res (.par p' q))
/-- Structural congruence of sums. -/
inductive SCS : Sum → Sum → Prop where
  | refl (m) : SCS m m
  | symm {m n} : SCS m n → SCS n m
  | trans {m n k} : SCS m n → SCS n k → SCS m k
  | plusComm (m n) : SCS (.plus m n) (.plus n m)
  | plusAssoc (m n k) : SCS (.plus (.plus m n) k) (.plus m (.plus n k))
  | plusCong {m m' n n'} : SCS m m' → SCS n n' → SCS (.plus m n) (.plus m' n')
  | preCong (α) {p p'} : SC p p' → SCS (.pre α p) (.pre α p')
end

/-! ## Reduction -/

/-- `α.p` is a summand of `m`. -/
inductive InSum (α : Act) (p : Proc) : Sum → Prop where
  | here : InSum α p (.pre α p)
  | left {m n} : InSum α p m → InSum α p (.plus m n)
  | right {m n} : InSum α p n → InSum α p (.plus m n)

/-- Reduction.  The co-action is a field `β = co α`, never an index. -/
inductive Red : Proc → Proc → Prop where
  | comm {α p m β q n} (h₁ : InSum α p m) (h₂ : InSum β q n) (hβ : β = co α) :
      Red (.par (.sum m) (.sum n)) (.par p q)
  | repSum {α p β q n} (h₂ : InSum β q n) (hβ : β = co α) :
      Red (.par (.rep α p) (.sum n)) (.par (.par (.rep α p) p) q)
  | repRep {α p β q} (hβ : β = co α) :
      Red (.par (.rep α p) (.rep β q)) (.par (.par (.rep α p) (.rep β q)) (.par p q))
  | parL {p p'} (q) : Red p p' → Red (.par p q) (.par p' q)
  | res {p p'} : Red p p' → Red (.res p) (.res p')
  | struct {p p' q' q} : SC p p' → Red p' q' → SC q' q → Red p q

/-- `P ≡ Q`: structural congruence. -/
scoped infix:50 " ≡ " => SC

/-- `P ⟶ Q`: reduction. -/
scoped infix:50 " ⟶ " => Red

/-! ## The fragment: no restriction inside a replicated body -/

mutual
/-- No `ν` anywhere. -/
def Proc.ResFree : Proc → Prop
  | .nil => True
  | .par p q => p.ResFree ∧ q.ResFree
  | .res _ => False
  | .sum m => m.ResFree
  | .rep _ p => p.ResFree
def Sum.ResFree : Sum → Prop
  | .pre _ p => p.ResFree
  | .plus m n => m.ResFree ∧ n.ResFree
end

mutual
/-- **The stage-1 fragment**: every replicated body is free of `ν`. -/
def Proc.WF : Proc → Prop
  | .nil => True
  | .par p q => p.WF ∧ q.WF
  | .res p => p.WF
  | .sum m => m.WF
  | .rep _ p => p.ResFree
def Sum.WF : Sum → Prop
  | .pre _ p => p.WF
  | .plus m n => m.WF ∧ n.WF
end

/-! ## Free names

Under `k` binders, `bound i` is free when `i ≥ k`; an environment `ρ`
names it `ρ (i - k)`.  A closed process has no such channel, whatever `ρ`. -/

def Chan.fv (ρ : Nat → Nat) (k : Nat) : Chan → List Nat
  | .free n => [n]
  | .bound i => if i < k then [] else [ρ (i - k)]

mutual
def Proc.fn (ρ : Nat → Nat) (k : Nat) : Proc → List Nat
  | .nil => []
  | .par p q => p.fn ρ k ++ q.fn ρ k
  | .res p => p.fn ρ (k + 1)
  | .sum m => m.fn ρ k
  | .rep α p => α.chan.fv ρ k ++ p.fn ρ k
def Sum.fn (ρ : Nat → Nat) (k : Nat) : Sum → List Nat
  | .pre α p => α.chan.fv ρ k ++ p.fn ρ k
  | .plus m n => m.fn ρ k ++ n.fn ρ k
end

theorem Chan.fv_shift (ρ : Nat → Nat) {j k : Nat} (hj : j ≤ k) (c : Chan) :
    (c.shift j).fv ρ (k + 1) = c.fv ρ k := by
  cases c with
  | free n => rfl
  | bound i =>
      simp only [Chan.shift]
      by_cases hi : i < j
      · rw [if_pos hi]
        simp only [Chan.fv, if_pos (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hi hj)),
          if_pos (Nat.lt_of_lt_of_le hi hj)]
      · rw [if_neg hi]
        simp only [Chan.fv]
        by_cases hk : i < k
        · rw [if_pos (Nat.succ_lt_succ hk), if_pos hk]
        · rw [if_neg (fun h => hk (Nat.lt_of_succ_lt_succ h)), if_neg hk, Nat.add_sub_add_right]

theorem Act.chan_shift (k : Nat) (α : Act) : (α.shift k).chan = α.chan.shift k := by
  cases α <;> rfl

mutual
theorem Proc.fn_shift (ρ : Nat → Nat) : ∀ (p : Proc) {j k : Nat}, j ≤ k →
    (p.shift j).fn ρ (k + 1) = p.fn ρ k
  | .nil, _, _, _ => rfl
  | .par p q, _, _, h => by
      simp only [Proc.shift, Proc.fn, Proc.fn_shift ρ p h, Proc.fn_shift ρ q h]
  | .res p, _, _, h => by
      simp only [Proc.shift, Proc.fn]
      exact Proc.fn_shift ρ p (Nat.succ_le_succ h)
  | .sum m, _, _, h => by
      simp only [Proc.shift, Proc.fn]
      exact Sum.fn_shift ρ m h
  | .rep α p, _, _, h => by
      simp only [Proc.shift, Proc.fn, Act.chan_shift, Chan.fv_shift ρ h, Proc.fn_shift ρ p h]
theorem Sum.fn_shift (ρ : Nat → Nat) : ∀ (m : Sum) {j k : Nat}, j ≤ k →
    (m.shift j).fn ρ (k + 1) = m.fn ρ k
  | .pre α p, _, _, h => by
      simp only [Sum.shift, Sum.fn, Act.chan_shift, Chan.fv_shift ρ h, Proc.fn_shift ρ p h]
  | .plus m n, _, _, h => by
      simp only [Sum.shift, Sum.fn, Sum.fn_shift ρ m h, Sum.fn_shift ρ n h]
end

/-- `p` mentions only names of `X`, under the environment `ρ`. -/
def NamesIn (X : List Nat) (ρ : Nat → Nat) (p : Proc) : Prop := ∀ n ∈ p.fn ρ 0, n ∈ X

mutual
/-- Structural congruence keeps the free names, at every depth. -/
theorem SC.fn_iff {ρ : Nat → Nat} : ∀ {p q : Proc}, SC p q → ∀ (k n : Nat),
    n ∈ p.fn ρ k ↔ n ∈ q.fn ρ k
  | _, _, .refl _, _, _ => Iff.rfl
  | _, _, .symm h, k, n => (SC.fn_iff h k n).symm
  | _, _, .trans h₁ h₂, k, n => (SC.fn_iff h₁ k n).trans (SC.fn_iff h₂ k n)
  | _, _, .parNil _, _, _ => by simp [Proc.fn]
  | _, _, .parComm _ _, _, _ => by simp only [Proc.fn, List.mem_append]; exact Or.comm
  | _, _, .parAssoc _ _ _, _, _ => by simp only [Proc.fn, List.mem_append, or_assoc]
  | _, _, .parCong h₁ h₂, k, n => by
      simp only [Proc.fn, List.mem_append]; exact or_congr (SC.fn_iff h₁ k n) (SC.fn_iff h₂ k n)
  | _, _, .resCong h, k, n => SC.fn_iff h (k + 1) n
  | _, _, .sumCong h, k, n => SCS.fn_iff h k n
  | _, _, .repCong _ h, k, n => by
      simp only [Proc.fn, List.mem_append]; exact or_congr Iff.rfl (SC.fn_iff h k n)
  | _, _, .resPar p _ hp, k, n => by
      subst hp
      simp only [Proc.fn, List.mem_append, Proc.fn_shift ρ p (Nat.zero_le k)]
theorem SCS.fn_iff {ρ : Nat → Nat} : ∀ {m m' : Sum}, SCS m m' → ∀ (k n : Nat),
    n ∈ m.fn ρ k ↔ n ∈ m'.fn ρ k
  | _, _, .refl _, _, _ => Iff.rfl
  | _, _, .symm h, k, n => (SCS.fn_iff h k n).symm
  | _, _, .trans h₁ h₂, k, n => (SCS.fn_iff h₁ k n).trans (SCS.fn_iff h₂ k n)
  | _, _, .plusComm _ _, _, _ => by simp only [Sum.fn, List.mem_append]; exact Or.comm
  | _, _, .plusAssoc _ _ _, _, _ => by simp only [Sum.fn, List.mem_append, or_assoc]
  | _, _, .plusCong h₁ h₂, k, n => by
      simp only [Sum.fn, List.mem_append]; exact or_congr (SCS.fn_iff h₁ k n) (SCS.fn_iff h₂ k n)
  | _, _, .preCong _ h, k, n => by
      simp only [Sum.fn, List.mem_append]; exact or_congr Iff.rfl (SC.fn_iff h k n)
end

theorem InSum.fn_sub {ρ : Nat → Nat} {α : Act} {p : Proc} {m : Sum} (h : InSum α p m)
    (k n : Nat) (hn : n ∈ p.fn ρ k) : n ∈ m.fn ρ k := by
  induction h with
  | here => exact List.mem_append_right _ hn
  | left _ ih => exact List.mem_append_left _ ih
  | right _ ih => exact List.mem_append_right _ ih

/-- Reduction loses names and never gains one. -/
theorem Red.fn_sub {ρ : Nat → Nat} {p q : Proc} (h : Red p q) :
    ∀ (k n : Nat), n ∈ q.fn ρ k → n ∈ p.fn ρ k := by
  induction h with
  | comm h₁ h₂ _ =>
      intro k n hn
      simp only [Proc.fn, List.mem_append] at hn ⊢
      rcases hn with hn | hn
      · exact .inl (h₁.fn_sub k n hn)
      · exact .inr (h₂.fn_sub k n hn)
  | repSum h₂ _ =>
      intro k n hn
      simp only [Proc.fn, List.mem_append] at hn ⊢
      rcases hn with (hn | hn) | hn
      · exact .inl hn
      · exact .inl (.inr hn)
      · exact .inr (h₂.fn_sub k n hn)
  | repRep _ =>
      intro k n hn
      simp only [Proc.fn, List.mem_append] at hn ⊢
      rcases hn with (hn | hn) | (hn | hn)
      · exact .inl hn
      · exact .inr hn
      · exact .inl (.inr hn)
      · exact .inr (.inr hn)
  | parL _ _ ih =>
      intro k n hn
      simp only [Proc.fn, List.mem_append] at hn ⊢
      rcases hn with hn | hn
      · exact .inl (ih k n hn)
      · exact .inr hn
  | res _ ih => exact fun k n hn => ih (k + 1) n hn
  | struct h₁ _ h₂ ih =>
      exact fun k n hn => (h₁.fn_iff k n).mpr (ih k n ((h₂.fn_iff k n).mpr hn))

theorem NamesIn.of_red {X : List Nat} {ρ : Nat → Nat} {p q : Proc} (h : Red p q)
    (hp : NamesIn X ρ p) : NamesIn X ρ q := fun n hn => hp n (h.fn_sub 0 n hn)

/-! ## The fragment is closed under congruence and reduction -/

mutual
theorem Proc.wf_of_resFree : ∀ {p : Proc}, p.ResFree → p.WF
  | .nil, _ => trivial
  | .par _ _, h => ⟨Proc.wf_of_resFree h.1, Proc.wf_of_resFree h.2⟩
  | .res _, h => h.elim
  | .sum _, h => Sum.wf_of_resFree h
  | .rep _ _, h => h
theorem Sum.wf_of_resFree : ∀ {m : Sum}, m.ResFree → m.WF
  | .pre _ _, h => Proc.wf_of_resFree h
  | .plus _ _, h => ⟨Sum.wf_of_resFree h.1, Sum.wf_of_resFree h.2⟩
end

mutual
theorem Proc.resFree_shift : ∀ (p : Proc) (k : Nat), (p.shift k).ResFree ↔ p.ResFree
  | .nil, _ => Iff.rfl
  | .par p q, k => and_congr (Proc.resFree_shift p k) (Proc.resFree_shift q k)
  | .res _, _ => Iff.rfl
  | .sum m, k => Sum.resFree_shift m k
  | .rep _ p, k => Proc.resFree_shift p k
theorem Sum.resFree_shift : ∀ (m : Sum) (k : Nat), (m.shift k).ResFree ↔ m.ResFree
  | .pre _ p, k => Proc.resFree_shift p k
  | .plus m n, k => and_congr (Sum.resFree_shift m k) (Sum.resFree_shift n k)
end

mutual
theorem Proc.wf_shift : ∀ (p : Proc) (k : Nat), (p.shift k).WF ↔ p.WF
  | .nil, _ => Iff.rfl
  | .par p q, k => and_congr (Proc.wf_shift p k) (Proc.wf_shift q k)
  | .res p, k => Proc.wf_shift p (k + 1)
  | .sum m, k => Sum.wf_shift m k
  | .rep _ p, k => Proc.resFree_shift p k
theorem Sum.wf_shift : ∀ (m : Sum) (k : Nat), (m.shift k).WF ↔ m.WF
  | .pre _ p, k => Proc.wf_shift p k
  | .plus m n, k => and_congr (Sum.wf_shift m k) (Sum.wf_shift n k)
end

mutual
theorem SC.resFree_iff : ∀ {p q : Proc}, SC p q → (p.ResFree ↔ q.ResFree)
  | _, _, .refl _ => Iff.rfl
  | _, _, .symm h => (SC.resFree_iff h).symm
  | _, _, .trans h₁ h₂ => (SC.resFree_iff h₁).trans (SC.resFree_iff h₂)
  | _, _, .parNil _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  | _, _, .parComm _ _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  | _, _, .parAssoc _ _ _ => ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  | _, _, .parCong h₁ h₂ => and_congr (SC.resFree_iff h₁) (SC.resFree_iff h₂)
  | _, _, .resCong _ => Iff.rfl
  | _, _, .sumCong h => SCS.resFree_iff h
  | _, _, .repCong _ h => have r := SC.resFree_iff h; r
  | _, _, .resPar _ _ _ => ⟨fun h => h.2.elim, fun h => h.elim⟩
theorem SCS.resFree_iff : ∀ {m m' : Sum}, SCS m m' → (m.ResFree ↔ m'.ResFree)
  | _, _, .refl _ => Iff.rfl
  | _, _, .symm h => (SCS.resFree_iff h).symm
  | _, _, .trans h₁ h₂ => (SCS.resFree_iff h₁).trans (SCS.resFree_iff h₂)
  | _, _, .plusComm _ _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  | _, _, .plusAssoc _ _ _ => ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  | _, _, .plusCong h₁ h₂ => and_congr (SCS.resFree_iff h₁) (SCS.resFree_iff h₂)
  | _, _, .preCong _ h => SC.resFree_iff h
end

mutual
theorem SC.wf_iff : ∀ {p q : Proc}, SC p q → (p.WF ↔ q.WF)
  | _, _, .refl _ => Iff.rfl
  | _, _, .symm h => (SC.wf_iff h).symm
  | _, _, .trans h₁ h₂ => (SC.wf_iff h₁).trans (SC.wf_iff h₂)
  | _, _, .parNil _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  | _, _, .parComm _ _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  | _, _, .parAssoc _ _ _ => ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  | _, _, .parCong h₁ h₂ => and_congr (SC.wf_iff h₁) (SC.wf_iff h₂)
  | _, _, .resCong h => have r := SC.wf_iff h; r
  | _, _, .sumCong h => SCS.wf_iff h
  | _, _, .repCong _ h => have r := SC.resFree_iff h; r
  | _, _, .resPar p _ hp => by
      subst hp
      exact and_congr (Proc.wf_shift p 0).symm Iff.rfl
theorem SCS.wf_iff : ∀ {m m' : Sum}, SCS m m' → (m.WF ↔ m'.WF)
  | _, _, .refl _ => Iff.rfl
  | _, _, .symm h => (SCS.wf_iff h).symm
  | _, _, .trans h₁ h₂ => (SCS.wf_iff h₁).trans (SCS.wf_iff h₂)
  | _, _, .plusComm _ _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  | _, _, .plusAssoc _ _ _ => ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  | _, _, .plusCong h₁ h₂ => and_congr (SCS.wf_iff h₁) (SCS.wf_iff h₂)
  | _, _, .preCong _ h => SC.wf_iff h
end

theorem InSum.wf {α : Act} {p : Proc} {m : Sum} (h : InSum α p m) (hm : m.WF) : p.WF := by
  induction h with
  | here => exact hm
  | left _ ih => exact ih hm.1
  | right _ ih => exact ih hm.2

/-- **The fragment is closed under reduction**: a copied replicated body is
    free of `ν`. -/
theorem Red.wf {p q : Proc} (h : Red p q) (hp : p.WF) : q.WF := by
  induction h with
  | comm h₁ h₂ _ => exact ⟨h₁.wf hp.1, h₂.wf hp.2⟩
  | repSum h₂ _ => exact ⟨⟨hp.1, Proc.wf_of_resFree hp.1⟩, h₂.wf hp.2⟩
  | repRep _ => exact ⟨hp, Proc.wf_of_resFree hp.1, Proc.wf_of_resFree hp.2⟩
  | parL _ _ ih => exact ⟨ih hp.1, hp.2⟩
  | res _ ih => exact ih hp
  | struct h₁ _ h₂ ih => exact (h₂.wf_iff).mp (ih ((h₁.wf_iff).mp hp))

end Locus.CCSFull
