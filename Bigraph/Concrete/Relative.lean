/-
  **Relative bisimilarity, adequacy, and bisimulation up to support
  equivalence and transitive closure** (TR-580 Def 5.8, and the proof
  technique of Theorem 13.7).

  A sub-transition-system `M ≺ ST` is a predicate on the standard
  transitions.  A relative bisimulation for `M` matches only the
  transitions in `M`, by any standard transition (Def 5.8); `M` is adequate
  on a class of agents when relative bisimilarity coincides there with
  bisimilarity.

  Theorem 13.7's proof shows that a relation `S` is a bisimulation up to
  support equivalence and transitive closure: every transition of `a`,
  for `a S b`, is matched by `b` with the two reacta related by `(S^≏)*`.
  `bisim_upto_chain` proves that such an `S` is contained in bisimilarity.
  The intermediate agents of a chain need not compose with the label, so
  the matching lemma carries the label up to support equivalence.
-/
import Bigraph.Concrete.Wide

set_option autoImplicit false

namespace Bigraph.Concrete

universe u v

namespace WRS

variable {W : WRS.{u, v}}

/-- **A sub-transition-system** `M ≺ ST`: which standard transitions it
    keeps. -/
abbrev SubTS (W : WRS.{u, v}) : Type (max u v) :=
  ∀ {I J : W.Obj}, W.Hom W.origin I → W.Hom I J → (Fin (W.width J) → Prop) → W.Hom W.origin J → Prop

/-- **A relative bisimulation for `M`** (TR-580 Def 5.8): symmetric, and
    every transition of `a` in `M` is matched by a standard transition of
    `b` at the same label and location. -/
def IsRelBisim (M : SubTS W) (S : W.ARel) : Prop :=
  (∀ {I : W.Obj} (a b : W.Hom W.origin I), S a b → S b a) ∧
  ∀ {I J : W.Obj} (a b : W.Hom W.origin I) (L : W.Hom I J) (loc : Fin (W.width J) → Prop)
    (a' : W.Hom W.origin J), S a b → W.Trans a L loc a' → M a L loc a' → (∃ x, W.Comp L b x) →
      ∃ b', W.Trans b L loc b' ∧ S a' b'

/-- **Relative bisimilarity** `∼^M`. -/
def RelBisim (M : SubTS W) {I : W.Obj} (a b : W.Hom W.origin I) : Prop :=
  ∃ S : W.ARel, IsRelBisim M S ∧ S a b

/-- **Bisimilarity is a relative bisimilarity**, for any `M`. -/
theorem relBisim_of_bisim (M : SubTS W) {I : W.Obj} {a b : W.Hom W.origin I}
    (h : W.Bisim a b) : RelBisim M a b := by
  obtain ⟨S, hS, hab⟩ := h
  exact ⟨S, ⟨hS.1, fun a b L loc a' hab htr _ hLb => hS.2 a b L loc a' hab htr hLb⟩, hab⟩

/-- **`M` is adequate on the agents `P`** (TR-580 Def 5.8): relative
    bisimilarity for `M` coincides there with bisimilarity. -/
def Adequate (M : SubTS W) (P : ∀ {I : W.Obj}, W.Hom W.origin I → Prop) : Prop :=
  ∀ {I : W.Obj} (a b : W.Hom W.origin I), P a → P b → (RelBisim M a b ↔ W.Bisim a b)

/-! ## Bisimulation up to `≏` and transitive closure -/

/-- **The chain closure** `(S^≏)*`: chains of `S`-steps and support
    equivalences. -/
inductive Chain (S : W.ARel) : {I : W.Obj} → W.Hom W.origin I → W.Hom W.origin I → Prop
  | supp {I : W.Obj} {a b : W.Hom W.origin I} : W.SuppEquiv a b → Chain S a b
  | rel {I : W.Obj} {a b : W.Hom W.origin I} : S a b → Chain S a b
  | trans {I : W.Obj} {a b c : W.Hom W.origin I} : Chain S a b → Chain S b c → Chain S a c

/-- **A bisimulation up to `≏` and transitive closure**: symmetric, and
    every transition is matched with the reacta related by `(S^≏)*`. -/
def IsBisimUpToChain (S : W.ARel) : Prop :=
  (∀ {I : W.Obj} (a b : W.Hom W.origin I), S a b → S b a) ∧
  ∀ {I J : W.Obj} (a b : W.Hom W.origin I) (L : W.Hom I J) (loc : Fin (W.width J) → Prop)
    (a' : W.Hom W.origin J), S a b → W.Trans a L loc a' → (∃ x, W.Comp L b x) →
      ∃ b', W.Trans b L loc b' ∧ Chain S a' b'

/-- The chain closure of a symmetric relation is symmetric. -/
theorem Chain.symm {S : W.ARel} (hsymm : ∀ {I : W.Obj} (a b : W.Hom W.origin I), S a b → S b a)
    {I : W.Obj} {a b : W.Hom W.origin I} (h : Chain S a b) : Chain S b a := by
  induction h with
  | supp h => exact .supp h.symm
  | rel h => exact .rel (hsymm _ _ h)
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁

/-- **The matching step along a chain**: a transition of `a` under `L` is
    matched at the other end of a chain under any `L' ≏ L` that composes
    with it. -/
theorem chain_match {S : W.ARel} (hS : IsBisimUpToChain S) {I J : W.Obj}
    {a c : W.Hom W.origin I} (h : Chain S a c) :
    ∀ (L : W.Hom I J) (loc : Fin (W.width J) → Prop) (a' : W.Hom W.origin J),
      W.Trans a L loc a' → ∀ L' : W.Hom I J, W.SuppEquiv L L' → (∃ x, W.Comp L' c x) →
        ∃ c', W.Trans c L' loc c' ∧ Chain S a' c' := by
  induction h with
  | supp hac =>
      intro L loc a' htr L' hLL' hL'c
      obtain ⟨c', htrc, ha'c'⟩ := trans_respects htr hac hLL' hL'c
      exact ⟨c', htrc, .supp ha'c'⟩
  | @rel a c hac =>
      intro L loc a' htr L' hLL' hL'c
      obtain ⟨Na, hNa⟩ := W.supp_bound a
      obtain ⟨Nc, hNc⟩ := W.supp_bound c
      obtain ⟨L'', hLL'', hfar⟩ := exists_far L (Na + Nc)
      have hL''a : ∃ x, W.Comp L'' a x :=
        comp_far hfar fun v hv => Nat.lt_of_lt_of_le (hNa v hv) (Nat.le_add_right Na Nc)
      have hL''c : ∃ x, W.Comp L'' c x :=
        comp_far hfar fun v hv => Nat.lt_of_lt_of_le (hNc v hv) (Nat.le_add_left Nc Na)
      obtain ⟨a'', htra, ha'a''⟩ := trans_respects htr (SPreCat.SuppEquiv.refl a) hLL'' hL''a
      obtain ⟨c'', htrc, hch⟩ := hS.2 a c L'' loc a'' hac htra hL''c
      obtain ⟨c', htrc', hc''c'⟩ :=
        trans_respects htrc (SPreCat.SuppEquiv.refl c) (hLL''.symm.trans hLL') hL'c
      exact ⟨c', htrc', .trans (.supp ha'a'') (.trans hch (.supp hc''c'))⟩
  | @trans a b c _ _ ih₁ ih₂ =>
      intro L loc a' htr L' hLL' hL'c
      obtain ⟨Nb, hNb⟩ := W.supp_bound b
      obtain ⟨L'', hLL'', hfar⟩ := exists_far L Nb
      have hL''b : ∃ x, W.Comp L'' b x := comp_far hfar fun v hv => hNb v hv
      obtain ⟨b', htrb, hab'⟩ := ih₁ L loc a' htr L'' hLL'' hL''b
      obtain ⟨c', htrc, hbc'⟩ := ih₂ L'' loc b' htrb L' (hLL''.symm.trans hLL') hL'c
      exact ⟨c', htrc, .trans hab' hbc'⟩

/-- **A bisimulation up to `≏` and transitive closure is contained in
    bisimilarity**: its chain closure is a bisimulation. -/
theorem bisim_upto_chain {S : W.ARel} (hS : IsBisimUpToChain S) {I : W.Obj}
    {a b : W.Hom W.origin I} (h : S a b) : W.Bisim a b := by
  refine ⟨fun {I} (a b : W.Hom W.origin I) => Chain S a b, ⟨?_, ?_⟩, .rel h⟩
  · intro I a b hab
    exact Chain.symm hS.1 hab
  · intro I J a b L loc a' hab htr hLb
    exact chain_match hS hab L loc a' htr L (SPreCat.SuppEquiv.refl L) hLb

end WRS

end Bigraph.Concrete

