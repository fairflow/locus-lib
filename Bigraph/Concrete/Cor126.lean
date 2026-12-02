/-
  **TR-580 Corollary 12.6 for the library's abstract bigraphs**
  ([JM04, §12]).

  The library's `Abstract` (`Bigraph/Abstract.lean`) is a faithful
  representation of the quotient of concrete pure bigraphs by lean-support
  equivalence (`absRep`): `⟦·⟧ = Big.abs` has kernel exactly `≎`
  (`Big.abs_eq_iff`), determines the faces (`Big.abs_face`), preserves
  composition (`Big.abs_comp`), and is onto (`Big.abs_surj`).  So Theorem
  5.7, in the form of `TransferRep.lean`, applies to the library's own type:
  with every redex lean and without idle names (Milner's condition, book
  Def 8.5; TR-580's "lean" alone is too weak, `IdleNameCounter.lean`),

  1. `a ∼ b` iff `⟦a⟧ ∼ ⟦b⟧`, bisimilarity on `Abstract` being taken over
     the transitions `⟦·⟧` induces (TR-580 Def 5.6);
  2. bisimilarity on `Abstract` is a congruence.
-/
import Bigraph.Concrete.BigCongr
import Bigraph.Concrete.BigBridge
import Bigraph.Concrete.TransferRep

set_option autoImplicit false

namespace Bigraph.Concrete

open Bg

variable {Ctrl : Type} {S : Sig Ctrl}

/-- **The library's abstract bigraphs represent the quotient by `≎`.** -/
def absRep (R : {J : Face} → Big S Face.origin J → Big S Face.origin J → Prop)
    (hR : ∀ {J : Face} {r r' : Big S Face.origin J} (π σ : Perm), R r r' → R (r.tr π) (r'.tr σ)) :
    (BIGW S R hR).Rep (leanCong R hR) (Abstract S Nat) where
  F := fun A => A.abs
  ker := fun f g => Big.abs_eq_iff f g
  obj := fun f g h => Big.abs_face f g h
  comp := Abstract.comp
  comp_F := by
    intro a b c g f h hc
    obtain ⟨hd, rfl⟩ := hc
    exact Big.abs_comp g f hd
  comp_inv := by
    intro a b f G X h
    obtain ⟨I', J', g, rfl⟩ := Big.abs_surj G
    have e : b = I' := Big.abs_comp_face g f h
    subst e
    exact ⟨J', g, rfl⟩

/-- **TR-580 Corollary 12.6 (1)**, in the library's `Abstract`: with every
    redex lean and without idle names, two agents are bisimilar iff their
    abstract classes are. -/
theorem cor_12_6 (R : {J : Face} → Big S Face.origin J → Big S Face.origin J → Prop)
    (hR : ∀ {J : Face} {r r' : Big S Face.origin J} (π σ : Perm), R r r' → R (r.tr π) (r'.tr σ))
    (hRl : ∀ {J} {r r' : Big S Face.origin J}, R r r' → r.IsLean ∧ r.NoIdleNames)
    {I : Face} (a b : Big S Face.origin I) :
    (BIGW S R hR).Bisim a b ↔ WRS.RBisim (absRep R hR) a.abs b.abs :=
  WRS.rep_transfer (absRep R hR) (leanCong_respects hRl) a b

/-- **TR-580 Corollary 12.6 (2)**, in the library's `Abstract`: bisimilarity
    of abstract bigraphs is a congruence. -/
theorem cor_12_6_congr (R : {J : Face} → Big S Face.origin J → Big S Face.origin J → Prop)
    (hR : ∀ {J : Face} {r r' : Big S Face.origin J} (π σ : Perm), R r r' → R (r.tr π) (r'.tr σ))
    (hRl : ∀ {J} {r r' : Big S Face.origin J}, R r r' → r.IsLean ∧ r.NoIdleNames)
    {p q G x y : Abstract S Nat} (h : WRS.RBisim (absRep R hR) p q)
    (hx : Abstract.comp G p = some x) (hy : Abstract.comp G q = some y) :
    WRS.RBisim (absRep R hR) x y :=
  WRS.rep_congr (absRep R hR) (leanCong_respects hRl) (bigw_hasRPOs R hR) h hx hy

end Bigraph.Concrete

