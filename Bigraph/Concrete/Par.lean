/-
  **Parallel product on concrete link graphs and bigraphs** (moved from
  the project's logic library, 2026-10-10; `LiG.par`, `Big.par` and
  `BigH.par` are formalised from [JM04] and were audited against it
  independently).

  The library (`Bigraph/Concrete/Tensor.lean`) has the tensor product on
  `LiG`, `PlG` and `Big` (TR-580 Defs 7.5, 8.5, 9.3). This file adds:

  * `LiG.par`  — TR-580 Def 8.6, the parallel product `|` of link graphs:
      on interfaces `X|Y ≝ X∪Y`; for `Aᵢ : Xᵢ→Yᵢ` (`i = 0,1`) with `X₀` and
      `X₁` disjoint, `A₀|A₁ : X₀⊗X₁ → Y₀|Y₁` has as link map the union of
      the two link maps.
  * `Big.par`, `BigH.par`  — TR-580 Def 9.13, the parallel product `‖`:
      on interfaces `⟨m,X⟩ ‖ ⟨n,Y⟩ ≝ ⟨m+n, X∪Y⟩`; on bigraphs
      `G₀‖G₁ ≝ ⟨G₀ᴾ⊗G₁ᴾ, G₀ᴸ|G₁ᴸ⟩ : I₀⊗I₁ → J₀‖J₁`, provided the
      interfaces are defined and the node sets disjoint.

  The interface of `par` is the library's `Face.tensor` = `⟨m + n, X ∪ Y⟩`,
  which is TR-580's `‖` on interfaces (and its `⊗` when the names are
  disjoint). `LiG.par` has the body of `LiG.tensor` without the hypothesis
  that the outer names are disjoint (`par_eq_tensor`, by `rfl`).
-/
import Bigraph.Concrete.Tensor
import Bigraph.Concrete.Hard

set_option autoImplicit false

namespace Bigraph.Concrete

variable {Ctrl : Type} {S : Sig Ctrl}

/-! ## Parallel product of link graphs (TR-580 Def 8.6) -/

namespace LiG

/-- **The parallel product of link graphs** `A | A' : X ∪ X' → Y ∪ Y'`: the
    construction of TR-580 Def 8.6 (the union of the link maps; the inner
    names disjoint, as the Def asks; the outer names may be shared, and a
    shared outer name is one name). The link map is the tensor's
    (`tensorLink`).

    DOMAIN RESTRICTION (the library's, not the text's). Def 8.6 states no
    support condition. Here the supports must be disjoint in one supply:
    `(V ∪ E) ∩ (V' ∪ E') = ∅`. So this rejects pairs that share an edge
    number (which the text of 8.6 and 9.13 does not exclude, though Prop
    9.14 implies it must) and pairs in which one number is a node of one and
    an edge of the other (never excluded by the source, where nodes and
    edges are separate sets). Every source-admissible pair with disjoint
    edge sets is admitted after a support translation. The library's
    composition and tensor carry the same restriction. -/
def par {X Y X' Y' : NSet} (A : LiG S X Y) (A' : LiG S X' Y') (h : A.Disjoint A')
    (_hX : X.Disjoint X') : LiG S (X.union X') (Y.union Y') where
  ctrl := orCtrl A.ctrl A'.ctrl
  edge := fun v => A.edge v || A'.edge v
  link := tensorLink A A'
  bound := tightB (fun v => (orCtrl A.ctrl A'.ctrl v).isSome || (A.edge v || A'.edge v))
    (A.bound + A'.bound)
  bound_spec := tightB_spec _ _ (fun v hv => by
    have hA := bor_false (A.bound_spec v (Nat.le_trans (Nat.le_add_right _ _) hv))
    have hB := bor_false (A'.bound_spec v (Nat.le_trans (Nat.le_add_left _ _) hv))
    show ((orCtrl A.ctrl A'.ctrl v).isSome || (A.edge v || A'.edge v)) = false
    rw [orCtrl_of_none (none_of_isSome_false hA.1), hB.1, hA.2, hB.2]
    rfl)
  bound_tight := tightB_tight _ _
  node_edge := by
    intro v hv
    show (A.edge v || A'.edge v) = false
    cases hA : A.ctrl v with
    | some c =>
        have hAn : A.ctrl v ≠ none := by rw [hA]; exact fun h' => nomatch h'
        rw [A.node_edge v hAn]
        cases hBe : A'.edge v with
        | false => rfl
        | true => exact absurd ⟨A.supp_of_node hAn, A'.supp_of_edge hBe⟩ (h v)
    | none =>
        rw [orCtrl_of_none hA] at hv
        rw [A'.node_edge v hv]
        cases hAe : A.edge v with
        | false => rfl
        | true => exact absurd ⟨A.supp_of_edge hAe, A'.supp_of_node hv⟩ (h v)
  dom_name := by
    intro x
    show (tensorLink A A' (.name x)).isSome = (X.mem x || X'.mem x)
    cases hx : X.mem x with
    | true => rw [tensorLink_name_left A A' hx, A.dom_name x, hx]; rfl
    | false => rw [tensorLink_name_right A A' hx, A'.dom_name x]; rfl
  dom_port := by
    intro v i
    cases hA : A.ctrl v with
    | some c =>
        rw [tensorLink_port_of_some A A' hA i, A.dom_port v i]
        exact portB_congr (S := S) ((orCtrl_of_some hA).trans hA.symm).symm i
    | none =>
        rw [tensorLink_port_of_none A A' hA i, A'.dom_port v i]
        exact portB_congr (S := S) (orCtrl_of_none hA).symm i
  cod_edge := by
    intro p e hp
    show (A.edge e || A'.edge e) = true
    rcases tensorLink_cases A A' p with e' | e'
    · rw [e'] at hp
      rw [A.cod_edge p e hp]
      rfl
    · rw [e'] at hp
      rw [A'.cod_edge p e hp]
      cases A.edge e <;> rfl
  cod_name := by
    intro p y hp
    show (Y.mem y || Y'.mem y) = true
    rcases tensorLink_cases A A' p with e' | e'
    · rw [e'] at hp
      rw [A.cod_name p y hp]
      rfl
    · rw [e'] at hp
      rw [A'.cod_name p y hp]
      cases Y.mem y <;> rfl

/-- **With disjoint outer names the parallel product is the tensor product**
    (TR-580 §8: unlike `⊗`, `|` allows the outer names to overlap). -/
theorem par_eq_tensor {X Y X' Y' : NSet} (A : LiG S X Y) (A' : LiG S X' Y') (h : A.Disjoint A')
    (hX : X.Disjoint X') (hY : Y.Disjoint Y') : A.par A' h hX = A.tensor A' h hX hY := rfl

end LiG

/-! ## Parallel product of bigraphs (TR-580 Def 9.13) -/

namespace Big

/-- **The parallel product of bigraphs** `A ‖ A' : I ⊗ I' → J ‖ J'`: the
    construction of TR-580 Def 9.13, `⟨A^P ⊗ A'^P, A^L | A'^L⟩`, with the inner
    names disjoint. It keeps the regions of `A` and `A'` separate and
    identifies shared outer names. DOMAIN RESTRICTION: Def 9.13 asks for
    disjoint node sets; here the supports must be disjoint in one
    supply, which is stricter (see `LiG.par`). -/
def par {I J I' J' : Face} (A : Big S I J) (A' : Big S I' J') (h : A.L.Disjoint A'.L)
    (hX : I.names.Disjoint I'.names) : Big S (I.tensor I') (J.tensor J') :=
  ⟨A.P.tensor A'.P (disjointP h), A.L.par A'.L h hX, by
    show orCtrl A.P.ctrl A'.P.ctrl = orCtrl A.L.ctrl A'.L.ctrl
    rw [A.ctrl_eq, A'.ctrl_eq]⟩

/-- With disjoint outer names, `‖` is `⊗`. -/
theorem par_eq_tensor {I J I' J' : Face} (A : Big S I J) (A' : Big S I' J')
    (h : A.L.Disjoint A'.L) (hX : I.names.Disjoint I'.names) (hY : J.names.Disjoint J'.names) :
    A.par A' h hX = A.tensor A' h hX hY := rfl


end Big

end Bigraph.Concrete

namespace Bigraph.Concrete

variable {Ctrl : Type} {S : Sig Ctrl}

/-- `ε ⊗ ε = ε`, by computation. -/
theorem Face.origin_tensor : Face.origin.tensor Face.origin = Face.origin := rfl

namespace BigH

/-- **The parallel product of hard bigraphs** (TR-580 Def 9.13 in ´BIG_h):
    hard because the tensor of hard place graphs is hard. -/
def par {I J I' J' : Face} (A : BigH S I J) (A' : BigH S I' J') (h : A.big.L.Disjoint A'.big.L)
    (hX : I.names.Disjoint I'.names) : BigH S (I.tensor I') (J.tensor J') :=
  ⟨A.big.par A'.big h hX, PlG.hard_tensor (Big.disjointP h) A.hard A'.hard⟩

end BigH

end Bigraph.Concrete

