/-
  locus — the relational model.

  WHY THIS EXISTS.  `Locus/Model.lean` interprets morphisms as FUNCTIONS,
  and every function commutes with the diagonal and with the map to a point.
  So that model validates naturality of `copy` and `del` whether or not
  `MEq` states them — it is a cartesian category, strictly stronger than the
  syntax — and it cannot be used to show those equations unprovable.  The
  gap was recorded there as `copyNat_holds_in_model` and
  `delNat_holds_in_model`, with a relational model named as the fix.

  This is that model.  A morphism `a ⟶ b` denotes a RELATION between the
  denotations, composition is relational composition, and `box` may be any
  relation at all.  Everything structural is still the graph of the
  function the writer model used, so the two models agree except exactly
  where a relation can fail to be a function — which is the point.

  WHAT IT BUYS.  Two verdicts that the writer model cannot reach, both in
  `Locus/Independence.lean`: naturality of `copy` and naturality of `del`
  are each REFUTED, by two different pathologies.  A relation that relates
  one input to several outputs breaks `copy`; a relation that relates some
  input to nothing breaks `del`.  Determinism and totality, separated.

  METHOD.  Soundness is proved for all 43 `MEq` constructors.  Most reduce
  to the graph calculus — `gr` is a strict monoidal functor from functions
  to relations, so any equation between composites of structural maps
  transports from the writer model.  Six do not, and are proved directly:
  interchange, and naturality of `swap`, `assoc`, both unitors and `str`.
  Those six are where `rtens` genuinely has to be reasoned about, since
  they quantify over arbitrary morphisms and so over arbitrary relations.

  AXIOM NOTE.  `funext` and `propext` throughout, as relation equality
  needs both.  No `Classical.choice`: every proof below is a construction,
  and the existentials are witnessed explicitly.  Pinned in
  `LocusGate/Axioms.lean`.

  BUILD: `lake build`.
-/
import Locus.Model

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

/-! ### Relations, and the graph functor

`gr` sends a function to its graph.  The lemmas below say it preserves
identity, composition and tensor — so it is a strict monoidal functor from
the writer model into this one, and everything built only from structural
maps has the same theory in both. -/

abbrev Rel (α β : Type) := α → β → Prop
def rid {α : Type} : Rel α α := fun x y => x = y
def rcomp {α β γ : Type} (R : Rel α β) (S : Rel β γ) : Rel α γ := fun x z => ∃ y, R x y ∧ S y z
def rtens {α β γ δ : Type} (R : Rel α β) (S : Rel γ δ) : Rel (α × γ) (β × δ) :=
  fun p q => R p.1 q.1 ∧ S p.2 q.2
def gr {α β : Type} (f : α → β) : Rel α β := fun x y => f x = y
variable {α β γ δ ε ζ : Type}
theorem rid_eq_gr : rid (α := α) = gr (fun x => x) := rfl
theorem gr_eq {f g : α → β} (h : ∀ x, f x = g x) : gr f = gr g := congrArg gr (funext h)
theorem gr_comp (f : α → β) (g : β → γ) : rcomp (gr f) (gr g) = gr (fun x => g (f x)) := by
  funext x z; apply propext; constructor
  · rintro ⟨y, hy, hz⟩; subst hy; exact hz
  · intro h; exact ⟨f x, rfl, h⟩
theorem rid_l (R : Rel α β) : rcomp rid R = R := by
  funext x y; apply propext; constructor
  · rintro ⟨z, hz, h⟩; subst hz; exact h
  · intro h; exact ⟨x, rfl, h⟩
theorem rid_r (R : Rel α β) : rcomp R rid = R := by
  funext x y; apply propext; constructor
  · rintro ⟨z, h, hz⟩; subst hz; exact h
  · intro h; exact ⟨y, h, rfl⟩
theorem rcomp_assoc (R : Rel α β) (S : Rel β γ) (T : Rel γ δ) :
    rcomp (rcomp R S) T = rcomp R (rcomp S T) := by
  funext x w; apply propext; constructor
  · rintro ⟨z, ⟨y, hR, hS⟩, hT⟩; exact ⟨y, hR, z, hS, hT⟩
  · rintro ⟨y, hR, z, hS, hT⟩; exact ⟨z, ⟨y, hR, hS⟩, hT⟩
theorem rtens_id : rtens (rid (α := α)) (rid (α := β)) = rid := by
  funext p q; apply propext; constructor
  · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
  · intro h; subst h; exact ⟨rfl, rfl⟩
theorem rtens_rcomp (R : Rel α β) (R' : Rel β γ) (S : Rel δ ε) (S' : Rel ε ζ) :
    rtens (rcomp R R') (rcomp S S') = rcomp (rtens R S) (rtens R' S') := by
  funext p q; apply propext; constructor
  · rintro ⟨⟨y, hR, hR'⟩, ⟨z, hS, hS'⟩⟩; exact ⟨(y, z), ⟨hR, hS⟩, hR', hS'⟩
  · rintro ⟨m, ⟨hR, hS⟩, hR', hS'⟩; exact ⟨⟨m.1, hR, hR'⟩, ⟨m.2, hS, hS'⟩⟩
theorem rtens_gr (f : α → β) (g : γ → δ) :
    rtens (gr f) (gr g) = gr (fun p => (f p.1, g p.2)) := by
  funext p q; apply propext; constructor
  · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
  · intro h; subst h; exact ⟨rfl, rfl⟩
theorem rtens_rid_rcomp {W : Type} (R : Rel α β) (S : Rel β γ) :
    rtens (rid (α := W)) (rcomp R S) = rcomp (rtens rid R) (rtens rid S) := by
  rw [← rtens_rcomp, rid_l]
theorem rcomp_gr_l (f : α → β) (S : Rel β γ) : rcomp (gr f) S = fun x z => S (f x) z := by
  funext x z; apply propext; constructor
  · rintro ⟨y, hy, h⟩; subst hy; exact h
  · intro h; exact ⟨f x, rfl, h⟩
theorem swap_nat (R : Rel α β) (S : Rel γ δ) :
    rcomp (rtens R S) (gr (fun p : β × δ => (p.2, p.1)))
      = rcomp (gr (fun p : α × γ => (p.2, p.1))) (rtens S R) := by
  rw [rcomp_gr_l]; funext x q; apply propext; constructor
  · rintro ⟨m, ⟨hR, hS⟩, hm⟩; subst hm; exact ⟨hS, hR⟩
  · rintro ⟨hS, hR⟩; exact ⟨(q.2, q.1), ⟨hR, hS⟩, rfl⟩
theorem assoc_nat (R : Rel α β) (S : Rel γ δ) (T : Rel ε ζ) :
    rcomp (rtens (rtens R S) T) (gr (fun p : (β × δ) × ζ => (p.1.1, (p.1.2, p.2))))
      = rcomp (gr (fun p : (α × γ) × ε => (p.1.1, (p.1.2, p.2)))) (rtens R (rtens S T)) := by
  rw [rcomp_gr_l]; funext x q; apply propext; constructor
  · rintro ⟨m, ⟨⟨hR, hS⟩, hT⟩, hm⟩; subst hm; exact ⟨hR, hS, hT⟩
  · rintro ⟨hR, hS, hT⟩; exact ⟨((q.1, q.2.1), q.2.2), ⟨⟨hR, hS⟩, hT⟩, rfl⟩
theorem lunit_nat (R : Rel α β) :
    rcomp (rtens (rid (α := PUnit)) R) (gr (fun p : PUnit × β => p.2))
      = rcomp (gr (fun p : PUnit × α => p.2)) R := by
  rw [rcomp_gr_l]; funext x q; apply propext; constructor
  · rintro ⟨m, ⟨_, hR⟩, hm⟩; subst hm; exact hR
  · intro h; exact ⟨(PUnit.unit, q), ⟨rfl, h⟩, rfl⟩
theorem runit_nat (R : Rel α β) :
    rcomp (rtens R (rid (α := PUnit))) (gr (fun p : β × PUnit => p.1))
      = rcomp (gr (fun p : α × PUnit => p.1)) R := by
  rw [rcomp_gr_l]; funext x q; apply propext; constructor
  · rintro ⟨m, ⟨hR, _⟩, hm⟩; subst hm; exact hR
  · intro h; exact ⟨(q, PUnit.unit), ⟨h, rfl⟩, rfl⟩
theorem str_nat (W : Type) (R : Rel α β) (S : Rel γ δ) :
    rcomp (rtens R (rtens (rid (α := W)) S))
          (gr (fun p : β × (W × δ) => (p.2.1, (p.1, p.2.2))))
      = rcomp (gr (fun p : α × (W × γ) => (p.2.1, (p.1, p.2.2))))
              (rtens (rid (α := W)) (rtens R S)) := by
  rw [rcomp_gr_l]; funext x q; apply propext; constructor
  · rintro ⟨m, ⟨hR, hw, hS⟩, hm⟩; subst hm; exact ⟨hw, hR, hS⟩
  · rintro ⟨hw, hR, hS⟩; exact ⟨(q.2.1, (q.1, q.2.2)), ⟨hR, hw, hS⟩, rfl⟩

variable {B : Type}

structure RInterp (S : Sig B) (M : Frame B) where
  box : {a b : Ty B} → S.Box a b → Rel (den M a) (den M b)

def evalRel {S : Sig B} {M : Frame B} (I : RInterp S M) :
    {a b : Ty B} → Mor S a b → Rel (den M a) (den M b)
  | _, _, .box f        => I.box f
  | _, _, .id _         => rid
  | _, _, .comp f g     => rcomp (evalRel I f) (evalRel I g)
  | _, _, .tens f g     => rtens (evalRel I f) (evalRel I g)
  | _, _, .swap _ _     => gr (fun p => (p.2, p.1))
  | _, _, .assoc _ _ _  => gr (fun p => (p.1.1, (p.1.2, p.2)))
  | _, _, .assoc' _ _ _ => gr (fun p => ((p.1, p.2.1), p.2.2))
  | _, _, .lunit _      => gr (fun p => p.2)
  | _, _, .lunit' _     => gr (fun x => (PUnit.unit, x))
  | _, _, .runit _      => gr (fun p => p.1)
  | _, _, .runit' _     => gr (fun x => (x, PUnit.unit))
  | _, _, .eta _        => gr (fun x => (M.wone, x))
  | _, _, .mu _         => gr (fun p => (M.wmul p.1 p.2.1, p.2.2))
  | _, _, .cmap f       => rtens rid (evalRel I f)
  | _, _, .str _ _      => gr (fun p => (p.2.1, (p.1, p.2.2)))
  | _, _, .copy _       => gr (fun x => (x, x))
  | _, _, .del _        => gr (fun _ => PUnit.unit)

theorem soundRel {S : Sig B} {M : Frame B} (I : RInterp S M)
    {a b : Ty B} {f g : Mor S a b} (h : MEq f g) : evalRel I f = evalRel I g := by
  induction h with
  | interchange p q r s => exact rtens_rcomp _ _ _ _
  | swapswap a b        => simp only [evalRel, den, gr_comp, rid_eq_gr]
  | idl f               => exact rid_l _
  | idr f               => exact rid_r _
  | compAssoc f g h     => exact rcomp_assoc _ _ _
  | tensId a b          => exact rtens_id
  | swapNat f g         => exact swap_nat _ _
  | assocIso a b c      => simp only [evalRel, den, gr_comp, rid_eq_gr]
  | assocIso' a b c     => simp only [evalRel, den, gr_comp, rid_eq_gr]
  | lunitIso a          => simp only [evalRel, den, gr_comp, rid_eq_gr]
  | lunitIso' a         => simp only [evalRel, den, gr_comp, rid_eq_gr]
  | runitIso a          => simp only [evalRel, den, gr_comp, rid_eq_gr]
  | runitIso' a         => simp only [evalRel, den, gr_comp, rid_eq_gr]
  | pentagon a b c d    => simp only [evalRel, den, gr_comp, rid_eq_gr, rtens_gr]
  | triangle a b        => simp only [evalRel, den, gr_comp, rid_eq_gr, rtens_gr]
  | cmapId a            => exact rtens_id
  | cmapComp f g        => exact rtens_rid_rcomp _ _
  | muEtaL a            =>
      simp only [evalRel, den, gr_comp, rid_eq_gr]
      exact gr_eq (fun x => by show (M.wmul M.wone x.1, x.2) = x; rw [M.wid_l])
  | muEtaR a            =>
      simp only [evalRel, den, gr_comp, rid_eq_gr, rtens_gr]
      exact gr_eq (fun x => by show (M.wmul x.1 M.wone, x.2) = x; rw [M.wid_r])
  | muAssoc a           =>
      simp only [evalRel, den, gr_comp, rid_eq_gr, rtens_gr]
      exact gr_eq (fun x => by
        show (M.wmul (M.wmul x.1 x.2.1) x.2.2.1, x.2.2.2)
           = (M.wmul x.1 (M.wmul x.2.1 x.2.2.1), x.2.2.2)
        rw [M.wassoc])
  | hexagon a b c       => simp only [evalRel, den, gr_comp, rid_eq_gr, rtens_gr]
  | assocNat f g h      => exact assoc_nat _ _ _
  | lunitNat f          => exact lunit_nat _
  | runitNat f          => exact runit_nat _
  | strNat f g          => exact str_nat _ _ _
  | strUnit b           => simp only [evalRel, den, gr_comp, rid_eq_gr, rtens_gr]
  | strAssoc a b c      => simp only [evalRel, den, gr_comp, rid_eq_gr, rtens_gr]
  | strEta a b          => simp only [evalRel, den, gr_comp, rid_eq_gr, rtens_gr]
  | strMu a b           => simp only [evalRel, den, gr_comp, rid_eq_gr, rtens_gr]
  | copyDelL a          => simp only [evalRel, den, gr_comp, rid_eq_gr, rtens_gr]
  | copyDelR a          => simp only [evalRel, den, gr_comp, rid_eq_gr, rtens_gr]
  | copyAssoc a         => simp only [evalRel, den, gr_comp, rid_eq_gr, rtens_gr]
  | copyComm a          => simp only [evalRel, den, gr_comp]
  | copyTens a b hm     => subst hm; simp only [evalRel, den, mix, gr_comp, rid_eq_gr, rtens_gr]
  | delTens a b         => simp only [evalRel, den, gr_comp, rtens_gr]
  | copyUnit            => simp only [evalRel, den]
  | delUnit             => simp only [evalRel, den, rid_eq_gr]
  | refl f              => rfl
  | symm _ ih           => exact ih.symm
  | trans _ _ ih1 ih2   => exact ih1.trans ih2
  | congComp _ _ ih1 ih2 => simp only [evalRel, ih1, ih2]
  | congTens _ _ ih1 ih2 => simp only [evalRel, den, ih1, ih2]
  | congCmap _ ih        => simp only [evalRel, den, ih]

/-- `mix` is built only from structural maps, so it denotes the graph of a
    function.  Stated here so proofs about it never have to unfold six
    composites. -/
theorem evalRel_mix {S : Sig B} {M : Frame B} (I : RInterp S M) (a b c d : Ty B) :
    evalRel I (mix a b c d) = gr (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) := by
  simp only [evalRel, den, mix, rid_eq_gr, rtens_gr, gr_comp]

end Locus
