/-
  **Translating link graphs along a permutation of the supply** (TR-580
  Def 3.3 for ´LIG; [JM04, §§3, 8]).  As for place
  graphs (`PlG.tr`, `PlaceWide.lean`), the nodes are renamed; here the
  edges are renamed too, since they are drawn from the same supply
  (`Link.lean`).  A port `(v, i)` of the translate is the port
  `(π⁻¹ v, i)` of the original, an inner name is kept, and a link to an
  edge `e` becomes a link to `π e`; links to outer names are kept.

  With these, ´LIG is a supported precategory (`LIGS`): the support of a
  link graph is its nodes and edges, two link graphs compose iff their
  supports are disjoint, and translation commutes with composition, fixes
  what it does not move, and composes.
-/
import Bigraph.Concrete.Link
import Bigraph.Concrete.PlaceWide

set_option autoImplicit false

namespace Bigraph.Concrete

variable {Ctrl : Type} {S : Sig Ctrl}

namespace LiG

/-! ## Renaming links -/

/-- A link renamed along `π`: an edge `e` becomes `π e`, a name is kept. -/
def renameLk (π : Perm) : Lk → Lk
  | .edge e => .edge (π.f e)
  | .name y => .name y

/-- An optional link renamed along `π`. -/
def renameL (π : Perm) : Option Lk → Option Lk
  | none => none
  | some l => some (renameLk π l)

/-- A point of `A.tr π`, read in `A`: a port `(v, i)` is the port `(π⁻¹ v, i)`. -/
def trPt (π : Perm) : Pt → Pt
  | .name x => .name x
  | .port v i => .port (π.g v) i

/-- Renaming keeps whether there is a link. -/
theorem isSome_renameL (π : Perm) (o : Option Lk) : (renameL π o).isSome = o.isSome := by
  cases o <;> rfl

/-- A renamed link to the edge `e` was a link to the edge `π⁻¹ e`. -/
theorem renameL_eq_edge (π : Perm) {o : Option Lk} {e : Nat} (h : renameL π o = some (.edge e)) :
    o = some (.edge (π.g e)) := by
  cases o with
  | none => exact nomatch h
  | some l =>
      cases l with
      | edge e' =>
          have h' : π.f e' = e := Lk.edge.inj (Option.some.inj h)
          rw [← h', π.gf]
      | name y => exact nomatch (Option.some.inj h : Lk.name y = Lk.edge e)

/-- A renamed link to the name `y` was a link to `y`. -/
theorem renameL_eq_name (π : Perm) {o : Option Lk} {y : Nat} (h : renameL π o = some (.name y)) :
    o = some (.name y) := by
  cases o with
  | none => exact nomatch h
  | some l =>
      cases l with
      | edge e => exact nomatch (Option.some.inj h : Lk.edge (π.f e) = Lk.name y)
      | name y' => exact h

/-- Renamings compose: `π (σ l) = (π σ) l`. -/
theorem renameL_renameL (π σ : Perm) (o : Option Lk) :
    renameL π (renameL σ o) = renameL (π.mul σ) o := by
  cases o with
  | none => rfl
  | some l => cases l <;> rfl

/-- A renaming fixing the edge of a link fixes the link. -/
theorem renameL_fix (π : Perm) (o : Option Lk) (h : ∀ e, o = some (.edge e) → π.f e = e) :
    renameL π o = o := by
  cases o with
  | none => rfl
  | some l =>
      cases l with
      | edge e => show some (Lk.edge (π.f e)) = _; rw [h e rfl]
      | name y => rfl

/-! ## Translation -/

/-- A point of the support lies below the bound. -/
theorem lt_bound {X Y : NSet} (A : LiG S X Y) {v : Nat} (h : A.supp v = true) : v < A.bound :=
  Nat.lt_of_not_le fun hle => nomatch h.symm.trans (A.bound_spec v hle)

/-- **Support translation** (TR-580 Def 3.3): the nodes and the edges
    renamed along `π`; `ctrl v := A.ctrl (π⁻¹ v)`, `edge v := A.edge (π⁻¹ v)`,
    a port `(v, i)` read at `(π⁻¹ v, i)`, an edge `e` linked to becomes `π e`,
    names unchanged. -/
def tr (π : Perm) {X Y : NSet} (A : LiG S X Y) : LiG S X Y where
  ctrl := fun v => A.ctrl (π.g v)
  edge := fun v => A.edge (π.g v)
  link := fun p => renameL π (A.link (trPt π p))
  bound := tightB (fun v => (A.ctrl (π.g v)).isSome || A.edge (π.g v))
    (PlG.sumBelow π.f A.bound)
  bound_spec := tightB_spec _ _ (fun v hv => by
    show ((A.ctrl (π.g v)).isSome || A.edge (π.g v)) = false
    cases h : ((A.ctrl (π.g v)).isSome || A.edge (π.g v)) with
    | false => rfl
    | true =>
        have hlt : π.g v < A.bound := A.lt_bound h
        have := PlG.lt_sumBelow π.f A.bound (π.g v) hlt
        rw [π.fg] at this
        exact absurd hv (Nat.not_le_of_lt this))
  bound_tight := tightB_tight _ _
  node_edge := fun v hv => A.node_edge (π.g v) hv
  dom_name := fun x => (isSome_renameL π _).trans (A.dom_name x)
  dom_port := fun v i => (isSome_renameL π _).trans (A.dom_port (π.g v) i)
  cod_edge := fun p e h => A.cod_edge _ _ (renameL_eq_edge π h)
  cod_name := fun p y h => A.cod_name _ _ (renameL_eq_name π h)

/-- **`|π • A| = π(|A|)`** (TR-580 Def 3.3 (6)). -/
theorem supp_tr (π : Perm) {X Y : NSet} (A : LiG S X Y) (v : Nat) :
    (A.tr π).supp v = A.supp (π.g v) :=
  rfl

/-- Translation keeps two link graphs disjoint. -/
theorem disjoint_tr (π : Perm) {X Y X' Y' : NSet} {A : LiG S X Y} {B : LiG S X' Y'}
    (h : A.Disjoint B) : (A.tr π).Disjoint (B.tr π) :=
  fun v hv => h (π.g v) hv

/-- **`B ∘ A` is defined iff `A` and `B` share no node or edge.** -/
theorem defined_iff_disjoint {X Y Z : NSet} (B : LiG S Y Z) (A : LiG S X Y) :
    (∃ C, ∃ h : A.Disjoint B, C = B.comp A h) ↔ ∀ v, ¬ (B.supp v = true ∧ A.supp v = true) :=
  ⟨fun ⟨_, hd, _⟩ v ⟨hB, hA⟩ => hd v ⟨hA, hB⟩,
    fun h => ⟨_, fun v ⟨hA, hB⟩ => h v ⟨hB, hA⟩, rfl⟩⟩

/-- **`|B ∘ A| = |B| ⊎ |A|`**, as a proposition. -/
theorem supp_comp_iff {X Y Z : NSet} (B : LiG S Y Z) (A : LiG S X Y) (hd : A.Disjoint B)
    (v : Nat) : (B.comp A hd).supp v = true ↔ B.supp v = true ∨ A.supp v = true := by
  rw [supp_comp]
  exact bor_true.trans Or.comm

/-- A link of `A` read through `B`, then renamed: the renamed link read
    through the translate of `B`. -/
theorem liftL_tr (π : Perm) {Y Z : NSet} (B : LiG S Y Z) (o : Option Lk) :
    (renameL π o).bind (liftL (B.tr π)) = renameL π (o.bind (liftL B)) := by
  cases o with
  | none => rfl
  | some l => cases l <;> rfl

/-- **Translation commutes with composition** (TR-580 Def 3.3 (2)). -/
theorem tr_comp_eq (π : Perm) {X Y Z : NSet} (B : LiG S Y Z) (A : LiG S X Y)
    (h : A.Disjoint B) : (B.comp A h).tr π = (B.tr π).comp (A.tr π) (disjoint_tr π h) := by
  apply ext
  · rfl
  · rfl
  · funext p
    cases p with
    | name x => exact (liftL_tr π B _).symm
    | port v i =>
        show renameL π (compLink B A (.port (π.g v) i)) = compLink (B.tr π) (A.tr π) (.port v i)
        cases hA : A.ctrl (π.g v) with
        | some c =>
            rw [compLink_port_of_some B A hA,
              compLink_port_of_some (B.tr π) (A.tr π) (show (A.tr π).ctrl v = some c from hA)]
            exact (liftL_tr π B _).symm
        | none =>
            rw [compLink_port_of_none B A hA,
              compLink_port_of_none (B.tr π) (A.tr π) (show (A.tr π).ctrl v = none from hA)]
            rfl

/-- **A translation fixing the nodes and edges does nothing** (TR-580
    Def 3.3 (3), (5)). -/
theorem tr_fix_eq (π : Perm) {X Y : NSet} (A : LiG S X Y)
    (h : ∀ v, A.supp v = true → π.f v = v) : A.tr π = A := by
  have key : ∀ v, π.g v = v ∨ (A.supp v = false ∧ A.supp (π.g v) = false) := by
    intro v
    cases hg : A.supp (π.g v) with
    | true =>
        have e := h (π.g v) hg
        rw [π.fg] at e
        exact .inl e.symm
    | false =>
        cases hv : A.supp v with
        | true => exact .inl ((congrArg π.g (h v hv)).symm.trans (π.gf v))
        | false => exact .inr ⟨rfl, rfl⟩
  have link_fix : ∀ p, renameL π (A.link p) = A.link p := fun p =>
    renameL_fix π _ (fun e he => h e (A.supp_of_edge (A.cod_edge p e he)))
  apply ext
  · funext v
    show A.ctrl (π.g v) = A.ctrl v
    rcases key v with e | ⟨h₁, h₂⟩
    · rw [e]
    · rw [none_of_isSome_false (bor_false h₁).1, none_of_isSome_false (bor_false h₂).1]
  · funext v
    show A.edge (π.g v) = A.edge v
    rcases key v with e | ⟨h₁, h₂⟩
    · rw [e]
    · rw [(bor_false h₁).2, (bor_false h₂).2]
  · funext p
    cases p with
    | name x => exact link_fix (.name x)
    | port v i =>
        show renameL π (A.link (.port (π.g v) i)) = A.link (.port v i)
        rcases key v with e | ⟨h₁, h₂⟩
        · rw [e]; exact link_fix (.port v i)
        · rw [A.link_port_none (none_of_isSome_false (bor_false h₂).1) i,
            A.link_port_none (none_of_isSome_false (bor_false h₁).1) i]
          rfl

/-- **Translations compose** (TR-580 Def 3.3 (4)). -/
theorem tr_mul_eq (π σ : Perm) {X Y : NSet} (A : LiG S X Y) :
    (A.tr σ).tr π = A.tr (π.mul σ) := by
  apply ext
  · rfl
  · rfl
  · funext p
    cases p with
    | name x => exact renameL_renameL π σ _
    | port v i => exact renameL_renameL π σ _

end LiG

/-- **´LIG as a supported precategory** (TR-580 Def 3.3): the support of a
    link graph is its nodes and edges, translated by renaming them. -/
def LIGS (S : Sig Ctrl) : SPreCat.{0, 0} where
  toPreCat := LIG S
  supp := fun A v => A.supp v
  supp_bound := fun A => ⟨A.bound, fun _ hv => A.lt_bound hv⟩
  defined_iff := fun B A => LiG.defined_iff_disjoint B A
  supp_comp := by
    intro a b c B A C hC v
    obtain ⟨hd, rfl⟩ := hC
    exact LiG.supp_comp_iff B A hd v
  supp_id := fun _ _ => rfl
  tr := fun π A => A.tr π
  tr_comp := by
    intro a b c π B A C hC
    obtain ⟨hd, rfl⟩ := hC
    exact ⟨LiG.disjoint_tr π hd, LiG.tr_comp_eq π B A hd⟩
  tr_fix := fun π A h => LiG.tr_fix_eq π A h
  tr_mul := fun π σ A => LiG.tr_mul_eq π σ A
  supp_tr := fun π A v => LiG.supp_tr π A v

end Bigraph.Concrete

