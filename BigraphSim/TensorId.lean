/-
  **The redex beside the parameter's names, on data** (statement
  S2b).

  A ground rule is built from `R ⊗ id_X`: the parametric redex alongside the
  names `X` its parameter links to (`GenRule`, `PRule.redexX`).  On data this
  only adds `X` as inner names, each linked straight to the same outer name.

  (S2b) is proved against the library's `BigH.tensorId` (`Parametric.lean`):
  no renumbering is needed, since `id_X` has no nodes and no edges.
-/
import BigraphSim.Ren
import Bigraph.Concrete.Parametric

set_option autoImplicit false

namespace BigraphSim

open Bigraph Bigraph.Concrete

namespace BD

variable {Ctrl : Type}

/-- **`d ⊗ id_X`, on data.** -/
def tensorId (d : BD Ctrl) (X : List Nat) : BD Ctrl where
  width := d.width
  sites := d.sites
  items := d.items
  inner := d.inner ++ X.map (fun x => (x, .name x))
  outer := d.outer ++ X

theorem contains_map_fst (X : List Nat) (x : Nat) :
    ((X.map (fun x => (x, Lk.name x))).map (fun y : Nat × Lk => y.1)).contains x = X.contains x := by
  rw [List.map_map]; exact congrArg (fun l => l.contains x) (List.map_id' X)

theorem find_names (X : List Nat) (x : Nat) :
    ((X.map (fun x => (x, Lk.name x))).find? (·.1 == x)).map (·.2) =
      if X.contains x = true then some (.name x) else none := by
  induction X with
  | nil => rfl
  | cons a t ih =>
      rw [List.map_cons, List.find?_cons, List.contains_cons]
      cases h : (a == x) with
      | true =>
          have hx : (x == a) = true := by rw [beq_iff_eq] at h ⊢; exact h.symm
          have e : a = x := beq_iff_eq.mp h
          subst e
          rw [hx]; rfl
      | false =>
          have hx : (x == a) = false := by
            rw [beq_eq_false_iff_ne] at h ⊢; exact fun e => h e.symm
          rw [hx, Bool.false_or]; exact ih

variable {d : BD Ctrl} {S : Sig Ctrl} {I J : Face}

/-- `d ⊗ id_X` fits `I ⊗ ⟨0, X⟩ → J ⊗ ⟨0, X⟩`. -/
theorem tensorId_fits (hf : d.Fits I J) (X : List Nat) :
    (d.tensorId X).Fits (I.tensor ⟨0, nset X⟩) (J.tensor ⟨0, nset X⟩) where
  sites := hf.sites
  inner := fun x => by
    show (I.names.mem x || X.contains x) = ((d.inner ++ _).map (fun y : Nat × Lk => y.1)).contains x
    rw [List.map_append, List.contains_append, contains_map_fst, hf.inner x]
  width := hf.width
  outer := fun y => by
    show (J.names.mem y || X.contains y) = (d.outer ++ X).contains y
    rw [List.contains_append, hf.outer y]

/-- A parent read in the left factor of `A ⊗ id_0` is the same parent. -/
theorem embL_parTo (w : Nat) (p : Par) : PlG.embL 0 (parTo w p) = parTo (w + 0) p := by
  cases p with
  | node u => rfl
  | root r =>
      rcases Nat.lt_or_ge r w with h | h
      · show PlG.embL 0 (if h : r < w then .inr ⟨r, h⟩ else .inl 0) =
          (if h : r < w + 0 then .inr ⟨r, h⟩ else .inl 0)
        rw [dif_pos h, dif_pos (show r < w + 0 from h)]; rfl
      · show PlG.embL 0 (if h : r < w then .inr ⟨r, h⟩ else .inl 0) =
          (if h : r < w + 0 then .inr ⟨r, h⟩ else .inl 0)
        rw [dif_neg (Nat.not_lt_of_ge h), dif_neg (show ¬ r < w + 0 from Nat.not_lt_of_ge h)]; rfl

/-- **(S2b) `⊗ id_X` on data is the library's `tensorId`.** -/
theorem tensorId_sound (hd : d.check S = true) (hf : d.Fits I J) (X : List Nat)
    (hI : I.names.Disjoint (nset X)) (hJ : J.names.Disjoint (nset X))
    (hd' : (d.tensorId X).check S = true) :
    toBigAt _ _ (d.tensorId X) hd' (tensorId_fits hf X) =
      (toBigAt I J d hd hf).tensorId (nset X) hI hJ := by
  have hctrl : (d.tensorId X).ctrl = orCtrl d.ctrl (fun _ => none) := by
    funext v
    show d.ctrl v = orCtrl d.ctrl (fun _ => none) v
    unfold orCtrl
    cases d.ctrl v <;> rfl
  refine BigH.ext (Big.ext (PlG.ext hctrl ?_) (LiG.ext hctrl ?_ ?_))
  · funext x
    cases x with
    | inl i =>
        have hi : i.val < I.width := i.isLt
        show (d.tensorId X).prnt (I.width + 0) (J.width + 0) (.inl i) =
          PlG.tensorPrnt (d.toPlG (ok_of_check hd) hf.sites hf.width) (PlG.id 0) (.inl i)
        have hi' : i = Fin.castAdd 0 (⟨i.val, hi⟩ : Fin I.width) := Fin.ext rfl
        rw [hi', PlG.tensorPrnt_site_left]
        show (match d.sites[i.val]? with
          | some p => parTo (J.width + 0) p | none => .inl 0) =
          PlG.embL 0 (match d.sites[i.val]? with
          | some p => parTo J.width p | none => .inl 0)
        cases d.sites[i.val]? with
        | none => rfl
        | some p => exact (embL_parTo J.width p).symm
    | inr v =>
        show (match d.parOf v with
          | some p => parTo (J.width + 0) p | none => .inl v) =
          (match d.ctrl v with
            | some _ => PlG.embL 0 (d.prnt I.width J.width (.inr v))
            | none => PlG.embR J.width ((PlG.id 0 : PlG S 0 0).prnt (.inr v)))
        cases hc : d.ctrl v with
        | none => rw [parOf_of_ctrl_none hc]; rfl
        | some c =>
            obtain ⟨p, ls, -, -, hp, -⟩ := node_rec hc
            rw [hp, prnt_of_parW (x := (.inr v : Fin I.width ⊕ Nat)) hp, embL_parTo]
  · funext v
    show d.isEdge v = (d.isEdge v || false)
    rw [Bool.or_false]
  · funext pt
    cases pt with
    | name x =>
        show ((d.inner ++ X.map (fun x => (x, Lk.name x))).find? (·.1 == x)).map (·.2) =
          (match d.link (.name x) with
            | some l => some l
            | none => if (nset X).mem x = true then some (.name x) else none)
        rw [List.find?_append]
        show _ = (match ((d.inner.find? (·.1 == x)).map (·.2)) with
            | some l => some l
            | none => if X.contains x = true then some (.name x) else none)
        cases h : d.inner.find? (·.1 == x) with
        | some y => rfl
        | none => exact find_names X x
    | port v i =>
        show d.link (.port v i) = (match d.ctrl v with
          | some _ => d.link (.port v i)
          | none => none)
        cases hc : d.ctrl v with
        | some c => rfl
        | none =>
            show (d.ports v).bind (·[i]?) = none
            rw [ports_of_ctrl_none hc]; rfl

end BD

end BigraphSim


/-! ## Test: `wrap ⊗ id_{5}` -/

namespace BigraphSim.Test

open BigraphSim

example : wrap.tensorId [5] = ⟨1, [.node 0], [.node .room (.root 0) []], [(5, .name 5)], [5]⟩ := by
  decide
example : (wrap.tensorId [5]).check sig = true := by decide

end BigraphSim.Test
