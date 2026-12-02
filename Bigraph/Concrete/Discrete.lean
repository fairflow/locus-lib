/-
  **Discrete bigraphs and instantiation** (TR-580 p. 59 and Def 9.18;
  Milner, *The space and motion of communicating agents*, [Mil08,
  Defs 8.3, 8.5]).
  The discrete normal form and Props 9.16–9.22 are not formalised here.

  A bigraph is discrete when it has no edges and its link map is a
  bijection from the points to the outer names (TR-580 p. 59): every outer
  name is linked to by exactly one point.

  An instantiation `η : m' → m` (TR-580's `ϱ̄ : n → m`) acts on a ground
  bigraph `d` of width `m`: the instance `η̄(d)` has width `m'`, its region
  `j` a copy of the region `η j` of `d` on fresh nodes, the ports of every
  copy linked as in `d`, to the same names and the same edges.  TR-580
  defines `ϱ(g) = ω(e₀ ∥ ⋯ ∥ e_{n−1})` from the discrete normal form
  `g = ω(d₀ ⊗ ⋯)` with `e_j ≏ d_{ϱ̄(j)}`, so the wiring `ω`, closures
  included, is shared by the copies; so are the edges here, and for a
  discrete `d` there are none.

  The instance is defined on the nose (`Big.inst`), not up to `≏`, by
  numbering the copies: the node `v` in the copy `j` is the number
  `(j + 1) + (m' + 1) v`, and the edge `e` is `(m' + 1) e`.  With this
  numbering instantiation commutes with translation exactly (`inst_tr`):
  translating the parameter by `π` translates the instance by `π` acting
  on what each number stands for (`liftPerm`).  TR-580's remark that the
  instance is determined up to support translation is the corollary
  `inst_suppEquiv`.

  The instance of a hard ground bigraph is hard (`instP_hard`): each region
  of the instance is a copy of a region of `d`, and so is not barren, and a
  copy of a node has copies of that node's children.
-/
import Bigraph.Concrete.Tensor

set_option autoImplicit false

namespace Bigraph.Concrete

variable {Ctrl : Type} {S : Sig Ctrl}

/-! ## Discrete bigraphs -/

namespace Big

/-- **A discrete bigraph** (TR-580 p. 59): no edges, and the link map a
    bijection from the points to the outer names, every outer name linked to
    by exactly one point. -/
def Discrete {I J : Face} (A : Big S I J) : Prop :=
  (∀ e, A.L.edge e = false) ∧
    ∀ y, J.names.mem y = true →
      ∃ p, A.L.link p = some (.name y) ∧ ∀ q, A.L.link q = some (.name y) → q = p

end Big

namespace Inst

/-! ## Numbering the copies -/

/-- **The node `v` in the copy `j`**: the number `(j + 1) + (m' + 1) v`. -/
def cpy (m' : Nat) (j : Fin m') (v : Nat) : Nat := (j.val + 1) + (m' + 1) * v

/-- `(a + K b) mod K = a`, for `a < K`. -/
theorem mix_mod {K a : Nat} (b : Nat) (h : a < K) : (a + K * b) % K = a :=
  (Nat.add_mul_mod_self_left a K b).trans (Nat.mod_eq_of_lt h)

/-- `(a + K b) / K = b`, for `a < K`. -/
theorem mix_div {K a : Nat} (b : Nat) (h : a < K) : (a + K * b) / K = b := by
  rw [Nat.add_mul_div_left a b (Nat.lt_of_le_of_lt (Nat.zero_le a) h), Nat.div_eq_of_lt h,
    Nat.zero_add]

/-- The copy of a number is its residue less one. -/
theorem cpy_mod {m' : Nat} (j : Fin m') (v : Nat) : cpy m' j v % (m' + 1) = j.val + 1 :=
  mix_mod v (Nat.succ_lt_succ j.isLt)

/-- The node a number stands for is its quotient. -/
theorem cpy_div {m' : Nat} (j : Fin m') (v : Nat) : cpy m' j v / (m' + 1) = v :=
  mix_div v (Nat.succ_lt_succ j.isLt)

/-- A copy of a node below `B` is below `(m' + 1) B`. -/
theorem cpy_lt {m' : Nat} (j : Fin m') {v B : Nat} (h : v < B) : cpy m' j v < (m' + 1) * B := by
  have h₁ : cpy m' j v < (m' + 1) * v + (m' + 1) := by
    show (j.val + 1) + (m' + 1) * v < (m' + 1) * v + (m' + 1)
    rw [Nat.add_comm ((m' + 1) * v)]
    exact Nat.add_lt_add_right (Nat.succ_lt_succ j.isLt) _
  rw [← Nat.mul_add_one] at h₁
  exact Nat.lt_of_lt_of_le h₁ (Nat.mul_le_mul_left _ h)

/-- A nonzero `t < k + 1` has `t - 1 < k`. -/
theorem pred_lt {t k : Nat} (h₀ : t ≠ 0) (h : t < k + 1) : t - 1 < k := by
  cases t with
  | zero => exact absurd rfl h₀
  | succ s => exact Nat.lt_of_succ_lt_succ h

/-- **Decoding a number**: the copy and the node it stands for, when its
    residue is not `0`. -/
def sel (m' n : Nat) : Option (Fin m' × Nat) :=
  if h : n % (m' + 1) = 0 then none
  else some (⟨n % (m' + 1) - 1, pred_lt h (Nat.mod_lt n (Nat.succ_pos m'))⟩, n / (m' + 1))

/-- A copy decodes to its copy and node. -/
theorem sel_cpy {m' : Nat} (j : Fin m') (v : Nat) : sel m' (cpy m' j v) = some (j, v) := by
  unfold sel
  rw [dif_neg (by rw [cpy_mod]; exact Nat.succ_ne_zero _)]
  refine congrArg some (Prod.ext (Fin.ext ?_) (cpy_div j v))
  show cpy m' j v % (m' + 1) - 1 = j.val
  rw [cpy_mod, Nat.add_sub_cancel]

/-- What decodes is a copy. -/
theorem eq_cpy_of_sel {m' n : Nat} {p : Fin m' × Nat} (h : sel m' n = some p) :
    n = cpy m' p.1 p.2 := by
  unfold sel at h
  if hz : n % (m' + 1) = 0 then
    rw [dif_pos hz] at h
    exact nomatch h
  else
    rw [dif_neg hz] at h
    have e := Option.some.inj h
    have e₁ : n % (m' + 1) - 1 = p.1.val := congrArg (fun q : Fin m' × Nat => q.1.val) e
    have e₂ : n / (m' + 1) = p.2 := congrArg Prod.snd e
    unfold cpy
    rw [← e₁, ← e₂, Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)]
    exact (Nat.mod_add_div n (m' + 1)).symm

/-! ## Translating what a number stands for -/

/-- **`π` acting on what each number stands for**: on the node or the edge,
    the copy kept. -/
def liftPerm (m' : Nat) (π : Perm) : Perm where
  f n := n % (m' + 1) + (m' + 1) * π.f (n / (m' + 1))
  g n := n % (m' + 1) + (m' + 1) * π.g (n / (m' + 1))
  fg n := by
    have h := Nat.mod_lt n (Nat.succ_pos m')
    show (n % (m' + 1) + (m' + 1) * π.g (n / (m' + 1))) % (m' + 1) +
        (m' + 1) * π.f ((n % (m' + 1) + (m' + 1) * π.g (n / (m' + 1))) / (m' + 1)) = n
    rw [mix_mod _ h, mix_div _ h, π.fg]
    exact Nat.mod_add_div n (m' + 1)
  gf n := by
    have h := Nat.mod_lt n (Nat.succ_pos m')
    show (n % (m' + 1) + (m' + 1) * π.f (n / (m' + 1))) % (m' + 1) +
        (m' + 1) * π.g ((n % (m' + 1) + (m' + 1) * π.f (n / (m' + 1))) / (m' + 1)) = n
    rw [mix_mod _ h, mix_div _ h, π.gf]
    exact Nat.mod_add_div n (m' + 1)

/-- `liftPerm` keeps the residue. -/
theorem liftPerm_g_mod (m' : Nat) (π : Perm) (n : Nat) :
    (liftPerm m' π).g n % (m' + 1) = n % (m' + 1) :=
  mix_mod _ (Nat.mod_lt n (Nat.succ_pos m'))

/-- `liftPerm` acts on the quotient. -/
theorem liftPerm_g_div (m' : Nat) (π : Perm) (n : Nat) :
    (liftPerm m' π).g n / (m' + 1) = π.g (n / (m' + 1)) :=
  mix_div _ (Nat.mod_lt n (Nat.succ_pos m'))

/-- `liftPerm` sends a copy of `v` to the copy of `π v`. -/
theorem liftPerm_f_cpy {m' : Nat} (π : Perm) (j : Fin m') (v : Nat) :
    (liftPerm m' π).f (cpy m' j v) = cpy m' j (π.f v) := by
  show cpy m' j v % (m' + 1) + (m' + 1) * π.f (cpy m' j v / (m' + 1)) = cpy m' j (π.f v)
  rw [cpy_mod, cpy_div]
  rfl

/-- `liftPerm⁻¹` sends a copy of `v` to the copy of `π⁻¹ v`. -/
theorem liftPerm_g_cpy {m' : Nat} (π : Perm) (j : Fin m') (v : Nat) :
    (liftPerm m' π).g (cpy m' j v) = cpy m' j (π.g v) := by
  show cpy m' j v % (m' + 1) + (m' + 1) * π.g (cpy m' j v / (m' + 1)) = cpy m' j (π.g v)
  rw [cpy_mod, cpy_div]
  rfl

/-- `liftPerm` sends the edge `e` to the edge `π e`. -/
theorem liftPerm_f_edge (m' : Nat) (π : Perm) (e : Nat) :
    (liftPerm m' π).f ((m' + 1) * e) = (m' + 1) * π.f e := by
  show (m' + 1) * e % (m' + 1) + (m' + 1) * π.f ((m' + 1) * e / (m' + 1)) = (m' + 1) * π.f e
  rw [Nat.mul_mod_right, Nat.mul_div_cancel_left e (Nat.succ_pos m'), Nat.zero_add]

/-! ## The root above a node -/

/-- **The root above the node `v`**, if `v` is a node. -/
def nodeRoot {m n : Nat} (P : PlG S m n) (v : Nat) : Option (Fin n) :=
  PlG.rootAux P (P.bound + 1) (.inr v)

/-- Above a non-node no root is found. -/
theorem rootAux_junk {m n : Nat} (P : PlG S m n) {v : Nat} (hv : P.ctrl v = none) :
    ∀ k, PlG.rootAux P k (.inr v) = none
  | 0 => rfl
  | k + 1 => (PlG.rootAux_of_inl P k (P.junk v hv)).trans (rootAux_junk P hv k)

/-- What has a root is a node. -/
theorem nodeRoot_node {m n : Nat} {P : PlG S m n} {v : Nat} {r : Fin n}
    (h : nodeRoot P v = some r) : P.ctrl v ≠ none := fun hv => by
  have e : nodeRoot P v = none := rootAux_junk P hv _
  rw [e] at h
  exact nomatch h

/-- `nodeRoot` finds the root above. -/
theorem nodeRoot_rootOf {m n : Nat} {P : PlG S m n} {v : Nat} {r : Fin n}
    (h : nodeRoot P v = some r) : P.RootOf (.inr v) r :=
  PlG.rootAux_spec P _ _ _ h

/-- Every node has a root. -/
theorem nodeRoot_exists {m n : Nat} {P : PlG S m n} {v : Nat} (hv : P.ctrl v ≠ none) :
    ∃ r, nodeRoot P v = some r := by
  obtain ⟨d, hd⟩ := P.acyclic
  exact PlG.rootAux_node P d hd (P.bound + 1) v hv
    (Nat.lt_succ_of_lt (PlG.rank_lt_bound P d hv))

/-- `nodeRoot` is the root above a node. -/
theorem nodeRoot_eq {m n : Nat} {P : PlG S m n} {v : Nat} {r : Fin n} (hv : P.ctrl v ≠ none)
    (h : P.RootOf (.inr v) r) : nodeRoot P v = some r := by
  obtain ⟨r', hr'⟩ := nodeRoot_exists hv
  rw [hr', PlG.RootOf.unique (nodeRoot_rootOf hr') h]

/-- A node has the root of its parent. -/
theorem nodeRoot_up {m n : Nat} {P : PlG S m n} {v u : Nat} {r : Fin n}
    (h : nodeRoot P v = some r) (hp : P.prnt (.inr v) = .inl u) : nodeRoot P u = some r := by
  have hv := nodeRoot_node h
  have hu : P.ctrl u ≠ none := P.closed (.inr v) u (fun x e => by cases e; exact hv) hp
  refine nodeRoot_eq hu ?_
  cases nodeRoot_rootOf h with
  | here hp' => rw [hp] at hp'; exact nomatch hp'
  | up hp' h' =>
      rw [hp] at hp'
      cases hp'
      exact h'

/-- A child node has the root of its parent. -/
theorem nodeRoot_down {m n : Nat} {P : PlG S m n} {v u : Nat} {r : Fin n} (hu : P.ctrl u ≠ none)
    (hp : P.prnt (.inr u) = .inl v) (h : nodeRoot P v = some r) : nodeRoot P u = some r :=
  nodeRoot_eq hu (.up hp (nodeRoot_rootOf h))

/-- **Translation keeps the roots of nodes.** -/
theorem nodeRoot_tr (π : Perm) {m n : Nat} (P : PlG S m n) (w : Nat) :
    nodeRoot (P.tr π) w = nodeRoot P (π.g w) := by
  cases hc : P.ctrl (π.g w) with
  | none =>
      have e : nodeRoot P (π.g w) = none := rootAux_junk P hc _
      rw [e]
      exact rootAux_junk (P.tr π) hc _
  | some c =>
      have hv : P.ctrl (π.g w) ≠ none := by rw [hc]; exact fun h => nomatch h
      obtain ⟨r, hr⟩ := nodeRoot_exists hv
      rw [hr]
      exact nodeRoot_eq hv (PlG.rootOf_tr π (nodeRoot_rootOf hr) (.inr w) rfl)

/-! ## Which numbers are nodes of the instance -/

section Keep

variable {m m' : Nat} (P : PlG S 0 m) (η : Fin m' → Fin m)

/-- **The copy and the node a number stands for in the instance**: the node
    `v` of `P` in the copy `j`, when `v` lies in the region `η j`. -/
def keep (n : Nat) : Option (Fin m' × Nat) :=
  (sel m' n).bind fun p => if nodeRoot P p.2 = some (η p.1) then some p else none

/-- The copy `j` of a node in the region `η j` is kept. -/
theorem keep_cpy {j : Fin m'} {v : Nat} (h : nodeRoot P v = some (η j)) :
    keep P η (cpy m' j v) = some (j, v) := by
  unfold keep
  rw [sel_cpy]
  exact if_pos h

/-- What is kept is a copy of a node in the right region. -/
theorem of_keep {n : Nat} {p : Fin m' × Nat} (h : keep P η n = some p) :
    n = cpy m' p.1 p.2 ∧ nodeRoot P p.2 = some (η p.1) := by
  unfold keep at h
  cases hs : sel m' n with
  | none => rw [hs] at h; exact nomatch h
  | some q =>
      rw [hs] at h
      have h' : (if nodeRoot P q.2 = some (η q.1) then some q else none) = some p := h
      if hq : nodeRoot P q.2 = some (η q.1) then
        rw [if_pos hq] at h'
        cases h'
        exact ⟨eq_cpy_of_sel hs, hq⟩
      else
        rw [if_neg hq] at h'
        exact nomatch h'

/-- What is kept is a copy of a node. -/
theorem keep_node {n : Nat} {p : Fin m' × Nat} (h : keep P η n = some p) : P.ctrl p.2 ≠ none :=
  nodeRoot_node (of_keep P η h).2

/-- The copy of a child of a kept node is kept. -/
theorem keep_up {n u : Nat} {p : Fin m' × Nat} (h : keep P η n = some p)
    (hp : P.prnt (.inr p.2) = .inl u) : keep P η (cpy m' p.1 u) = some (p.1, u) :=
  keep_cpy P η (nodeRoot_up (of_keep P η h).2 hp)

/-- What is kept lies below `(m' + 1)` times a bound on the nodes. -/
theorem lt_of_keep {n B : Nat} {p : Fin m' × Nat} (h : keep P η n = some p)
    (hB : ∀ v, P.ctrl v ≠ none → v < B) : n < (m' + 1) * B := by
  rw [(of_keep P η h).1]
  exact cpy_lt p.1 (hB _ (keep_node P η h))

end Keep

/-! ## The place graph of the instance -/

/-- A parent in `P`, read in the copy `j`: the node `u` is the copy of `u`
    in `j`, a root is the root `j`. -/
def liftc {m m' : Nat} (j : Fin m') : Nat ⊕ Fin m → Nat ⊕ Fin m'
  | .inl u => .inl (cpy m' j u)
  | .inr _ => .inr j

section Place

variable {m m' : Nat} (P : PlG S 0 m) (η : Fin m' → Fin m)

/-- The controls of the instance: a copy has the control of its node. -/
def instCtrl (n : Nat) : Option Ctrl := (keep P η n).bind fun p => P.ctrl p.2

/-- The parents of the instance: a copy has the copy of its node's parent. -/
def instPrnt : Fin 0 ⊕ Nat → Nat ⊕ Fin m'
  | .inl s => s.elim0
  | .inr n => match keep P η n with
    | some p => liftc p.1 (P.prnt (.inr p.2))
    | none => .inl n

/-- A kept copy has the control of its node. -/
theorem instCtrl_of_keep {n : Nat} {p : Fin m' × Nat} (h : keep P η n = some p) :
    instCtrl P η n = P.ctrl p.2 :=
  congrArg (fun o : Option (Fin m' × Nat) => Option.bind o fun q => P.ctrl q.2) h

/-- What is not kept is not a node. -/
theorem instCtrl_of_none {n : Nat} (h : keep P η n = none) : instCtrl P η n = none :=
  congrArg (fun o : Option (Fin m' × Nat) => Option.bind o fun q => P.ctrl q.2) h

/-- A kept copy has its node's parent, read in the copy. -/
theorem instPrnt_of_keep {n : Nat} {p : Fin m' × Nat} (h : keep P η n = some p) :
    instPrnt P η (.inr n) = liftc p.1 (P.prnt (.inr p.2)) := by
  show (match keep P η n with | some p => _ | none => _) = _
  rw [h]

/-- What is not kept is its own parent (junk). -/
theorem instPrnt_of_none {n : Nat} (h : keep P η n = none) : instPrnt P η (.inr n) = .inl n := by
  show (match keep P η n with | some p => _ | none => _) = _
  rw [h]

/-- A node of the instance is kept. -/
theorem keep_of_ctrl {n : Nat} (h : instCtrl P η n ≠ none) : ∃ p, keep P η n = some p := by
  cases hk : keep P η n with
  | none => exact absurd (instCtrl_of_none P η hk) h
  | some p => exact ⟨p, rfl⟩

/-- A node parent in the instance is the copy of a node parent. -/
theorem instPrnt_eq_inl {n u : Nat} {p : Fin m' × Nat} (hk : keep P η n = some p)
    (h : instPrnt P η (.inr n) = .inl u) :
    ∃ u', P.prnt (.inr p.2) = .inl u' ∧ u = cpy m' p.1 u' := by
  rw [instPrnt_of_keep P η hk] at h
  cases hp : P.prnt (.inr p.2) with
  | inl u' =>
      rw [hp] at h
      exact ⟨u', rfl, (Sum.inl.inj h).symm⟩
  | inr r =>
      rw [hp] at h
      exact nomatch h

/-- **The place graph of the instance** `η̄(P) : 0 → m'` (TR-580 Def 9.18):
    its region `j` a copy of the region `η j` of `P`. -/
def instP : PlG S 0 m' where
  ctrl := instCtrl P η
  prnt := instPrnt P η
  bound := tightBound (instCtrl P η) ((m' + 1) * P.bound)
  bound_spec := tightBound_spec _ _ (fun n hn => by
    cases hk : keep P η n with
    | none => exact instCtrl_of_none P η hk
    | some p =>
        exact absurd hn (Nat.not_le_of_lt (lt_of_keep P η hk (fun v hv => PlG.lt_bound P hv))))
  bound_tight := tightBound_tight _ _
  junk := fun n hn => by
    cases hk : keep P η n with
    | none => exact instPrnt_of_none P η hk
    | some p => exact absurd ((instCtrl_of_keep P η hk).symm.trans hn) (keep_node P η hk)
  closed := by
    intro w u hw h
    cases w with
    | inl s => exact s.elim0
    | inr n =>
        obtain ⟨p, hk⟩ := keep_of_ctrl P η (hw n rfl)
        obtain ⟨u', hp, rfl⟩ := instPrnt_eq_inl P η hk h
        show instCtrl P η (cpy m' p.1 u') ≠ none
        rw [instCtrl_of_keep P η (keep_up P η hk hp)]
        exact P.closed (.inr p.2) u' (fun x e => by cases e; exact keep_node P η hk) hp
  acyclic := by
    obtain ⟨dd, hdd⟩ := P.acyclic
    refine ⟨fun n => dd (n / (m' + 1)), fun n u hn h => ?_⟩
    obtain ⟨p, hk⟩ := keep_of_ctrl P η hn
    obtain ⟨u', hp, rfl⟩ := instPrnt_eq_inl P η hk h
    show dd (cpy m' p.1 u' / (m' + 1)) < dd (n / (m' + 1))
    rw [cpy_div, (of_keep P η hk).1, cpy_div]
    exact hdd p.2 u' (keep_node P η hk) hp
  atomic := by
    intro w u c hw h hc
    cases w with
    | inl s => exact s.elim0
    | inr n =>
        obtain ⟨p, hk⟩ := keep_of_ctrl P η (hw n rfl)
        obtain ⟨u', hp, rfl⟩ := instPrnt_eq_inl P η hk h
        have hc' : P.ctrl u' = some c := (instCtrl_of_keep P η (keep_up P η hk hp)).symm.trans hc
        exact P.atomic (.inr p.2) u' c (fun x e => by cases e; exact keep_node P η hk) hp hc'

end Place

/-! ## The link graph of the instance -/

/-- A link of `d`, read in the instance: the edge `e` is `(m' + 1) e`, a
    name is kept. -/
def renE (m' : Nat) : Lk → Lk
  | .edge e => .edge ((m' + 1) * e)
  | .name y => .name y

/-- `portB` reads only the control of its node. -/
theorem portB_eq {c c' : Nat → Option Ctrl} {v v' : Nat} (h : c v = c' v') (i : Nat) :
    portB S c v i = portB S c' v' i := by
  unfold portB
  rw [h]

/-- Mapping keeps whether there is a value. -/
theorem isSome_map {α β : Type} (f : α → β) (o : Option α) : (o.map f).isSome = o.isSome := by
  cases o <;> rfl

section Link

variable {m m' : Nat} {Y : NSet} (P : PlG S 0 m) (η : Fin m' → Fin m)
  (L : LiG S NSet.empty Y)

/-- The edges of the instance: the edge `e` of `L` is `(m' + 1) e`. -/
def instEdge (m' : Nat) (L : LiG S NSet.empty Y) (n : Nat) : Bool :=
  decide (n % (m' + 1) = 0) && L.edge (n / (m' + 1))

/-- The links of the instance: a port of a copy is linked as in `L`. -/
def instLink : Pt → Option Lk
  | .name _ => none
  | .port n i => (keep P η n).bind fun p => (L.link (.port p.2 i)).map (renE m')

/-- The ports of a kept copy are linked as its node's. -/
theorem instLink_of_keep {n : Nat} {p : Fin m' × Nat} (h : keep P η n = some p) (i : Nat) :
    instLink P η L (.port n i) = (L.link (.port p.2 i)).map (renE m') :=
  congrArg (fun o : Option (Fin m' × Nat) => Option.bind o fun q => (L.link (.port q.2 i)).map (renE m')) h

/-- What is not kept has no ports. -/
theorem instLink_of_none {n : Nat} (h : keep P η n = none) (i : Nat) :
    instLink P η L (.port n i) = none :=
  congrArg (fun o : Option (Fin m' × Nat) => Option.bind o fun q => (L.link (.port q.2 i)).map (renE m')) h

/-- The edge `(m' + 1) e` of the instance is the edge `e` of `L`. -/
theorem instEdge_code (e : Nat) : instEdge m' L ((m' + 1) * e) = L.edge e := by
  show (decide ((m' + 1) * e % (m' + 1) = 0) && L.edge ((m' + 1) * e / (m' + 1))) = L.edge e
  rw [Nat.mul_mod_right, Nat.mul_div_cancel_left e (Nat.succ_pos m')]
  rfl

/-- **The link graph of the instance** `η̄(L) : ∅ → Y` (TR-580 Def 9.18):
    the ports of each copy linked as in `L`, the names and edges shared. -/
def instL (hc : P.ctrl = L.ctrl) : LiG S NSet.empty Y where
  ctrl := instCtrl P η
  edge := instEdge m' L
  link := instLink P η L
  bound := tightB (fun n => (instCtrl P η n).isSome || instEdge m' L n) ((m' + 1) * L.bound)
  bound_spec := tightB_spec _ _ (fun n hn => by
    have h₁ : instCtrl P η n = none := by
      cases hk : keep P η n with
      | none => exact instCtrl_of_none P η hk
      | some p =>
          refine absurd hn (Nat.not_le_of_lt (lt_of_keep P η hk (fun v hv => ?_)))
          exact L.lt_bound (L.supp_of_node (by rw [← hc]; exact hv))
    have h₂ : instEdge m' L n = false := by
      cases he : instEdge m' L n with
      | false => rfl
      | true =>
          obtain ⟨hz, hL⟩ := band_true he
          have hz' : n % (m' + 1) = 0 := of_decide_eq_true hz
          have e : n = (m' + 1) * (n / (m' + 1)) := by
            have := Nat.mod_add_div n (m' + 1)
            rw [hz', Nat.zero_add] at this
            exact this.symm
          refine absurd hn (Nat.not_le_of_lt ?_)
          rw [e]
          exact Nat.mul_lt_mul_of_pos_left (L.lt_bound (L.supp_of_edge hL)) (Nat.succ_pos m')
    show ((instCtrl P η n).isSome || instEdge m' L n) = false
    rw [h₁, h₂]
    rfl)
  bound_tight := tightB_tight _ _
  node_edge := fun n hn => by
    obtain ⟨p, hk⟩ := keep_of_ctrl P η hn
    have hz : ¬ n % (m' + 1) = 0 := by
      rw [(of_keep P η hk).1, cpy_mod]
      exact Nat.succ_ne_zero _
    show (decide (n % (m' + 1) = 0) && L.edge (n / (m' + 1))) = false
    rw [decide_eq_false hz]
    rfl
  dom_name := fun _ => rfl
  dom_port := fun n i => by
    cases hk : keep P η n with
    | none =>
        rw [instLink_of_none P η L hk i]
        exact (portB_eq (c' := fun _ => none) (v' := n) (instCtrl_of_none P η hk) i).symm
    | some p =>
        rw [instLink_of_keep P η L hk i, isSome_map, L.dom_port p.2 i]
        exact portB_eq ((congrFun hc p.2).symm.trans (instCtrl_of_keep P η hk).symm) i
  cod_edge := by
    intro q e h
    cases q with
    | name x => exact nomatch h
    | port n i =>
        cases hk : keep P η n with
        | none =>
            rw [instLink_of_none P η L hk i] at h
            exact nomatch h
        | some p =>
            rw [instLink_of_keep P η L hk i] at h
            cases hl : L.link (.port p.2 i) with
            | none =>
                rw [hl] at h
                exact nomatch h
            | some l =>
                rw [hl] at h
                cases l with
                | edge e' =>
                    have e₁ : (m' + 1) * e' = e := Lk.edge.inj (Option.some.inj h)
                    subst e₁
                    rw [instEdge_code]
                    exact L.cod_edge _ e' hl
                | name y => exact nomatch (Option.some.inj h)
  cod_name := by
    intro q y h
    cases q with
    | name x => exact nomatch h
    | port n i =>
        cases hk : keep P η n with
        | none =>
            rw [instLink_of_none P η L hk i] at h
            exact nomatch h
        | some p =>
            rw [instLink_of_keep P η L hk i] at h
            cases hl : L.link (.port p.2 i) with
            | none =>
                rw [hl] at h
                exact nomatch h
            | some l =>
                rw [hl] at h
                cases l with
                | edge e' => exact nomatch (Option.some.inj h)
                | name y' =>
                    have e₁ : y' = y := Lk.name.inj (Option.some.inj h)
                    subst e₁
                    exact L.cod_name _ y' hl

end Link

/-! ## Hardness -/

/-- **The instance of a hard ground place graph is hard**: its region `j`
    copies the region `η j`, which is not barren, and the copy of a
    non-atomic node has the copies of that node's children. -/
theorem instP_hard {m m' : Nat} {P : PlG S 0 m} (η : Fin m' → Fin m) (h : P.Hard) :
    (instP P η).Hard := by
  refine ⟨fun j hb => h.1 (η j) (fun w hw hp => ?_), fun n c hc ha hb => ?_⟩
  · cases w with
    | inl s => exact s.elim0
    | inr v =>
        have hv := hw v rfl
        have hk := keep_cpy P η (nodeRoot_eq hv (.here hp))
        refine hb (.inr (cpy m' j v)) (fun x e => ?_) ?_
        · cases e
          show instCtrl P η (cpy m' j v) ≠ none
          rw [instCtrl_of_keep P η hk]
          exact hv
        · show instPrnt P η (.inr (cpy m' j v)) = .inr j
          rw [instPrnt_of_keep P η hk, hp]
          rfl
  · have hc' : instCtrl P η n = some c := hc
    obtain ⟨p, hk⟩ := keep_of_ctrl P η (by rw [hc']; exact fun h' => nomatch h')
    have hP : P.ctrl p.2 = some c := (instCtrl_of_keep P η hk).symm.trans hc'
    refine h.2 p.2 c hP ha (fun w hw hp => ?_)
    cases w with
    | inl s => exact s.elim0
    | inr u =>
        have hu := hw u rfl
        have hk' := keep_cpy P η (nodeRoot_down hu hp (of_keep P η hk).2)
        refine hb (.inr (cpy m' p.1 u)) (fun x e => ?_) ?_
        · cases e
          show instCtrl P η (cpy m' p.1 u) ≠ none
          rw [instCtrl_of_keep P η hk']
          exact hu
        · show instPrnt P η (.inr (cpy m' p.1 u)) = .inl n
          rw [instPrnt_of_keep P η hk', hp, (of_keep P η hk).1]
          rfl

/-! ## Translation -/

section Tr

variable {m m' : Nat} (P : PlG S 0 m) (η : Fin m' → Fin m) (π : Perm)

/-- A copy kept in the instance of `π • P` is the translate of one kept in
    the instance of `P`. -/
theorem keep_tr_some {n : Nat} {p : Fin m' × Nat} (h : keep (P.tr π) η n = some p) :
    keep P η ((liftPerm m' π).g n) = some (p.1, π.g p.2) := by
  obtain ⟨e, hr⟩ := of_keep (P.tr π) η h
  rw [e, liftPerm_g_cpy]
  rw [nodeRoot_tr] at hr
  exact keep_cpy P η hr

/-- A copy kept in the instance of `P` is translated to one kept in the
    instance of `π • P`. -/
theorem keep_tr_of_some {n : Nat} {p : Fin m' × Nat} (h : keep P η n = some p) :
    keep (P.tr π) η ((liftPerm m' π).f n) = some (p.1, π.f p.2) := by
  obtain ⟨e, hr⟩ := of_keep P η h
  rw [e, liftPerm_f_cpy]
  refine keep_cpy (P.tr π) η ?_
  rw [nodeRoot_tr, π.gf]
  exact hr

/-- What the instance of `π • P` does not keep, that of `P` does not keep
    either. -/
theorem keep_tr_none {n : Nat} (h : keep (P.tr π) η n = none) :
    keep P η ((liftPerm m' π).g n) = none := by
  cases hk : keep P η ((liftPerm m' π).g n) with
  | none => rfl
  | some q =>
      have := keep_tr_of_some P η π hk
      rw [(liftPerm m' π).fg, h] at this
      exact nomatch this

/-- The controls of the instance commute with translation. -/
theorem instCtrl_tr (n : Nat) :
    instCtrl (P.tr π) η n = instCtrl P η ((liftPerm m' π).g n) := by
  cases hk : keep (P.tr π) η n with
  | none => rw [instCtrl_of_none _ η hk, instCtrl_of_none P η (keep_tr_none P η π hk)]
  | some p =>
      exact (instCtrl_of_keep _ η hk).trans (instCtrl_of_keep P η (keep_tr_some P η π hk)).symm

/-- A parent read in a copy, then renamed. -/
theorem liftc_rename (j : Fin m') (x : Nat ⊕ Fin m) :
    liftc j (PlG.rename π x) = PlG.rename (liftPerm m' π) (liftc j x) := by
  cases x with
  | inl u => exact congrArg Sum.inl (liftPerm_f_cpy π j u).symm
  | inr r => rfl

/-- **Instantiation commutes with translation, place graphs.** -/
theorem instP_tr : instP (P.tr π) η = (instP P η).tr (liftPerm m' π) := by
  apply PlG.ext
  · funext n
    exact instCtrl_tr P η π n
  · funext w
    cases w with
    | inl s => exact s.elim0
    | inr n =>
        show instPrnt (P.tr π) η (.inr n) =
          PlG.rename (liftPerm m' π) (instPrnt P η (.inr ((liftPerm m' π).g n)))
        cases hk : keep (P.tr π) η n with
        | none =>
            rw [instPrnt_of_none _ η hk, instPrnt_of_none P η (keep_tr_none P η π hk)]
            show Sum.inl n = Sum.inl ((liftPerm m' π).f ((liftPerm m' π).g n))
            rw [(liftPerm m' π).fg]
        | some p =>
            rw [instPrnt_of_keep _ η hk, instPrnt_of_keep P η (keep_tr_some P η π hk)]
            exact liftc_rename π p.1 _

/-- A link of `L` read in the instance, then renamed. -/
theorem renE_rename (o : Option Lk) :
    (LiG.renameL π o).map (renE m') = LiG.renameL (liftPerm m' π) (o.map (renE m')) := by
  cases o with
  | none => rfl
  | some l =>
      cases l with
      | edge e => exact congrArg (fun x => some (Lk.edge x)) (liftPerm_f_edge m' π e).symm
      | name y => rfl

/-- **Instantiation commutes with translation, link graphs.** -/
theorem instL_tr {Y : NSet} (L : LiG S NSet.empty Y) (hc : P.ctrl = L.ctrl)
    (hc' : (P.tr π).ctrl = (L.tr π).ctrl) :
    instL (P.tr π) η (L.tr π) hc' = (instL P η L hc).tr (liftPerm m' π) := by
  apply LiG.ext
  · funext n
    exact instCtrl_tr P η π n
  · funext n
    show (decide (n % (m' + 1) = 0) && (L.tr π).edge (n / (m' + 1))) =
      (decide ((liftPerm m' π).g n % (m' + 1) = 0) && L.edge ((liftPerm m' π).g n / (m' + 1)))
    rw [liftPerm_g_mod, liftPerm_g_div]
    rfl
  · funext q
    cases q with
    | name x => rfl
    | port n i =>
        show instLink (P.tr π) η (L.tr π) (.port n i) =
          LiG.renameL (liftPerm m' π) (instLink P η L (.port ((liftPerm m' π).g n) i))
        cases hk : keep (P.tr π) η n with
        | none =>
            rw [instLink_of_none _ η _ hk, instLink_of_none P η L (keep_tr_none P η π hk)]
            rfl
        | some p =>
            rw [instLink_of_keep _ η _ hk, instLink_of_keep P η L (keep_tr_some P η π hk)]
            exact renE_rename π _

end Tr

end Inst

open Inst

/-! ## The instance of a bigraph -/

namespace Big

/-- **The instance** `η̄(d)` of a ground bigraph `d : ⟨m, Y⟩` along an
    instantiation `η : m' → m` (TR-580 Def 9.18, pure; Milner Def 8.3):
    its region `j` a copy of the region `η j` of `d` on fresh nodes, every
    copy's ports linked as in `d`. -/
def inst {m m' : Nat} {Y : NSet} (η : Fin m' → Fin m) (d : Big S Face.origin ⟨m, Y⟩) :
    Big S Face.origin ⟨m', Y⟩ :=
  ⟨instP d.P η, instL d.P η d.L d.ctrl_eq, rfl⟩

/-- **A copy is a node of the instance, with the control of its node.** -/
theorem inst_ctrl_cpy {m m' : Nat} {Y : NSet} (η : Fin m' → Fin m)
    (d : Big S Face.origin ⟨m, Y⟩) {j : Fin m'} {v : Nat} (h : nodeRoot d.P v = some (η j)) :
    (inst η d).P.ctrl (cpy m' j v) = d.P.ctrl v :=
  instCtrl_of_keep d.P η (keep_cpy d.P η h)

/-- **A copy has the copy of its node's parent as its parent.** -/
theorem inst_prnt_cpy {m m' : Nat} {Y : NSet} (η : Fin m' → Fin m)
    (d : Big S Face.origin ⟨m, Y⟩) {j : Fin m'} {v : Nat} (h : nodeRoot d.P v = some (η j)) :
    (inst η d).P.prnt (.inr (cpy m' j v)) = liftc j (d.P.prnt (.inr v)) :=
  instPrnt_of_keep d.P η (keep_cpy d.P η h)

/-- **The ports of a copy are linked as those of its node**, to the same
    names and the same edges. -/
theorem inst_link_cpy {m m' : Nat} {Y : NSet} (η : Fin m' → Fin m)
    (d : Big S Face.origin ⟨m, Y⟩) {j : Fin m'} {v : Nat} (h : nodeRoot d.P v = some (η j))
    (i : Nat) : (inst η d).L.link (.port (cpy m' j v) i) = (d.L.link (.port v i)).map (renE m') :=
  instLink_of_keep d.P η d.L (keep_cpy d.P η h) i

/-- **Every node of the instance is a copy** of a node of `d` in the copy
    `j`, lying in the region `η j`. -/
theorem inst_node {m m' : Nat} {Y : NSet} (η : Fin m' → Fin m) (d : Big S Face.origin ⟨m, Y⟩)
    {n : Nat} (h : (inst η d).P.ctrl n ≠ none) :
    ∃ j v, n = cpy m' j v ∧ nodeRoot d.P v = some (η j) := by
  obtain ⟨p, hk⟩ := keep_of_ctrl d.P η h
  exact ⟨p.1, p.2, of_keep d.P η hk⟩

/-- **Instantiation commutes with translation**: translating the parameter
    by `π` translates the instance by `π` acting on what each number stands
    for. -/
theorem inst_tr {m m' : Nat} {Y : NSet} (η : Fin m' → Fin m) (d : Big S Face.origin ⟨m, Y⟩)
    (π : Perm) : inst η (d.tr π) = (inst η d).tr (liftPerm m' π) :=
  ext (instP_tr d.P η π) (instL_tr d.P η π d.L d.ctrl_eq (d.tr π).ctrl_eq)

/-- **Instantiation respects support equivalence** (TR-580 Def 9.18: the
    instance is determined up to support translation): the instance of a
    translate of the instance. -/
theorem inst_suppEquiv {m m' : Nat} {Y : NSet} (η : Fin m' → Fin m)
    (d : Big S Face.origin ⟨m, Y⟩) (π : Perm) : ∃ σ, (inst η d).tr σ = inst η (d.tr π) :=
  ⟨liftPerm m' π, (inst_tr η d π).symm⟩

end Big

namespace BigH

/-- **The instance of a hard ground bigraph**, hard (`instP_hard`). -/
def inst {m m' : Nat} {Y : NSet} (η : Fin m' → Fin m) (d : BigH S Face.origin ⟨m, Y⟩) :
    BigH S Face.origin ⟨m', Y⟩ :=
  ⟨Big.inst η d.big, instP_hard η d.hard⟩

/-- **Instantiation of hard bigraphs commutes with translation.** -/
theorem inst_tr {m m' : Nat} {Y : NSet} (η : Fin m' → Fin m) (d : BigH S Face.origin ⟨m, Y⟩)
    (π : Perm) : inst η (d.tr π) = (inst η d).tr (liftPerm m' π) :=
  ext (Big.inst_tr η d.big π)

end BigH

end Bigraph.Concrete

