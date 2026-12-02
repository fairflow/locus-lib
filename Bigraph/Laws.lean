/-
  The laws of abstract bigraphs, in the notation of `Bigraph/Notation.lean`.

  Each statement is an equation between abstract bigraphs `⟪G⟫`.  Side
  conditions are instance arguments: `[Apart I J]` for disjoint names,
  `[IToO G H]` for BiCoq's `iToO`; the instances in `Notation.lean` supply
  every derived one (`Apart (I ⊗ᵢ J) K` from `Apart I K` and `Apart J K`,
  `IToO (G₁ ∥ G₂) G₃` by the lifting lemma, …).  Every proof is the
  corresponding theorem of `lean` or `Derived.lean`; nothing here
  is new mathematics, only the reading.
-/
import Bigraph.Notation

namespace Bigraph.Laws

open Bigraph Bg Abstract Apart IToO SupportEquiv

variable {Ctrl Name : Type} {S : Sig Ctrl}
  {I J K L I₀ J₀ K₀ I₁ J₁ K₁ I₂ J₂ I₃ J₃ : Iface Name}

/-! ## The spm axioms (BiCoq §2.3)

(C1) is not a theorem: `h ◦ g` typechecks exactly when `cod g = dom h`. -/

section Category
variable (f : Bg S I J) (g : Bg S J K) (h : Bg S K L)

theorem C2 : ⟪h ◦ (g ◦ f)⟫ = ⟪(h ◦ g) ◦ f⟫ := comp_assoc h g f
theorem C3_left : ⟪𝟙 J ◦ f⟫ = ⟪f⟫ := id_comp f
theorem C3_right : ⟪f ◦ 𝟙 I⟫ = ⟪f⟫ := comp_id f

end Category

variable [DecidableEq Name]

section Monoidal
variable (f : Bg S I₀ J₀) (g : Bg S I₁ J₁) (k : Bg S I₂ J₂)

theorem M1 [Apart I₀ I₁] [Apart I₀ I₂] [Apart I₁ I₂] [Apart J₀ J₁] [Apart J₀ J₂] [Apart J₁ J₂] :
    ⟪(f ⊗ g) ⊗ k⟫ = ⟪f ⊗ (g ⊗ k)⟫ :=
  tensor_assoc f g k out out out out out out

theorem M2_left : ⟪𝟙 ε ⊗ f⟫ = ⟪f⟫ := id_tensor f
theorem M2_right : ⟪f ⊗ 𝟙 ε⟫ = ⟪f⟫ := tensor_id f

end Monoidal

section Interchange
variable (A₀ : Bg S I₀ J₀) (B₀ : Bg S J₀ K₀) (A₁ : Bg S I₁ J₁) (B₁ : Bg S J₁ K₁)

theorem M3 [Apart I₀ I₁] [Apart J₀ J₁] [Apart K₀ K₁] :
    ⟪(B₀ ◦ A₀) ⊗ (B₁ ◦ A₁)⟫ = ⟪(B₀ ⊗ B₁) ◦ (A₀ ⊗ A₁)⟫ :=
  tensor_comp B₀ A₀ B₁ A₁ out out out

end Interchange

section Symmetry

theorem S1 : ⟪γ I ε⟫ = (⟪𝟙 I⟫ : Abstract S Name) := symmetry_origin I

theorem S2 [Apart I J] : ⟪γ J I ◦ γ I J⟫ = (⟪𝟙 (I ⊗ᵢ J)⟫ : Abstract S Name) :=
  symmetry_symmetry' I J out out

theorem S3 (f : Bg S I₀ I₁) (g : Bg S J₀ J₁) [Apart I₀ J₀] [Apart I₁ J₁] :
    ⟪γ I₁ J₁ ◦ (f ⊗ g)⟫ = ⟪(g ⊗ f) ◦ γ I₀ J₀⟫ :=
  symmetry_natural f g out out out out

/-- **(S4)**, in BiCoq's own form `γ_{I⊗J,K} = (γ_{I,K}⊗id_J)◦(id_I⊗γ_{J,K})`.
    The two factors meet at `(I⊗K)⊗J` and `I⊗(K⊗J)` — the same set, not the
    same list — so the composite is abstract composition `⊚`, which composes
    across such faces as BiCoq's does; it is partial, hence `some`. -/
theorem S4 [Apart I J] [Apart I K] [Apart J K] :
    (⟪γ I K ⊗ 𝟙 J⟫ ⊚ ⟪𝟙 I ⊗ γ J K⟫ : Option (Abstract S Name)) = some ⟪γ (I ⊗ᵢ J) K⟫ := by
  rw [comp_mk_same _ _ (sameIface_assoc I K J), symmetry_tensor I J K out out out]
  exact congrArg some (sound (compCongr (refl _)
    (compCongr (wiringCongr S (fun _ => rfl) (fun _ => rfl)) (refl _))))

end Symmetry

/-! ## Parallel product (BiCoq §6.1) -/

section Par
variable (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (G₃ : Bg S I₃ J₃)

theorem par_tensor [Apart I₁ I₂] [Apart J₁ J₂] : ⟪G₁ ∥ G₂⟫ = ⟪G₁ ⊗ G₂⟫ :=
  par_eq_tensor' G₁ G₂ out out

theorem par_unit_left : ⟪𝟙 ε ∥ G₁⟫ = ⟪G₁⟫ :=
  soundM (par_origin_left G₁)

theorem par_unit_right : ⟪G₁ ∥ 𝟙 ε⟫ = ⟪G₁⟫ :=
  soundM (par_origin_right G₁)

theorem par_assoc [IToO G₁ G₂] [IToO G₂ G₃] [IToO G₁ G₃] :
    ⟪(G₁ ∥ G₂) ∥ G₃⟫ = ⟪G₁ ∥ (G₂ ∥ G₃)⟫ :=
  par_assoc' G₁ G₂ G₃ out out out

end Par

/-! ## Merge product (BiCoq §6.2) -/

section Merge
variable (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (G₃ : Bg S I₃ J₃)

/-- `𝟏` is a unit for `∣` on a PRIME bigraph, one with a single root. -/
theorem merge_unit_left {Y : NameSet Name} (G : Bg S I ⟨1, Y⟩) : ⟪𝟏 ∣ G⟫ = ⟪G⟫ :=
  mergeProd_unit_left' G

theorem merge_unit_right {Y : NameSet Name} (G : Bg S I ⟨1, Y⟩) : ⟪G ∣ 𝟏⟫ = ⟪G⟫ :=
  mergeProd_unit_right' G

theorem merge_assoc [IToO G₁ G₂] [IToO G₂ G₃] [IToO G₁ G₃] :
    ⟪(G₁ ∣ G₂) ∣ G₃⟫ = ⟪G₁ ∣ (G₂ ∣ G₃)⟫ :=
  mergeProd_assoc' G₁ G₂ G₃ out out out

/-- `|` is commutative on AGENTS, which have no sites; in general the sites
    of `G₁ ∣ G₂` and `G₂ ∣ G₁` come in opposite orders. -/
theorem merge_comm {J₁ J₂ : Iface Name} (G₁ : Bg S ε J₁) (G₂ : Bg S ε J₂) :
    ⟪G₁ ∣ G₂⟫ = ⟪G₂ ∣ G₁⟫ :=
  mergeProd_comm' G₁ G₂

end Merge

/-! ## Nesting (BiCoq §6.3)

`G₁ ⋅ G₂` needs `G₁ : ⟨r₂, ∅⟩ → K` for `G₂ : I → ⟨r₂, o₂⟩` — BiCoq's side
conditions `i₁ = ∅ ∧ s₁ = r₂`, carried by the type. -/

section Nest

theorem nest_unit_left (G : Bg S I J) : ⟪𝟙 ⟨J.width, ∅⟩ ⋅ G⟫ = ⟪G⟫ :=
  nest_id_left' G

theorem nest_unit_right {s : Nat} (G : Bg S ⟨s, ∅⟩ K) : ⟪G ⋅ 𝟙 ⟨s, ∅⟩⟫ = ⟪G⟫ :=
  nest_id_right' G

theorem nest_assoc (G₁ : Bg S ⟨J₂.width, ∅⟩ K) (G₂ : Bg S ⟨J₃.width, ∅⟩ J₂) (G₃ : Bg S I J₃) :
    ⟪(G₁ ⋅ G₂) ⋅ G₃⟫ = ⟪G₁ ⋅ (G₂ ⋅ G₃)⟫ :=
  nest_assoc' G₁ G₂ G₃

end Nest

/-! ## The link axiom of TR-580 §10, which needs TR-580's quotient -/

/-- `/y ◦ y = id_ϵ`: close a name that nothing links to, and what is left is
    an idle edge, which abstract bigraphs forget.  BiCoq's ≏ alone refutes
    it (`not_setEquiv_closure_idle`). -/
theorem close_idle (y : Name) : ⟪closure S y ◦ subst S y ∅⟫ = (⟪𝟙 ε⟫ : Abstract S Name) :=
  closure_idle y

end Bigraph.Laws
