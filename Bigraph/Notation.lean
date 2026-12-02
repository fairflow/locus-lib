/-
  Symbolic notation for bigraphs, and side conditions as classes.

  [BiCoq, §5.1] places the side conditions of the bigraph operators in
  type classes, so that Coq's instance search discharges them and no
  explicit proof has to be supplied.  The same device here: disjointness of two
  interfaces is the class `Apart`, BiCoq's `iToO` is the class `IToO`, and
  each operator takes its side conditions instance-implicitly.  The primed
  operators are the ordinary ones with the proofs found by search.

  Notation (scoped: `open Bigraph`):

      H ◦ G        composition                 comp H G
      G ⊗ H        tensor of bigraphs          tensor'
      I ⊗ᵢ J       tensor of interfaces        Iface.tensor'
      G ∥ H        parallel product (§6.1)     par'
      G ∣ H        merge product (§6.2)        mergeProd'
      G ⋅ H        nesting (§6.3)              nest
      𝟙 I          identity on I               id' _ I
      γ I J        symmetry γ_{I,J}            symmetry _ I J _ _
      𝟏            merge₀, the barren root     merge _ 0
      ε            the origin ⟨0,∅⟩            origin
      ⟪G⟫          G as an abstract bigraph    Abstract.mk G
      a ⊚ b        abstract composition        Abstract.comp a b (partial: Option)
      ⟦P⟧          the encoding of a process   printed for CCS.agent, CCSFull.agent and
                                               Pi.agentπ; not a way to write one

  Unexpanders print `Bg.tensor G H hI hJ` as `G ⊗ H`, `Iface.tensor I J h`
  as `I ⊗ᵢ J`, `Bg.id' S I` as `𝟙 I`, `Bg.symmetry S I J h h'` as `γ I J`
  and `Bg.merge S 0` as `𝟏`: the proofs and the signature are not part of
  what a message needs to show.  The symbols follow the notation table of
  the blueprint (`site/LocusBlueprint/Chapters/Notation.lean`).
-/
import Bigraph.Abstract

namespace Bigraph

open NameSet (Disjoint disjoint_comm union empty dunion)
open List (mem_append not_mem_nil append_assoc)

variable {Ctrl Name : Type}

/-- **Two interfaces with disjoint names** — the side condition of `⊗`. -/
class Apart (I J : Iface Name) : Prop where
  out : Disjoint I.names J.names

namespace Apart

open Iface (origin ofWidth tensor)

instance symm {I J : Iface Name} [Apart I J] : Apart J I := ⟨disjoint_comm out⟩

instance origin_left (I : Iface Name) : Apart origin I := ⟨fun _ h => absurd h not_mem_nil⟩

instance ofWidth_left (n : Nat) (I : Iface Name) : Apart (ofWidth n) I :=
  ⟨fun _ h => absurd h not_mem_nil⟩

instance empty_left (n : Nat) (I : Iface Name) : Apart ⟨n, ∅⟩ I :=
  ⟨fun _ h => absurd h not_mem_nil⟩

instance tensor_left {I J K : Iface Name} {h : Disjoint I.names J.names}
    [Apart I K] [Apart J K] : Apart (tensor I J h) K :=
  ⟨fun a ha hk => (mem_append.mp ha).elim (out a · hk) (out a · hk)⟩

instance tensor_right {I J K : Iface Name} {h : Disjoint I.names J.names}
    [Apart K I] [Apart K J] : Apart K (tensor I J h) :=
  ⟨fun a hk ha => (mem_append.mp ha).elim (out a hk) (out a hk)⟩

end Apart

open Apart (out)

/-- `I ⊗ᵢ J`, the disjointness found by search. -/
abbrev Iface.tensor' (I J : Iface Name) [Apart I J] : Iface Name := I.tensor J out

namespace Bg

open Iface (tensor')

variable {S : Sig Ctrl} [DecidableEq Name]
  {I J K I₁ J₁ I₂ J₂ I₃ J₃ : Iface Name}

/-- `G₀ ⊗ G₁`, both disjointness proofs found by search. -/
abbrev tensor' (G₀ : Bg S I₁ J₁) (G₁ : Bg S I₂ J₂) [Apart I₁ I₂] [Apart J₁ J₂] :
    Bg S (tensor' I₁ I₂) (tensor' J₁ J₂) :=
  tensor G₀ G₁ out out

/-- BiCoq's `iToO`, as a class. -/
class IToO (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) : Prop where
  out : ITO G₁ G₂

open IToO (out)

/-- `G₁ ∥ G₂`, `iToO` found by search.

    Elaborated WITHOUT the expected type, like `mergeProd'` and `nest'`.
    The outer face is `Iface.par J₁ J₂ = ⟨_, union J₁.names J₂.names⟩`; an
    expected face of the same shape (the inner face of a context such as
    `room ∥ 𝟙 (nm .x)`) would otherwise be unified with it argument by
    argument, fixing `J₁` and `J₂` from the context's factors instead of
    from `G₁` and `G₂`.  The factors fix them; the result is then checked
    against the expected type, which unfolds to the same set. -/
@[elab_without_expected_type]
abbrev par' (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) [IToO G₁ G₂] :
    Bg S (Iface.par I₁ I₂) (Iface.par J₁ J₂) :=
  par G₁ G₂ out

/-- `G₁ ∣ G₂`, `iToO` found by search; elaborated without the expected
    type, as `par'` is. -/
@[elab_without_expected_type]
abbrev mergeProd' (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) [IToO G₁ G₂] :
    Bg S (Iface.par I₁ I₂) ⟨1, union J₁.names J₂.names⟩ :=
  mergeProd G₁ G₂ out

/-- `nest` with the inner factor first, so that elaboration fixes the
    middle interface from it (see `nest_assoc`); elaborated without the
    expected type, as `par'` is. -/
@[elab_without_expected_type]
abbrev nest' {K : Iface Name} (G₂ : Bg S I J) (G₁ : Bg S ⟨J.width, ∅⟩ K) :
    Bg S I ⟨K.width, union K.names J.names⟩ :=
  nest G₁ G₂

namespace IToO

variable {G₁ : Bg S I₁ J₁} {G₂ : Bg S I₂ J₂} {G₃ : Bg S I₃ J₃}

/-- BiCoq's Eq. (1). -/
instance of_apart [Apart I₁ I₂] : IToO G₁ G₂ := ⟨ITO_of_disjoint Apart.out⟩

/-- BiCoq's lifting lemma, for `∥`… -/
instance par_left [IToO G₁ G₂] [IToO G₂ G₃] [IToO G₁ G₃] : IToO (par' G₁ G₂) G₃ :=
  ⟨ITO_par_left out out out⟩

instance par_right [IToO G₁ G₂] [IToO G₂ G₃] [IToO G₁ G₃] : IToO G₁ (par' G₂ G₃) :=
  ⟨ITO_par_right out out out⟩

/-- …and for `∣`. -/
instance merge_left [IToO G₁ G₂] [IToO G₂ G₃] [IToO G₁ G₃] : IToO (mergeProd' G₁ G₂) G₃ :=
  ⟨ITO_mergeProd_left out out out⟩

instance merge_right [IToO G₁ G₂] [IToO G₂ G₃] [IToO G₁ G₃] : IToO G₁ (mergeProd' G₂ G₃) :=
  ⟨ITO_mergeProd_right out out out⟩

end IToO

end Bg

open Bg Iface

scoped infixr:80 " ◦ " => comp
scoped infixr:70 " ⊗ " => Bg.tensor'
scoped infixr:70 " ⊗ᵢ " => Iface.tensor'
scoped infixl:65 " ∥ " => par'
scoped infixl:65 " ∣ " => mergeProd'
scoped notation:75 G₁:76 " ⋅ " G₂:75 => nest' G₂ G₁
scoped notation:max "𝟙 " I:max => id' _ I
scoped syntax:max "γ " term:max ppSpace term:max : term
scoped macro_rules | `(γ $I $J) => `(symmetry _ $I $J out out)
scoped notation "𝟏" => merge _ 0
scoped notation "ε" => origin
scoped notation "⟪" G "⟫" => Abstract.mk G
scoped infixr:80 " ⊚ " => Abstract.comp

/-- Print `Iface.tensor I J h` as `I ⊗ᵢ J`, as `Iface.tensor'` is printed:
    the disjointness proof is not part of what a message needs to show. -/
@[scoped app_unexpander Iface.tensor]
def unexpandIfaceTensor : Lean.PrettyPrinter.Unexpander
  | `($_ $I $J $_) => `($I ⊗ᵢ $J)
  | _ => throw ()

/-- Print `Bg.tensor G H hI hJ` as `G ⊗ H`, as `Bg.tensor'` is printed. -/
@[scoped app_unexpander Bg.tensor]
def unexpandTensor : Lean.PrettyPrinter.Unexpander
  | `($_ $G $H $_ $_) => `($G ⊗ $H)
  | _ => throw ()

/-- Print `Bg.id' S I` as `𝟙 I`. -/
@[scoped app_unexpander Bg.id']
def unexpandId : Lean.PrettyPrinter.Unexpander
  | `($_ $_ $I) => `(𝟙 $I)
  | _ => throw ()

/-- Print `Bg.symmetry S I J h h'` as `γ I J`. -/
@[scoped app_unexpander Bg.symmetry]
def unexpandSymmetry : Lean.PrettyPrinter.Unexpander
  | `($_ $_ $I $J $_ $_) => `(γ $I $J)
  | _ => throw ()

/-- Print `Bg.merge S 0`, the barren root, as `𝟏`. -/
@[scoped app_unexpander Bg.merge]
def unexpandBarren : Lean.PrettyPrinter.Unexpander
  | `($_ $_ 0) => `(𝟏)
  | _ => throw ()

/-- `⟦P⟧`, how the encoding of a process prints (`CCS.agent`,
    `CCSFull.agent`, `Pi.agentπ`).  It hides the names and the environment,
    which the statement shows elsewhere, so it is not a way to write an
    encoding: written, it is refused with a message. -/
scoped syntax:max "⟦" term "⟧" : term

scoped macro_rules
  | `(⟦$_⟧) => Lean.Macro.throwError
      "`⟦P⟧` is how an encoding prints; write `agent X ρ P h` (or `agentπ`, `CCS.agent`)"

/-- `I ⊗ᵢ (J ⊗ᵢ K)` and `(I ⊗ᵢ J) ⊗ᵢ K` are the same set: they are not the same
    list only because `+` and `++` do not associate by computation. -/
theorem sameIface_assoc [DecidableEq Name] (I J K : Iface Name) [Apart I J] [Apart I K]
    [Apart J K] : SameIface (I ⊗ᵢ (J ⊗ᵢ K)) ((I ⊗ᵢ J) ⊗ᵢ K) :=
  ⟨(Nat.add_assoc _ _ _).symm, fun _ => by simp only [Iface.tensor', Iface.tensor, dunion, append_assoc]⟩

end Bigraph
