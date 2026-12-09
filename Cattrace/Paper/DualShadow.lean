import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.ShadowEitherSideShadowUpper
import Cattrace.Paper.ShadowOfSymmetricMonoidalData

/-!
# The second shadow `⟨⟨−⟩⟩` of Theorem 6.18 is a shadow

DAG node `lem_dual_shadow` (G4). Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*,
proof of Theorem 6.18 (`literature/iterated_traces-src/iterated_traces.tex` lines 1244-1257: "Then
Proposition 6.11 implies there is a second shadow defined on `B(A, A)` as the bicategorical composition"
`E*`, the braiding, `M`, `C*`; PDF Figure 6.26 (B)): for a symmetric monoidal bicategory `B` with
2-dualizability data `D A = (A*, C_A, E_A, △_A, △_{A*}, C*_A, E*_A, ...)` chosen for every 0-cell `A`
(`Cattrace.TwoDualizableData A`, DAG node `def_2_dualizable`), the functors
`⟨⟨−⟩⟩_A = (D A).dsh : B(A, A) → B(I, I)`, `⟨⟨M⟩⟩ = E*_A ⊙ (b_{A*,A} ⊙ ((M ⊗ U_{A*}) ⊙ C*_A))`
(`Cattrace.Paper.PenumbraFunctorsB`, DAG node `def_penumbra_functors_B`), together with the isomorphisms
`θ'_{M,N} : ⟨⟨M ⊙ N⟩⟩ ≅ ⟨⟨N ⊙ M⟩⟩`, form a shadow on `B` valued in `B(I, I)` (Definition 2.12,
`Cattrace.ShadowStructure`).

## The route (the node's steps 1-5, fixed with the leads of G4 and G1)

The module is an instance, not a construction. The datum `(A*, E*_A, C*_A, △*_A, △*_{A*})` of
`def_triangle_star` (`Cattrace.Bicategory.Monoidal.TriangleStar`: `△*_A : U_A ≅ T*_A` on `U_A`, and the
mirror 2-cell `△*_{A*} : U_{A*} ≅ T*'_{A*}` on `U_{A*}`, both built by conjugation from `△_A`, `△_{A*}` and
the dual pairs `C ⊣ C*`, `E ⊣ E*`; `starOneDualizableData`) is an upper one-sided dualizability datum
for `A` with dual `A*`, `(D A).upperShadowDatum : ShadowDatum .upper A` (`Cattrace.Paper.ShadowEitherSide`,
DAG node `def_shadow_functor_either_side`: `E*_A : I → A* ⊗ A` in the role of `C'`, `C*_A : A ⊗ A* → I` in
the role of `E'`, `△*_A` the triangle 2-cell on `U_A`, `△*_{A*}` the second triangle 2-cell on `U_{A'}`,
whose typing `T' = L^•_{A*} ⊙ (E* ⊗ U_{A*}) ⊙ a ⊙ (U_{A*} ⊗ C*) ⊙ R_{A*}` is `T*'_{A*}` verbatim).
Proposition 6.11 for upper one-sided data (DAG node `lem_shadow_either_side`, upper side
`lem_shadow_either_side_upper`; `Cattrace.ShadowDatum.shadowStructureUpper` of
`Cattrace.Paper.ShadowEitherSideShadowUpper`) makes the upper shadow functors of these data, with the
upper shadow isomorphisms `θ^{up}` (`Cattrace.ShadowDatum.thetaUpper`: insert `△*_S` after `M`, the upper
rearrangement `γ^{up}`, remove `△*_R` before `M`; DAG node `def_shadow_isomorphism_either_side_upper`), a
shadow. The identification of the upper shadow functor of `(D A).upperShadowDatum` with `⟨⟨−⟩⟩_A` is the
identity: both are `E*_A ⊙ (b_{A*,A} ⊙ ((M ⊗ U_{A*}) ⊙ C*_A))` with the braiding before `M` and the same
whiskered 2-cells, bracketed from the right (`TwoDualizableData.dsh_eq_upper_shadowFunctor`, `rfl`); so the
node's `φ` is the identity, its step 4 (transport along `φ`) is void, and `θ' := θ^{up}` at these data.
Hence `dshShadowStructure D := shadowStructureUpper (fun A => (D A).upperShadowDatum)` has the type
`ShadowStructure (fun A => (D A).dsh)` by `rfl`: that is the node's claim.

The lower twin: `⟨−⟩_A = (D A).sh` (the shadow of Proposition 6.11 for the 1-dualizability part
`(D A).toOneDualizableData`, DAG node `prop_shadow`) with `θ = thetaLower` is a shadow,
`shShadowStructure D := ShadowOfSymmetricMonoidal.shadowStructure (fun A => (D A).toOneDualizableData)`
(`Cattrace.Paper.ShadowOfSymmetricMonoidalData`), again of type `ShadowStructure (fun A => (D A).sh)` by
`rfl` (`sh_eq_shadowFunctor`). Both are stated at the level of `TwoDualizableData`, the form in which the
umbra of Theorem 6.18 (`Cattrace.Umbra`, fields `shShadow`, `dshShadow`; DAG node `thm_monoidal_to_umbra`)
takes its two shadows.

## Status of `sorry`

This module adds no `sorry`. `shadowStructureUpper` rests on the upper axioms `thetaUpper_naturality_left/right`
(proved modulo `gammaMirror_natural`), `thetaUpper_hexagon`, `thetaUpper_leftUnitor`, `thetaUpper_rightUnitor`
(DAG nodes `lem_shadow_either_side_natural_upper`, `_assoc_upper`, `_unit_upper`, `_unit_left_upper`), some of
which are still `sorry` in their modules; `shadowStructure` likewise on the lower ones. The axioms carry those
`sorry`s until the nodes are proved.

Conventions: composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); `D A` is the paper's chosen
data `(A*, C_A, E_A, △_A, △_{A*})` with the right duals `(C*_A, I_C, P_C)`, `(E*_A, C_E, L_E)` (Definition 6.16,
condition (3)).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace.TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  (D : ∀ A : B, TwoDualizableData A)

/-- **The second shadow of Theorem 6.18** (DAG node `lem_dual_shadow`; Campbell–Ponto, proof of Theorem 6.18,
lines 1244-1257, Figure 6.26 (B)): the functors `⟨⟨−⟩⟩_A = (D A).dsh`, `⟨⟨M⟩⟩ = E*_A ⊙ b_{A*,A} ⊙ (M ⊗ U_{A*}) ⊙ C*_A`,
with the shadow isomorphisms `θ'_{M,N} = θ^{up}_{M,N}` of the upper data `(A*, E*_A, C*_A, △*_A, △*_{A*})`
(`thetaUpper (D R).upperShadowDatum (D S).upperShadowDatum M N`: insert `△*_S` after `M`, rearrange by the
upper `γ`, remove `△*_R` before `M`) form a shadow on `B` valued in `B(I, I)` (Definition 2.12,
`Cattrace.ShadowStructure`): Proposition 6.11 for upper one-sided data (`ShadowDatum.shadowStructureUpper`,
DAG nodes `lem_shadow_either_side`, `lem_shadow_either_side_upper`) at the data `(D A).upperShadowDatum`, whose
shadow functor is `(D A).dsh` by `rfl` (`dsh_eq_upper_shadowFunctor`): the identification `φ` of the node's
steps 3-4 is the identity. -/
def dshShadowStructure : ShadowStructure (fun A : B => (D A).dsh) :=
  ShadowDatum.shadowStructureUpper (fun A => (D A).upperShadowDatum)

/-- The shadow isomorphism `θ'` of the second shadow is `θ^{up}` at the upper data of `def_triangle_star`,
by definition (the node's `θ'_{M,N} := θ_{M,N}`, with `φ` the identity). -/
@[simp] theorem dshShadowStructure_θ {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (dshShadowStructure D).θ M N =
      ShadowDatum.thetaUpper (D R).upperShadowDatum (D S).upperShadowDatum M N :=
  rfl

/-- `dshShadowStructure D` is `shadowStructureUpper` at the upper data, as the same term (the two types
`ShadowStructure (fun A => (D A).dsh)` and `ShadowStructure (fun A => ((D A).upperShadowDatum).shadowFunctor)`
being the same by `dsh_eq_upper_shadowFunctor`). -/
theorem dshShadowStructure_eq :
    dshShadowStructure D = ShadowDatum.shadowStructureUpper (fun A => (D A).upperShadowDatum) :=
  rfl

/-- The second shadow of Theorem 6.18 as a bundled shadow on `B` valued in `B(I, I)` (`Cattrace.Shadow`):
the functors `⟨⟨−⟩⟩_A` with `dshShadowStructure D`. -/
def dshShadow : Shadow B (unitObj B ⟶ unitObj B) where
  sh A := (D A).dsh
  str := dshShadowStructure D

@[simp] theorem dshShadow_sh (A : B) : (dshShadow D).sh A = (D A).dsh := rfl

@[simp] theorem dshShadow_str : (dshShadow D).str = dshShadowStructure D := rfl

/-- **The first shadow of Theorem 6.18, at the level of the 2-dualizability data** (the lower twin of
`dshShadowStructure`; Proposition 6.11, DAG node `prop_shadow`, for the 1-dualizability parts
`(D A).toOneDualizableData = (A*, C_A, E_A, △_A, △_{A*})`): the functors `⟨−⟩_A = (D A).sh`,
`⟨M⟩ = C_A ⊙ (M ⊗ U_{A*}) ⊙ b_{A,A*} ⊙ E_A`, with the shadow isomorphisms `θ_{M,N} = thetaLower` of Figure 6.13,
form a shadow on `B` valued in `B(I, I)`: `ShadowOfSymmetricMonoidal.shadowStructure`
(`Cattrace.Paper.ShadowOfSymmetricMonoidalData`, i.e. `ShadowDatum.shadowStructure` at the lower data) at
`fun A => (D A).toOneDualizableData`, whose functor is `(D A).sh` by `rfl` (`sh_eq_shadowFunctor`,
`PenumbraFunctorsB.sh_eq_shadowOfSymmetricMonoidal_sh`). -/
def shShadowStructure : ShadowStructure (fun A : B => (D A).sh) :=
  ShadowOfSymmetricMonoidal.shadowStructure (fun A => (D A).toOneDualizableData)

/-- The shadow isomorphism of the first shadow is `thetaLower` at the lower data, by definition. -/
@[simp] theorem shShadowStructure_θ {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (shShadowStructure D).θ M N =
      ShadowDatum.thetaLower (D R).toOneDualizableData.toShadowDatum
        (D S).toOneDualizableData.toShadowDatum M N :=
  rfl

/-- `shShadowStructure D` is `ShadowOfSymmetricMonoidal.shadowStructure` at the 1-dualizability parts, as
the same term. -/
theorem shShadowStructure_eq :
    shShadowStructure D =
      ShadowOfSymmetricMonoidal.shadowStructure (fun A => (D A).toOneDualizableData) :=
  rfl

/-- The first shadow of Theorem 6.18 as a bundled shadow (`Cattrace.Shadow`): the functors `⟨−⟩_A` with
`shShadowStructure D`. -/
def shShadow : Shadow B (unitObj B ⟶ unitObj B) where
  sh A := (D A).sh
  str := shShadowStructure D

@[simp] theorem shShadow_sh (A : B) : (shShadow D).sh A = (D A).sh := rfl

@[simp] theorem shShadow_str : (shShadow D).str = shShadowStructure D := rfl

end Cattrace.TwoDualizableData

/-! ### The `rfl` bridge of `def_penumbra_functors_B` to `prop_shadow`'s functor

Moved here from `Cattrace.Paper.PenumbraFunctorsB` with the next in-place generalization set (G4 hand W6, 2026-11-13;
`coord/changes/three_block_canonical_defs.md`): that module's only use of `Cattrace.Paper.ShadowOfSymmetricMonoidalData`
was this lemma, and the data module's import closure (through `Cattrace.Paper.ShadowEitherSideShadow`) reaches the cast
proofs, which kept the cast-free `PenumbraFunctorsB` from being generalized to the weak class. Same name, same statement,
same proof; this module imports both sides. -/

namespace Cattrace.PenumbraFunctorsB

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  (data : ∀ A : B, TwoDualizableData A)

/-- `⟨−⟩_A` is G4's shadow functor `ShadowOfSymmetricMonoidal.sh` of the 1-dualizability parts of the
data, the functor of `prop_shadow`, as the same term. -/
theorem sh_eq_shadowOfSymmetricMonoidal_sh (A : B) :
    sh data A = ShadowOfSymmetricMonoidal.sh (fun A => (data A).toOneDualizableData) A := rfl

end Cattrace.PenumbraFunctorsB
