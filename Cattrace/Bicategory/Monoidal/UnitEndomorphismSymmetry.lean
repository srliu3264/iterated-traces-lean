import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Monoidal.Multiplication

/-!
# The Eckmann–Hilton multiplication and symmetry on `B(I, I)`

DAG node `def_unit_endomorphism_symmetry`. Let `B` be a monoidal bicategory (Campbell–Ponto,
Definition 6.3, `literature/iterated_traces-src/iterated_traces.tex` lines 961-983; `Cattrace.MonoidalBicategory`)
with unit 0-cell `I`, and let `T := B(I, I)` be the category of endomorphism 1-cells of `I`, a monoidal
category under `⊙ = ≫` with unit `U = 𝟙 I` (Mathlib's `EndMonoidal`, not imported by the convention of
this library: `I ⟶ I` is used as a plain category and `≫` is the paper's `⊙`). The paper takes the
symmetric monoidal structure of `T` for granted (Section 3 lines 422-432, Proposition 6.11 line 1086,
Theorem 6.18 line 1214); it is the Eckmann–Hilton structure of Cheng–Gurski, *The periodic table of
n-categories for low dimensions II* (`literature/cheng-gurski-degenerate-tricategories/src/degen2.tex`,
Theorem `degenmults` line 761 for the multiplication `φ(X, Y) = R ⊗ ((X ⊠ Y) ⊗ L^·)` and Proposition
`jsprop` line 751, Joyal–Street's braiding of a multiplication), transcribed to `B(I, I)`.

This module states the *data* of the node, every cell as the explicit composite the node writes:

* `unitEndTheta : R_I ≫ L^•_I ≅ 𝟙 (I ⊗ I)` and `unitEndTheta' : L^•_I ≫ R_I ≅ 𝟙 I`, the node's `θ`, `θ'`
  (the inverse unit and the counit of the adjunction `R_I ⊣ L^•_I` obtained from `L_I ⊣ L^•_I` by
  transport along `υ_I : L_I ≅ R_I`, `Cattrace.Bicategory.AdjunctionOfIsoLeft`);
* `unitEndMul : (I ⟶ I) × (I ⟶ I) ⥤ (I ⟶ I)`, the multiplication `φ`, `φ(X, Y) = L^•_I ≫ (X ⊗ₘ Y) ≫ R_I`,
  `φ(Γ, Δ) = L^•_I ◁ ((Γ ⊗ Δ) ▷ R_I)` (`unitEndMul_obj`, `unitEndMul_map`);
* `unitEndMulTensor X Y X' Y' : φ(X, Y) ≫ φ(X', Y') ≅ φ(X ≫ X', Y ≫ Y')`, the tensor constraint `φ_2`;
* `unitEndMulUnit : 𝟙 I ≅ φ(𝟙 I, 𝟙 I)`, the unit constraint `φ_0`;
* `unitEndMulLambda X : φ(𝟙 I, X) ≅ X` and `unitEndMulRho Y : φ(Y, 𝟙 I) ≅ Y`, the unit isomorphisms
  `λ^φ`, `ρ^φ`;
* `unitEndSymmetryIso X Y : X ≫ Y ≅ Y ≫ X` and its `hom`, `unitEndSymmetry X Y`, the symmetry `γ_{X,Y}`
  of `T`: Joyal–Street's composite `c^φ_{X,Y}` through `φ(X, Y)`.

Only the monoidal structure of `B` is used (`⊗`, `L`, `R`, their adjoint inverses, and `υ_I`); the
braiding of `B` enters the *proofs* about `γ` (DAG nodes `lem_unit_endomorphism_symmetric_monoidal`,
`lem_unit_endomorphism_braiding_comparison`), not the definition. The statements that these data form
a multiplication (`lem_unit_endomorphism_multiplication`, Mathlib's `Cattrace.Multiplication (I ⟶ I)`,
which needs the monoidal structure of `I ⟶ I` and the axioms) and that `γ` is a symmetric braiding
(`lem_unit_endomorphism_symmetric_monoidal`) are separate nodes and are not restated here; this module
provides only the components, all of them data, none of them `sorry`.

## Conventions

As in `Cattrace.Bicategory.Monoidal.Basic` and `Cattrace.Bicategory.Monoidal.UnitorsAgree`: composition
is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); `X ⊗ Y`, `f ⊗ₘ g` for the tensor product of 0-cells and
1-cells (`f ⊗ₘ g = tensor.map (f ×ₘ g)`), and `(tensorFun B).map₂ (Γ ×ₘ Δ)` is the node's `Γ ⊗ Δ` on
2-cells; the tensorator `χ = tensor.mapComp` and the unit constraint `ι = tensor.mapId` are in Mathlib's
directions (`map (f ≫ g) ≅ map f ≫ map g`, `map (𝟙 X) ≅ 𝟙 (obj X)`), so the node's `χ⁻¹`, `ι⁻¹` are
`(mapComp _ _).inv`, `(mapId _).inv`; `lunit I = L_I`, `runit I = R_I`, `lunitInv I = L^•_I`;
`lunitNat f : (𝟙 I ⊗ₘ f) ≫ lunit X' ≅ lunit X ≫ f` and `runitNat f : (f ⊗ₘ 𝟙 I) ≫ runit X' ≅ runit X ≫ f`
are the pseudonaturality 2-cells `L_f`, `R_f`; `unitApp (lunitEquiv B) I : 𝟙 (I ⊗ I) ≅ L_I ≫ L^•_I` and
`counitApp (lunitEquiv B) I : L^•_I ≫ L_I ≅ 𝟙 I` are `η_L`, `ε_L`; `unitorsAgreeIso : L_I ≅ R_I` is `υ_I`
(`Cattrace.Bicategory.Monoidal.UnitorsAgree`). The associator and unitors of `B` are written by name,
`Bicategory.associator`, `Bicategory.leftUnitor`, `Bicategory.rightUnitor`. Every composite below is
bracketed exactly as the node writes it, `L^• ⊙ ((X ⊗ Y) ⊙ R)` being `lunitInv I ≫ ((X ⊗ₘ Y) ≫ runit I)`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Cattrace.MonoidalBicategory

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- `θ : R_I ⊙ L^•_I ≅ 𝕌 = 𝟙 (I ⊗ I)`, the node's `θ := (υ⁻¹ ▷ L^•) ; η_L⁻¹`: `R ⊙ L^• ⇒ L ⊙ L^• ⇒ 𝕌`. It is
the inverse of the unit of the adjunction `R_I ⊣ L^•_I` transported from `L_I ⊣ L^•_I` along `υ_I`
(DAG node `lem_adjunction_of_iso_left`); it removes the pair `R ⊙ L^•` inside `φ_2` (G3's `ε''`). -/
def unitEndTheta : runit I ≫ lunitInv I ≅ 𝟙 (I ⊗ I) :=
  whiskerRightIso unitorsAgreeIso.symm (lunitInv I) ≪≫
    (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) I).symm

/-- `θ' : L^•_I ⊙ R_I ≅ U = 𝟙 I`, the node's `θ' := (L^• ◁ υ⁻¹) ; ε_L`: `L^• ⊙ R ⇒ L^• ⊙ L ⇒ U`, the counit of
the transported adjunction `R_I ⊣ L^•_I`; it is steps [2]-[4] of `ρ^φ`. -/
def unitEndTheta' : lunitInv I ≫ runit I ≅ 𝟙 I :=
  whiskerLeftIso (lunitInv I) unitorsAgreeIso.symm ≪≫
    Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I

/-- The value `φ(X, Y) := L^•_I ⊙ ((X ⊗ Y) ⊙ R_I)` of the multiplication on objects (node (1); Cheng–Gurski
`degenmults`, `R ⊗ ((X ⊠ Y) ⊗ L^·)` in their order): the 1-cell `I → I ⊗ I → I ⊗ I → I`; `X` is the lower
strand and `Y` the upper one of the paper's circuit diagrams. -/
abbrev unitEndMulObj (X Y : I ⟶ I) : I ⟶ I :=
  lunitInv I ≫ ((X ⊗ₘ Y) ≫ runit I)

/-- The multiplication `φ : T × T → T` of the node, as a functor: on objects `unitEndMulObj`, on 2-cells
`φ(Γ, Δ) := L^•_I ◁ ((Γ ⊗ Δ) ▷ R_I)`. It is the composite of the functor `(X, Y) ↦ X ⊗ₘ Y` on the
hom-category `(I, I) ⟶ (I, I)` of `B × B` (Mathlib's `PrelaxFunctor.mapFunctor` of `⊗`), postcomposition
with `R_I` and precomposition with `L^•_I` (`Bicategory.postcomp`, `Bicategory.precomp`), so that it is
a functor by Mathlib and its values are the node's composites by `rfl` (`unitEndMul_obj`, `unitEndMul_map`).
The product `T × T` is the product category of the hom-category `I ⟶ I` with itself, Cheng–Gurski's
`M × M` (with the componentwise monoidal structure when `T` is given its monoidal structure). -/
def unitEndMul : (I ⟶ I) × (I ⟶ I) ⥤ (I ⟶ I) :=
  (tensorFun B).mapFunctor (I, I) (I, I) ⋙ Bicategory.postcomp (I ⊗ I) (runit I) ⋙
    Bicategory.precomp I (lunitInv I)

@[simp] theorem unitEndMul_obj (X Y : I ⟶ I) :
    (unitEndMul (B := B)).obj (X, Y) = unitEndMulObj X Y := rfl

@[simp] theorem unitEndMul_map {X X' Y Y' : I ⟶ I} (Γ : X ⟶ X') (Δ : Y ⟶ Y') :
    (unitEndMul (B := B)).map ((Γ ×ₘ Δ) : (X, Y) ⟶ (X', Y')) =
      lunitInv I ◁ ((tensorFun B).map₂ (Γ ×ₘ Δ) ▷ runit I) := rfl

/-- `φ` applied to a pair of invertible 2-cells, as an isomorphism: `φ(e, e') = L^•_I ◁ ((e ⊗ e') ▷ R_I)`. -/
abbrev unitEndMulMapIso {X X' Y Y' : I ⟶ I} (e : X ≅ X') (e' : Y ≅ Y') :
    unitEndMulObj X Y ≅ unitEndMulObj X' Y' :=
  whiskerLeftIso (lunitInv I) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod e e')) (runit I))

/-- The tensor constraint `φ_2 : φ(X, Y) ⊙ φ(X', Y') ≅ φ(X ⊙ X', Y ⊙ Y')` of the node, the composite of its
five steps: [1] the associators of `B` carrying `(L^• ⊙ ((X ⊗ Y) ⊙ R)) ⊙ (L^• ⊙ ((X' ⊗ Y') ⊙ R))` to
`L^• ⊙ ((X ⊗ Y) ⊙ ((R ⊙ L^•) ⊙ ((X' ⊗ Y') ⊙ R)))`; [2] `θ` on the block `R ⊙ L^•`; [3] the left unitor of
`(X' ⊗ Y') ⊙ R`; [4] the inverse associator, giving `L^• ⊙ (((X ⊗ Y) ⊙ (X' ⊗ Y')) ⊙ R)`; [5] the inverse
tensorator `χ⁻¹_{(X,Y),(X',Y')} : (X ⊗ Y) ⊙ (X' ⊗ Y') ⇒ (X ⊙ X') ⊗ (Y ⊙ Y')` on that block (the
paper's interchange 2-cell). -/
def unitEndMulTensor (X Y X' Y' : I ⟶ I) :
    unitEndMulObj X Y ≫ unitEndMulObj X' Y' ≅ unitEndMulObj (X ≫ X') (Y ≫ Y') :=
  Bicategory.associator (lunitInv I) ((X ⊗ₘ Y) ≫ runit I) (unitEndMulObj X' Y') ≪≫
    whiskerLeftIso (lunitInv I)
      (Bicategory.associator (X ⊗ₘ Y) (runit I) (unitEndMulObj X' Y')) ≪≫
    whiskerLeftIso (lunitInv I) (whiskerLeftIso (X ⊗ₘ Y)
      (Bicategory.associator (runit I) (lunitInv I) ((X' ⊗ₘ Y') ≫ runit I)).symm) ≪≫
    whiskerLeftIso (lunitInv I) (whiskerLeftIso (X ⊗ₘ Y)
      (whiskerRightIso unitEndTheta ((X' ⊗ₘ Y') ≫ runit I))) ≪≫
    whiskerLeftIso (lunitInv I) (whiskerLeftIso (X ⊗ₘ Y)
      (Bicategory.leftUnitor ((X' ⊗ₘ Y') ≫ runit I))) ≪≫
    whiskerLeftIso (lunitInv I) (Bicategory.associator (X ⊗ₘ Y) (X' ⊗ₘ Y') (runit I)).symm ≪≫
    whiskerLeftIso (lunitInv I)
      (whiskerRightIso ((tensorFun B).mapComp (X ×ₘ Y) (X' ×ₘ Y')).symm (runit I))

/-- The unit constraint `φ_0 : U ≅ φ(U, U) = L^• ⊙ ((U ⊗ U) ⊙ R)` of the node, the composite of its four
steps: [1] `ε_L⁻¹ : U ⇒ L^• ⊙ L`; [2] `L^• ◁ υ`, giving `L^• ⊙ R`; [3] `L^• ◁ l_R⁻¹`, giving
`L^• ⊙ (𝕌 ⊙ R)`; [4] `L^• ◁ (ι⁻¹_{I,I} ▷ R)` with `ι⁻¹_{I,I} : 𝕌 ⇒ U ⊗ U` the inverse unit constraint of `⊗`. -/
def unitEndMulUnit : 𝟙 I ≅ unitEndMulObj (𝟙 I) (𝟙 I) :=
  (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I).symm ≪≫
    whiskerLeftIso (lunitInv I) unitorsAgreeIso ≪≫
    whiskerLeftIso (lunitInv I) (Bicategory.leftUnitor (runit I)).symm ≪≫
    whiskerLeftIso (lunitInv I) (whiskerRightIso ((tensorFun B).mapId (I, I)).symm (runit I))

/-- The left unit isomorphism `λ^φ_X : φ(U, X) = L^• ⊙ ((U ⊗ X) ⊙ R) ≅ X` of the node, the composite of
its five steps: [1] `L^• ◁ ((U ⊗ X) ◁ υ⁻¹)`, giving `L^• ⊙ ((U ⊗ X) ⊙ L)`; [2] `L^• ◁ L_X` with the
pseudonaturality 2-cell `L_X : (U ⊗ X) ⊙ L ⇒ L ⊙ X`; [3] the inverse associator, giving `(L^• ⊙ L) ⊙ X`;
[4] `ε_L ▷ X`, giving `U ⊙ X`; [5] `l_X`. -/
def unitEndMulLambda (X : I ⟶ I) : unitEndMulObj (𝟙 I) X ≅ X :=
  whiskerLeftIso (lunitInv I) (whiskerLeftIso (𝟙 I ⊗ₘ X) unitorsAgreeIso.symm) ≪≫
    whiskerLeftIso (lunitInv I) (lunitNat X) ≪≫
    (Bicategory.associator (lunitInv I) (lunit I) X).symm ≪≫
    whiskerRightIso (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I) X ≪≫
    Bicategory.leftUnitor X

/-- The right unit isomorphism `ρ^φ_Y : φ(Y, U) = L^• ⊙ ((Y ⊗ U) ⊙ R) ≅ Y` of the node, the composite of
its five steps: [1] `L^• ◁ R_Y` with the pseudonaturality 2-cell `R_Y : (Y ⊗ U) ⊙ R ⇒ R ⊙ Y`; [2]
`L^• ◁ (υ⁻¹ ▷ Y)`, giving `L^• ⊙ (L ⊙ Y)`; [3] the inverse associator; [4] `ε_L ▷ Y`; [5] `l_Y`. Steps
[2]-[4] are `θ' ▷ Y` up to the associator (the counit of the transported adjunction removes `L^• ⊙ R`). -/
def unitEndMulRho (Y : I ⟶ I) : unitEndMulObj Y (𝟙 I) ≅ Y :=
  whiskerLeftIso (lunitInv I) (runitNat Y) ≪≫
    whiskerLeftIso (lunitInv I) (whiskerRightIso unitorsAgreeIso.symm Y) ≪≫
    (Bicategory.associator (lunitInv I) (lunit I) Y).symm ≪≫
    whiskerRightIso (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I) Y ≪≫
    Bicategory.leftUnitor Y

/-- The symmetry `γ_{X,Y} : X ⊙ Y ≅ Y ⊙ X` of `T = B(I, I)` (node (2)), Joyal–Street's braiding of the
multiplication `φ` (Cheng–Gurski Proposition `jsprop`, degen2.tex line 751; DAG node
`joyal_street_prop_3`, `c^φ_{X,Y}` with `A := X`, `B := Y`, `⊗ := ⊙`), the composite through `φ(X, Y)`:
`X ⊙ Y ⇒ φ(X, U) ⊙ φ(U, Y)` by `(ρ^φ_X)⁻¹ ⊙ (λ^φ_Y)⁻¹` (the product of 2-cells of `T`,
`(Γ ▷ Y) ; (X' ◁ Δ)`), then `φ_2`, then `φ(r_X, l_Y)`, then `φ(l_X⁻¹, r_Y⁻¹)`, then `φ_2⁻¹`, then
`λ^φ_Y ⊙ ρ^φ_X`. In the paper's circuit diagrams: `Y` is lifted into the upper tensor slot while `X`
stays in the lower one, the two are slid past each other, and `Y` is lowered again on the left of `X`.
Its `hom` is `unitEndSymmetry X Y`; its inverse is the same composite read backwards (the node: `γ_{X,Y}`
is invertible, each factor being invertible). -/
def unitEndSymmetryIso (X Y : I ⟶ I) : X ≫ Y ≅ Y ≫ X :=
  whiskerRightIso (unitEndMulRho X).symm Y ≪≫
    whiskerLeftIso (unitEndMulObj X (𝟙 I)) (unitEndMulLambda Y).symm ≪≫
    unitEndMulTensor X (𝟙 I) (𝟙 I) Y ≪≫
    unitEndMulMapIso (Bicategory.rightUnitor X) (Bicategory.leftUnitor Y) ≪≫
    unitEndMulMapIso (Bicategory.leftUnitor X).symm (Bicategory.rightUnitor Y).symm ≪≫
    (unitEndMulTensor (𝟙 I) Y X (𝟙 I)).symm ≪≫
    whiskerRightIso (unitEndMulLambda Y) (unitEndMulObj X (𝟙 I)) ≪≫
    whiskerLeftIso Y (unitEndMulRho X)

/-- The symmetry 2-cell `γ_{X,Y} : X ⊙ Y ⇒ Y ⊙ X` of `T = B(I, I)` (DAG node `def_unit_endomorphism_symmetry`
(2)), the `hom` of `unitEndSymmetryIso`: the fixed 2-cell that is the symmetry `γ` of the value category
`T` of the umbra of Theorem 6.18 (Definition 5.3, `eq:big_square`) and of the traces of Lemma 5.2,
Theorem 5.5 and Theorem 1.1 in `B(I, I)`. -/
def unitEndSymmetry (X Y : I ⟶ I) : X ≫ Y ⟶ Y ≫ X :=
  (unitEndSymmetryIso X Y).hom

@[simp] theorem unitEndSymmetryIso_hom (X Y : I ⟶ I) :
    (unitEndSymmetryIso X Y).hom = unitEndSymmetry X Y := rfl

/-- `γ_{X,Y}` is invertible (with inverse `(unitEndSymmetryIso X Y).inv`). -/
instance unitEndSymmetry_isIso (X Y : I ⟶ I) : IsIso (unitEndSymmetry X Y) :=
  Iso.isIso_hom (unitEndSymmetryIso X Y)

end Cattrace.MonoidalBicategory
