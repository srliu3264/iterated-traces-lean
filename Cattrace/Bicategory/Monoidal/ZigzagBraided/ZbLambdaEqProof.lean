import Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbLambdaEq
import Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbThetaEqSnkAbstractB
import Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbThetaEqSnkAbstractC
import Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbThetaEqSnkAbstractD
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterSecond
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FullTurn.NuRVar
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm.RNuSplit
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxterMirror
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk
import Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkRegions

/-!
# `Λ₁ = Λ₂` proved (`zbLambdaEq`), and with it the middle region of the comparison of the two forms of ζ (`zbThetaEqSnk`)

Two theorems and seven private lemmas, proved, no `sorry` (proved by SHEAF G4 hand UD, 2026-12-02), in the namespace `Cattrace.ZigzagBraided`, over a symmetric weak
monoidal bicategory; three 0-cells, no event. Notation: `I` is the unit 0-cell, `U_Y` the identity 1-cell of `Y`, `b` the braiding and
`b_{(f,g)} = braidNat f g` its pseudonaturality cell, `ν` the syllepsis, `a`, `a•` the associator and its adjoint inverse, `L`, `R` the unitors and
`L•`, `R•` their adjoint inverses, `⊙` composition in diagrammatic order. `η`, `ε` are the unit `assocUnit` and the counit `assocCounit` of the
associator.

**The letters (ZC), (ζ-snk) and the steps.** (ZC) is the name of the proposition `ZbThetaEqSnk Y A X` of
`Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkRegions`, the middle region of the comparison of ζ built through the source with ζ built
through the sink: `ν_{Y,A⊗X}⁻¹` followed by `zbTheta A X Y` equals `ν_{Y⊗A,X}⁻¹` followed by `zbThetaSnk Y A X`, on three 0-cells (`zbTheta` of
`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`, `zbThetaSnk` of `Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`); (ζ-snk) is
that comparison. The proof of (ZC) has four steps: (a) (ZC) from an equation `Λ₁ = Λ₂` of two cells (`zcLambda₁ Y A X`, `zcLambda₂ Y A X` of
`Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbLambdaEq`), (b) `Λ₁` in a brick form `N₁`, (c) `Λ₂` in a brick form `N₂`, (d) `N₁ = N₂`. The declaration
docstrings below use these names.

* `zbLambdaEq Y A X : ZbLambdaEq Y A X` — `zcLambda₁ Y A X = zcLambda₂ Y A X`. Proof, from landed facts and the abstract lemmas of
  `Cattrace.ZbThetaEqSnkAbstract` at the cells of `(Y, A, X)`:
  **(b)** `hexRLastSolved_inv_eq_unit_hexRVar₁_inv`, `hexR_counit_form_without_frame`, `lambda₁_eq_brickForm` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbThetaEqSnkAbstractB`): `Λ₁` is `N₁` —
  `hexSVarFirst A X Y ▷ b_{Y⊗A,X}`, then `b_{(b_{A,Y}, U_X)}`, then `hexSVarLast A Y X`, `whiskerLeftEquivCounit A ν_{X,Y}` and `η_{A,X,Y}⁻¹`. It uses
  the modification axiom of the syllepsis `syllepsis_naturality (𝟙 X) (braid A Y)`, the landed `syllepsis_hexR_counit_form_var₁ X Y A`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FullTurn.NuRVar`), `syllepsis_symmetry_counit_form_right A X Y`
  (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms`) and the triangle identity `assocUnit_assocCounit_left X A Y`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles`).
  **(c)** `hexS_counit_form_without_inserted_counit`, `lambda₂_eq_brickForm` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbThetaEqSnkAbstractC`): `Λ₂` is `N₂` — `b_{A⊗X,Y} ◁ hexSVarLast Y A X`, then
  `b_{(b_{A,X}, U_Y)}⁻¹`, then `hexSVarFirst X A Y`, `whiskerRightEquivCounit ν_{X,Y} A` and `ε_{X,Y,A}`. It uses
  `syllepsis_naturality (braid A X) (𝟙 Y)`, the landed `syllepsis_hexS_counit_form_varFirst X A Y`
  (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm.RNuSplit`) and `syllepsis_symmetry_counit_form X A Y`
  (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms`).
  **(d)** `brick_between_hexS_frames`, `brickForm₁_eq_brickForm₂` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbThetaEqSnkAbstractD`): `N₁ = N₂`. It uses the landed
  `braid_kill_through_yangBaxter_second_eq A Y X` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterSecond`) with
  `breenFramedIsoMirror` (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxterMirror`) unfolded, whose frames are the hexagons `hexS A X Y`,
  `hexS Y A X` in their two variations, and the triangle identity `assocEquiv_right_triangle Y A X`
  (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms`).
* the seven private lemmas `zbHexR_inv_frame`, `hexRVar₁_inv_frame`, `zbHexRSnk_hom_frame`, `syllepsisHexSStrands_hom_frame`,
  `hexSVarFirst_hom_frame`, `hexSVarLast_hom_frame`, `hexSVarLast_inv_frame` — the definitions `zbHexR`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`), `zbHexRSnk` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`), `hexRVar₁`,
  `hexSVarFirst`, `hexSVarLast` (`Cattrace.Bicategory.Monoidal.Weak.Braided`), `syllepsisHexSStrands`
  (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms`) unfolded into the shape that the abstract lemmas take as hypotheses; each by unfolding
  and coherence.
* `zbThetaEqSnk Y A' X : ZbThetaEqSnk Y A' X` — (ZC), by `zbThetaEqSnk_of_lambdaEq` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbLambdaEq`) at
  `zbLambdaEq`.

**The class.** Everything binds `SymmetricMonoidalBicategoryWeak B`. The proof of `zbLambdaEq` uses the modification axiom of the syllepsis twice and
otherwise only the landed facts named above; `zbThetaEqSnk` adds the symmetry axiom through `zbThetaEqSnk_of_lambdaEq`.

**Source.** No document states them; the propositions are those of `Cattrace.Bicategory.Monoidal.ZigzagBraided.ZbLambdaEq` and
`Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkRegions`, unchanged.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ZigzagBraided

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `zbHexR Y X Z` inverted: `R⁻¹_{Y,X,Z}`, then the inverse unit of `a_{X,Z,Y}`. -/
private theorem zbHexR_inv_frame (Y X Z : B) :
    (zbHexR Y X Z).inv = 𝟙 _ ⊗≫ (hexR Y X Z).inv ▷ assocInv X Z Y ⊗≫
      (assoc Y X Z ≫ braid Y (X ⊗ Z)) ◁ (assocUnit X Z Y).inv ⊗≫ 𝟙 (assoc Y X Z ≫ braid Y (X ⊗ Z)) := by
  simp only [zbHexR, varSrcLast, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  bicategory

/-- `hexRVar₁ X Y Z` inverted: `R⁻¹_{X,Y,Z}`, the counit of `a_{X,Y,Z}`, the inverse unit of `a_{Y,Z,X}`. -/
private theorem hexRVar₁_inv_frame (X Y Z : B) :
    (hexRVar₁ X Y Z).inv = 𝟙 _ ⊗≫ assocInv X Y Z ◁ ((hexR X Y Z).inv ▷ assocInv Y Z X) ⊗≫
      (assocCounit X Y Z).hom ▷ (braid X (Y ⊗ Z) ≫ assoc Y Z X ≫ assocInv Y Z X) ⊗≫
      braid X (Y ⊗ Z) ◁ (assocUnit Y Z X).inv ⊗≫ 𝟙 (braid X (Y ⊗ Z)) := by
  simp only [hexRVar₁, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  bicategory

/-- `zbHexRSnk Y X Z`: the inverse counit of `a_{X,Z,Y}`, then `R_1(Y,X,Z)⁻¹`. -/
private theorem zbHexRSnk_hom_frame (Y X Z : B) :
    (zbHexRSnk Y X Z).hom = 𝟙 _ ⊗≫
      (assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z)) ◁ (assocCounit X Z Y).inv ⊗≫
      (hexRVar₁ Y X Z).inv ▷ assoc X Z Y ⊗≫ 𝟙 (braid Y (X ⊗ Z) ≫ assoc X Z Y) := by
  simp only [zbHexRSnk, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `syllepsisHexSStrands X Y Z`, its three kills in order: `ν_{X,Z} ⊗ U_Y`, the counit of `a_{X,Z,Y}`, `U_X ⊗ ν_{Y,Z}`. -/
private theorem syllepsisHexSStrands_hom_frame (X Y Z : B) :
    (syllepsisHexSStrands X Y Z).hom = 𝟙 _ ⊗≫
      ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) ◁
        ((whiskerRightEquivCounit (syllepsis X Z) Y).hom ▷ (assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y))) ⊗≫
      (𝟙 X ⊗ₘ braid Y Z) ◁ ((assocCounit X Z Y).hom ▷ (𝟙 X ⊗ₘ braid Z Y)) ⊗≫
      (whiskerLeftEquivCounit X (syllepsis Y Z)).hom := by
  simp only [syllepsisHexSStrands, compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `hexSVarFirst X Y Z`: the unit of `a_{X,Y,Z}`, then `S_{X,Y,Z}`. -/
private theorem hexSVarFirst_hom_frame (X Y Z : B) :
    (hexSVarFirst X Y Z).hom = 𝟙 _ ⊗≫ (assocUnit X Y Z).hom ▷ (braid (X ⊗ Y) Z ≫ assocInv Z X Y) ⊗≫
      assoc X Y Z ◁ (hexS X Y Z).hom ⊗≫
      𝟙 (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) := by
  simp only [hexSVarFirst, varSrcFirst, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- `hexSVarLast X Y Z`: the inverse counit of `a_{Z,X,Y}`, then `S_{X,Y,Z}`. -/
private theorem hexSVarLast_hom_frame (X Y Z : B) :
    (hexSVarLast X Y Z).hom = 𝟙 _ ⊗≫ (assocInv X Y Z ≫ braid (X ⊗ Y) Z) ◁ (assocCounit Z X Y).inv ⊗≫
      (hexS X Y Z).hom ▷ assoc Z X Y ⊗≫
      𝟙 ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y) := by
  simp only [hexSVarLast, varSrcLast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  bicategory

/-- `hexSVarLast X Y Z` inverted: `S⁻¹_{X,Y,Z}`, then the counit of `a_{Z,X,Y}`. -/
private theorem hexSVarLast_inv_frame (X Y Z : B) :
    (hexSVarLast X Y Z).inv = 𝟙 _ ⊗≫ (hexS X Y Z).inv ▷ assoc Z X Y ⊗≫
      (assocInv X Y Z ≫ braid (X ⊗ Y) Z) ◁ (assocCounit Z X Y).hom ⊗≫ 𝟙 (assocInv X Y Z ≫ braid (X ⊗ Y) Z) := by
  simp only [hexSVarLast, varSrcLast, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  bicategory

/-- **`Λ₁ = Λ₂`** (`ZbLambdaEq Y A X`): the abstract steps (b), (c), (d) at the letters of `(Y, A, X)`; module docstring. -/
theorem zbLambdaEq (Y A X : B) : ZbLambdaEq Y A X := by
  -- step (b)
  have tri5 := assocUnit_assocCounit_left X A Y
  have hZR := Cattrace.ZbThetaEqSnkAbstract.hexRLastSolved_inv_eq_unit_hexRVar₁_inv (hexR X A Y) (assocUnit A Y X) (assocUnit X A Y) (assocCounit X A Y)
    (zbHexR X A Y) (hexRVar₁ X A Y) (zbHexR_inv_frame X A Y) (hexRVar₁_inv_frame X A Y) tri5
  obtain ⟨Y', hY'⟩ : ∃ Y' : assoc A X Y ≫ (𝟙 A ⊗ₘ braid X Y) ≫ assocInv A Y X ≫ braid (A ⊗ Y) X ⟶
        (braid A X ⊗ₘ 𝟙 Y) ≫ assoc X A Y,
      Y' = 𝟙 _ ⊗≫ (assoc A X Y ≫ (𝟙 A ⊗ₘ braid X Y)) ◁ (hexSVarLast A Y X).hom ⊗≫
        assoc A X Y ◁ ((whiskerLeftEquivCounit A (syllepsis X Y)).hom ▷
          (assocInv A X Y ≫ (braid A X ⊗ₘ 𝟙 Y) ≫ assoc X A Y)) ⊗≫
        (assocUnit A X Y).inv ▷ ((braid A X ⊗ₘ 𝟙 Y) ≫ assoc X A Y) ⊗≫ 𝟙 ((braid A X ⊗ₘ 𝟙 Y) ≫ assoc X A Y) :=
    ⟨_, rfl⟩
  have hb1 := Cattrace.ZbThetaEqSnkAbstract.hexR_counit_form_without_frame (assocUnit X A Y) (assocCounit X A Y) (zbHexR X A Y) (hexRVar₁ X A Y)
    (hexSVarLast A Y X) (whiskerLeftEquivCounit A (syllepsis X Y)) (assocUnit A X Y)
    (whiskerRightEquivCounit (syllepsis X A) Y) (syllepsis X (A ⊗ Y)) Y' hY'
    (syllepsis_hexR_counit_form_var₁ X Y A) hZR tri5
  have hb := Cattrace.ZbThetaEqSnkAbstract.lambda₁_eq_brickForm (hexSVarFirst A X Y) (zbSyllepsisRight A X Y)
    (whiskerRightEquivCounit (syllepsis X A) Y) (zbHexR X A Y) (braidNat (𝟙 X) (braid A Y))
    (braidNat (braid A Y) (𝟙 X)) (syllepsis X (Y ⊗ A)) (syllepsis X (A ⊗ Y)) Y' hb1
    (SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality (𝟙 X) (braid A Y))
    (syllepsis_symmetry_counit_form_right A X Y)
  -- step (c)
  obtain ⟨W, hW⟩ : ∃ W : assocInv Y X A ≫ (braid Y X ⊗ₘ 𝟙 A) ≫ assoc X Y A ⟶
        braid Y (X ⊗ A) ≫ assoc X A Y ≫ (𝟙 X ⊗ₘ braid A Y),
      W = 𝟙 _ ⊗≫ (assocInv Y X A ≫ (braid Y X ⊗ₘ 𝟙 A) ≫ assoc X Y A) ◁ (zbSyllepsisLeft X Y A).inv ⊗≫
        (zbHexRSnk Y X A).hom ▷ (𝟙 X ⊗ₘ braid A Y) ⊗≫ 𝟙 (braid Y (X ⊗ A) ≫ assoc X A Y ≫ (𝟙 X ⊗ₘ braid A Y)) :=
    ⟨_, rfl⟩
  obtain ⟨Xc, hXc⟩ : ∃ Xc : braid (X ⊗ A) Y ≫ assocInv Y X A ≫ (braid Y X ⊗ₘ 𝟙 A) ≫ assoc X Y A ⟶
        assoc X A Y ≫ (𝟙 X ⊗ₘ braid A Y),
      Xc = 𝟙 _ ⊗≫ (hexSVarFirst X A Y).hom ▷ ((braid Y X ⊗ₘ 𝟙 A) ≫ assoc X Y A) ⊗≫
        (assoc X A Y ≫ (𝟙 X ⊗ₘ braid A Y) ≫ assocInv X Y A) ◁
          ((whiskerRightEquivCounit (syllepsis X Y) A).hom ▷ assoc X Y A) ⊗≫
        (assoc X A Y ≫ (𝟙 X ⊗ₘ braid A Y)) ◁ (assocCounit X Y A).hom ⊗≫
        𝟙 (assoc X A Y ≫ (𝟙 X ⊗ₘ braid A Y)) :=
    ⟨_, rfl⟩
  have hc1 := Cattrace.ZbThetaEqSnkAbstract.hexS_counit_form_without_inserted_counit (assocCounit X A Y) (hexRVar₁ Y X A) (zbHexRSnk Y X A) (syllepsis (X ⊗ A) Y)
    (hexSVarFirst X A Y) (syllepsisHexSStrands X A Y) (whiskerRightEquivCounit (syllepsis X Y) A) (assocCounit X Y A)
    (zbSyllepsisLeft X Y A) (whiskerLeftEquivCounit X (syllepsis A Y)) W Xc hW hXc (zbHexRSnk_hom_frame Y X A)
    (syllepsis_hexS_counit_form_varFirst X A Y) (syllepsisHexSStrands_hom_frame X A Y)
    (syllepsis_symmetry_counit_form X A Y)
  have hc := Cattrace.ZbThetaEqSnkAbstract.lambda₂_eq_brickForm (hexSVarLast Y A X) (zbSyllepsisLeft X Y A) (zbHexRSnk Y X A)
    (braidNat (𝟙 Y) (braid A X)) (braidNat (braid A X) (𝟙 Y)) (syllepsis (A ⊗ X) Y) (syllepsis (X ⊗ A) Y) W Xc hW hc1
    (SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality (braid A X) (𝟙 Y))
  -- step (d)
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : (𝟙 A ⊗ₘ braid X Y) ≫ assocInv A Y X ≫ (braid A Y ⊗ₘ 𝟙 X) ≫ braid (Y ⊗ A) X ⟶
        assocInv A X Y ≫ (braid A X ⊗ₘ 𝟙 Y) ≫ assoc X A Y ≫ (𝟙 X ⊗ₘ braid A Y),
      Q₁ = 𝟙 _ ⊗≫ ((𝟙 A ⊗ₘ braid X Y) ≫ assocInv A Y X) ◁ (braidNat (braid A Y) (𝟙 X)).hom ⊗≫
        (𝟙 A ⊗ₘ braid X Y) ◁ ((hexSVarLast A Y X).hom ▷ (𝟙 X ⊗ₘ braid A Y)) ⊗≫
        (whiskerLeftEquivCounit A (syllepsis X Y)).hom ▷
          (assocInv A X Y ≫ (braid A X ⊗ₘ 𝟙 Y) ≫ assoc X A Y ≫ (𝟙 X ⊗ₘ braid A Y)) ⊗≫
        𝟙 (assocInv A X Y ≫ (braid A X ⊗ₘ 𝟙 Y) ≫ assoc X A Y ≫ (𝟙 X ⊗ₘ braid A Y)) :=
    ⟨_, rfl⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂ : braid (A ⊗ X) Y ≫ (𝟙 Y ⊗ₘ braid A X) ≫ assocInv Y X A ≫ (braid Y X ⊗ₘ 𝟙 A) ⟶
        (braid A X ⊗ₘ 𝟙 Y) ≫ assoc X A Y ≫ (𝟙 X ⊗ₘ braid A Y) ≫ assocInv X Y A,
      Q₂ = 𝟙 _ ⊗≫ (braidNat (braid A X) (𝟙 Y)).inv ▷ (assocInv Y X A ≫ (braid Y X ⊗ₘ 𝟙 A)) ⊗≫
        (braid A X ⊗ₘ 𝟙 Y) ◁ ((hexSVarFirst X A Y).hom ▷ (braid Y X ⊗ₘ 𝟙 A)) ⊗≫
        ((braid A X ⊗ₘ 𝟙 Y) ≫ assoc X A Y ≫ (𝟙 X ⊗ₘ braid A Y) ≫ assocInv X Y A) ◁
          (whiskerRightEquivCounit (syllepsis X Y) A).hom ⊗≫
        𝟙 ((braid A X ⊗ₘ 𝟙 Y) ≫ assoc X A Y ≫ (𝟙 X ⊗ₘ braid A Y) ≫ assocInv X Y A) :=
    ⟨_, rfl⟩
  have hB : 𝟙 ((𝟙 A ⊗ₘ braid X Y) ≫ assocInv A Y X ≫ (braid A Y ⊗ₘ 𝟙 X) ≫ assoc Y A X ≫ (𝟙 Y ⊗ₘ braid A X) ≫
          assocInv Y X A ≫ (braid Y X ⊗ₘ 𝟙 A)) ⊗≫
        ((𝟙 A ⊗ₘ braid X Y) ≫ assocInv A Y X ≫ (braid A Y ⊗ₘ 𝟙 X)) ◁ (hexSVarFirst Y A X).inv ⊗≫
        Q₁ ▷ assocInv X Y A ⊗≫
        𝟙 (assocInv A X Y ≫ (braid A X ⊗ₘ 𝟙 Y) ≫ assoc X A Y ≫ (𝟙 X ⊗ₘ braid A Y) ≫ assocInv X Y A) =
      𝟙 ((𝟙 A ⊗ₘ braid X Y) ≫ assocInv A Y X ≫ (braid A Y ⊗ₘ 𝟙 X) ≫ assoc Y A X ≫ (𝟙 Y ⊗ₘ braid A X) ≫
          assocInv Y X A ≫ (braid Y X ⊗ₘ 𝟙 A)) ⊗≫
        (hexSVarLast A X Y).inv ▷ ((𝟙 Y ⊗ₘ braid A X) ≫ assocInv Y X A ≫ (braid Y X ⊗ₘ 𝟙 A)) ⊗≫
        assocInv A X Y ◁ Q₂ ⊗≫
        𝟙 (assocInv A X Y ≫ (braid A X ⊗ₘ 𝟙 Y) ≫ assoc X A Y ≫ (𝟙 X ⊗ₘ braid A Y) ≫ assocInv X Y A) := by
    have hbr := congrArg Iso.hom (braid_kill_through_yangBaxter_second_eq A Y X)
    simp only [breenFramedIsoMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv, Category.assoc] at hbr
    rw [hQ₁, hQ₂]
    refine Eq.trans ?_ (hbr.trans ?_) <;> bicategory
  have hG := Cattrace.ZbThetaEqSnkAbstract.brick_between_hexS_frames (hexS A X Y) (hexS Y A X) (assocUnit Y A X) (assocCounit Y A X)
    (hexSVarLast A X Y) (hexSVarFirst Y A X) Q₁ Q₂ (hexSVarLast_inv_frame A X Y) (hexSVarFirst_hom_frame Y A X)
    (assocEquiv_right_triangle Y A X) hB
  have hd := Cattrace.ZbThetaEqSnkAbstract.brickForm₁_eq_brickForm₂ (hexS A X Y) (hexS Y A X) (assocUnit A X Y) (assocCounit X Y A)
    (hexSVarFirst A X Y) (hexSVarLast Y A X) (braidNat (braid A Y) (𝟙 X)) (hexSVarLast A Y X)
    (whiskerLeftEquivCounit A (syllepsis X Y)) (braidNat (braid A X) (𝟙 Y)) (hexSVarFirst X A Y)
    (whiskerRightEquivCounit (syllepsis X Y) A) Y' Xc Q₁ Q₂ (hexSVarFirst_hom_frame A X Y)
    (hexSVarLast_hom_frame Y A X) hY' hXc hQ₁ hQ₂ hG
  exact Iso.ext (hb.trans (hd.trans hc.symm))

/-- **(ZC)**: the middle of (ζ-snk), event-free — `ν_{Y,A'⊗X}⁻¹` followed by `zbTheta A' X Y` is `ν_{Y⊗A',X}⁻¹` followed by
`zbThetaSnk Y A' X`. Three 0-cells, no event, no triangle 2-cell. -/
theorem zbThetaEqSnk (Y A' X : B) : ZbThetaEqSnk Y A' X :=
  zbThetaEqSnk_of_lambdaEq Y A' X (zbLambdaEq Y A' X)

end Cattrace.ZigzagBraided
