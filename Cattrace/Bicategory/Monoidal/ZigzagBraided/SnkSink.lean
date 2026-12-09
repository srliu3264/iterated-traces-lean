import Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkRegions
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen

/-!
# The sink pass of the comparison of the two forms of ζ: `sinkSlideUpEqSnk`

Three theorems, proved, no `sorry` (proved by SHEAF G4 hand UC, 2026-12-02), in the namespace `Cattrace.ZigzagBraided`, over a symmetric weak monoidal bicategory: a
0-cell `X` and a raw sink `e : W ⟶ I` (an arbitrary 1-cell; no triangle 2-cell enters). Notation: `I` is the unit 0-cell, `U_Y` the identity 1-cell of
`Y`, `b` the braiding and `b_{(f,g)} = braidNat f g` its pseudonaturality cell, `ν` the syllepsis, `a`, `a•` the associator and its adjoint inverse,
`L`, `R` the unitors and `L•`, `R•` their adjoint inverses, `⊙` composition in diagrammatic order. `u_X = braidUnitUIso X : b_{I,X} ⊙ R_X ≅ L_X`
(`Cattrace.Bicategory.Monoidal.BraidingUnit`) and `ζ_X = braidUnitZetaIso X : b_{X,I} ⊙ L_X ≅ R_X` (`Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`)
are the unit cells of the braiding.

**The letter (ZB).** It is the name that the statement module (`Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkRegions`) gives the
proposition `SinkSlideUpEqSnk X e`, the sink pass of the comparison (ζ-snk) of ζ built through the source with ζ built through the sink; the
declaration docstring below uses it.

* `braidUnitUIso_inv_eq X` — `u_X⁻¹` through the syllepsis at the unit: `u_X⁻¹ = λ⁻¹ ; (ν_{I,X}⁻¹ ▷ L_X) ; α ; (b_{I,X} ◁ ζ_X)`. It is the landed
  `syllepsis_unit_left_weak X` (`Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak`) solved for `u_X⁻¹`.
* `whiskerLeft_syllepsis_unit_inv_eq X e` — the modification axiom of the syllepsis at the 1-cell `(e, U_X)` (`syllepsis_naturality e (𝟙 X)`, with
  `syllepsisSrcNat` of `Cattrace.Bicategory.Monoidal.Weak.Sylleptic` and `compNat` of `Cattrace.Bicategory.Monoidal.Struct` unfolded) solved for
  `(e ⊗ U_X) ◁ ν_{I,X}⁻¹`: it is `ν_{W,X}⁻¹ ▷ (e ⊗ U_X)` followed by the inverses of the two pseudonaturality cells `b_{(U_X, e)}` and `b_{(e, U_X)}`,
  with unitors and associators between.
* `sinkSlideUpEqSnk X e : SinkSlideUpEqSnk X e` — (ZB): `sinkSlideUp e X` (`Cattrace.Bicategory.Monoidal.NecklaceMoves`) is `ν_{W,X}⁻¹` in front of
  `(e ⊗ U_X) ⊙ L_X` followed by `zbSnkGen X e` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen`) behind `b_{W,X}`. Proof: both cells are
  unfolded; `u_X⁻¹` is rewritten by the first theorem and `(e ⊗ U_X) ◁ ν_{I,X}⁻¹` by the second; one interchange (`whisker_exchange`) moves
  `b_{(e, U_X)}` past `ζ_X`; the pair `b_{(e, U_X)}⁻¹ ; b_{(e, U_X)}` cancels; coherence.

**The class.** The three theorems bind `SymmetricMonoidalBicategoryWeak B`. The proofs use the modification axiom of the syllepsis and the landed
`syllepsis_unit_left_weak`, and nothing else of the classes.

**Source.** No document states them; the proposition (ZB) is that of the statement module, unchanged.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ZigzagBraided

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `u_X⁻¹` through the syllepsis at the unit: `syllepsis_unit_left_weak X` solved for `u_X⁻¹` —
`L_X ⟹ U ⊙ L_X ⟹ (b_{I,X} ⊙ b_{X,I}) ⊙ L_X ⟹ b_{I,X} ⊙ (b_{X,I} ⊙ L_X) ⟹ b_{I,X} ⊙ R_X` by `ν_{I,X}⁻¹` and `ζ_X`. -/
theorem braidUnitUIso_inv_eq (X : B) :
    (braidUnitUIso X).inv =
      (λ_ (lunit X)).inv ≫ (syllepsis (unitObj B) X).inv ▷ lunit X ≫
        (α_ (braid (unitObj B) X) (braid X (unitObj B)) (lunit X)).hom ≫
        braid (unitObj B) X ◁ (braidUnitZetaIso X).hom := by
  have h : (α_ (braid (unitObj B) X) (braid X (unitObj B)) (lunit X)).hom ≫
        braid (unitObj B) X ◁ (braidUnitZetaIso X).hom ≫ (braidUnitUIso X).hom =
      (syllepsis (unitObj B) X).hom ▷ lunit X ≫ (λ_ (lunit X)).hom :=
    syllepsis_unit_left_weak X
  rw [← cancel_mono (braidUnitUIso X).hom, Iso.inv_hom_id]
  simp only [Category.assoc]
  rw [h, inv_hom_whiskerRight_assoc, Iso.inv_hom_id]

/-- The modification axiom of the syllepsis at the 1-cell `(e, U_X)`, `e : W ⟶ I`, solved for `(e ⊗ U_X) ◁ ν_{I,X}⁻¹`:
it is `ν_{W,X}⁻¹ ▷ (e ⊗ U_X)` followed by the two pseudonaturality cells of the braiding inverted. -/
theorem whiskerLeft_syllepsis_unit_inv_eq {W : B} (X : B) (e : W ⟶ unitObj B) :
    (e ⊗ₘ 𝟙 X) ◁ (syllepsis (unitObj B) X).inv =
      (ρ_ (e ⊗ₘ 𝟙 X)).hom ≫ (λ_ (e ⊗ₘ 𝟙 X)).inv ≫ (syllepsis W X).inv ▷ (e ⊗ₘ 𝟙 X) ≫
        (α_ (braid W X) (braid X W) (e ⊗ₘ 𝟙 X)).hom ≫ braid W X ◁ (braidNat (𝟙 X) e).inv ≫
        (α_ (braid W X) (𝟙 X ⊗ₘ e) (braid X (unitObj B))).inv ≫ (braidNat e (𝟙 X)).inv ▷ braid X (unitObj B) ≫
        (α_ (e ⊗ₘ 𝟙 X) (braid (unitObj B) X) (braid X (unitObj B))).hom := by
  have hN := SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality e (𝟙 X)
  simp only [syllepsisSrcNat, compNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at hN
  rw [← cancel_epi ((e ⊗ₘ 𝟙 X) ◁ (syllepsis (unitObj B) X).hom), whiskerLeft_hom_inv, reassoc_of% hN]
  simp only [hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc,
    hom_inv_whiskerRight_assoc, Iso.inv_hom_id]

/-- **(ZB), the sink pass**: `sinkSlideUp e X` is `ν_{W,X}⁻¹` before the sink followed by `zbSnkGen X e`. -/
theorem sinkSlideUpEqSnk {W : B} (X : B) (e : W ⟶ unitObj B) : SinkSlideUpEqSnk X e := by
  unfold SinkSlideUpEqSnk sinkSlideUp zbSnkGen
  apply Iso.ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = (e ⊗ₘ 𝟙 X) ◁ ((λ_ (lunit X)).inv ≫ (syllepsis (unitObj B) X).inv ▷ lunit X ≫
              (α_ (braid (unitObj B) X) (braid X (unitObj B)) (lunit X)).hom ≫
              braid (unitObj B) X ◁ (braidUnitZetaIso X).hom) ⊗≫
            (braidNat e (𝟙 X)).hom ▷ runit X ⊗≫ 𝟙 (braid W X ≫ (𝟙 X ⊗ₘ e) ≫ runit X) := by
        rw [braidUnitUIso_inv_eq]
        bicategory
    _ = 𝟙 ((e ⊗ₘ 𝟙 X) ≫ lunit X) ⊗≫ ((e ⊗ₘ 𝟙 X) ◁ (syllepsis (unitObj B) X).inv) ▷ lunit X ⊗≫
            (((e ⊗ₘ 𝟙 X) ≫ braid (unitObj B) X) ◁ (braidUnitZetaIso X).hom ≫
              (braidNat e (𝟙 X)).hom ▷ runit X) ⊗≫ 𝟙 (braid W X ≫ (𝟙 X ⊗ₘ e) ≫ runit X) := by
        bicategory
    _ = 𝟙 ((e ⊗ₘ 𝟙 X) ≫ lunit X) ⊗≫
            ((ρ_ (e ⊗ₘ 𝟙 X)).hom ≫ (λ_ (e ⊗ₘ 𝟙 X)).inv ≫ (syllepsis W X).inv ▷ (e ⊗ₘ 𝟙 X) ≫
              (α_ (braid W X) (braid X W) (e ⊗ₘ 𝟙 X)).hom ≫ braid W X ◁ (braidNat (𝟙 X) e).inv ≫
              (α_ (braid W X) (𝟙 X ⊗ₘ e) (braid X (unitObj B))).inv ≫ (braidNat e (𝟙 X)).inv ▷ braid X (unitObj B) ≫
              (α_ (e ⊗ₘ 𝟙 X) (braid (unitObj B) X) (braid X (unitObj B))).hom) ▷ lunit X ⊗≫
            ((braidNat e (𝟙 X)).hom ▷ (braid X (unitObj B) ≫ lunit X) ≫
              (braid W X ≫ (𝟙 X ⊗ₘ e)) ◁ (braidUnitZetaIso X).hom) ⊗≫ 𝟙 (braid W X ≫ (𝟙 X ⊗ₘ e) ≫ runit X) := by
        rw [whiskerLeft_syllepsis_unit_inv_eq, whisker_exchange]
    _ = 𝟙 ((e ⊗ₘ 𝟙 X) ≫ lunit X) ⊗≫ (syllepsis W X).inv ▷ ((e ⊗ₘ 𝟙 X) ≫ lunit X) ⊗≫
            braid W X ◁ (braidNat (𝟙 X) e).inv ▷ lunit X ⊗≫
            ((braidNat e (𝟙 X)).inv ▷ (braid X (unitObj B) ≫ lunit X) ≫
              (braidNat e (𝟙 X)).hom ▷ (braid X (unitObj B) ≫ lunit X)) ⊗≫
            (braid W X ≫ (𝟙 X ⊗ₘ e)) ◁ (braidUnitZetaIso X).hom ⊗≫ 𝟙 (braid W X ≫ (𝟙 X ⊗ₘ e) ≫ runit X) := by
        bicategory
    _ = 𝟙 ((e ⊗ₘ 𝟙 X) ≫ lunit X) ⊗≫ (syllepsis W X).inv ▷ ((e ⊗ₘ 𝟙 X) ≫ lunit X) ⊗≫
            braid W X ◁ (braidNat (𝟙 X) e).inv ▷ lunit X ⊗≫
            𝟙 ((braid W X ≫ (𝟙 X ⊗ₘ e)) ≫ braid X (unitObj B) ≫ lunit X) ⊗≫
            (braid W X ≫ (𝟙 X ⊗ₘ e)) ◁ (braidUnitZetaIso X).hom ⊗≫ 𝟙 (braid W X ≫ (𝟙 X ⊗ₘ e) ≫ runit X) := by
        rw [inv_hom_whiskerRight]
    _ = _ := by bicategory

end Cattrace.ZigzagBraided
