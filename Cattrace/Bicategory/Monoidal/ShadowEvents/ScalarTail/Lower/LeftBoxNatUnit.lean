import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.ScalarBoxLeftUnit
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.LeftBoxMate
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The unit square of the left scalar box at a 1-cell: the box read behind the left unitor is natural

One theorem over a fully weak monoidal bicategory, proved, no `sorry` (proved by SHEAF G2 hand FR for G4, 2026-12-02). Generic: a
1-cell `f : X ⟶ Y` and a scalar `s : I ⟶ I`; no datum, no braiding, no syllepsis, no triangle 2-cell of a duality.

`I` is the unit 0-cell, `U_W` the identity 1-cell, `L_W : I ⊗ W ⟶ W` the left unitor (`lunit W`), `L•_W` its adjoint inverse
(`lunitInv W`), `L_f : (U_I ⊗ f) ⊙ L_Y ≅ L_X ⊙ f` its pseudonaturality square (`lunitNat f`). The LEFT SCALAR BOX of `s` at `W` is the
1-cell `[s]_W = L•_W ⊙ (s ⊗ U_W) ⊙ L_W : W ⟶ W` (`scalarBoxL s`); it is central: `cL_f : [s]_X ⊙ f ≅ f ⊙ [s]_Y` (`scalarBoxLNat f s`: the
inverse of `L_f`, the inverse of the interchange of `s` and `f`, the inverse of the square of `L•` at `f`). The bare block `s ⊗ U_W` next
to `L_W` is read as a box behind `L_W` by the unit of `L ⊣ L•`: `β_W : (s ⊗ U_W) ⊙ L_W ≅ L_W ⊙ [s]_W` (`boxOfLunit W s`). The interchange
of two blocks on different tensor factors is `blockInterchange s f : (U_I ⊗ f) ⊙ (s ⊗ U_Y) ≅ (s ⊗ U_X) ⊙ (U_I ⊗ f)`.

* `boxOfLunit_scalarBoxLNat f s` — reading the bare block as a box behind `L_X` and then passing `f` as a box is passing `f` as a
  bare block: `β_X ▷ f`, then `L_X ◁ cL_f`, equals the inverse of `L_f` (behind `s ⊗ U_X`), the inverse of the interchange of `s` and `f`
  (in front of `L_Y`), `β_Y` (behind `U_I ⊗ f`), then `L_f` (in front of `[s]_Y`), with the associators of the bicategory between:
  2-cells `((s ⊗ U_X) ⊙ L_X) ⊙ f ⟹ L_X ⊙ (f ⊙ [s]_Y)`.

**The class.** Typed over and binds `MonoidalBicategoryWeak`.

**Proof.** The modification axiom of the unit of `L ⊣ L•` at `f`, in the form solved for the passage of the unit past `U_I ⊗ f`
(`lUnit_whiskerRight_lunitInvNaturality f`, `Cattrace.Bicategory.Monoidal.ScalarBoxLeftUnit`), one interchange of
2-cells on disjoint 1-cells (`whisker_exchange`), and coherence of the bicategory. The cells are those of
`Cattrace.Bicategory.Monoidal.ScalarBoxLeft` (`scalarBoxL`, `scalarBoxLNat`, the unit `lUnit`) and
`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.LeftBoxMate` (`boxOfLunit`); from the library: `blockInterchange`
(`Cattrace.Bicategory.Monoidal.ShadowRearrangement`), `lunitNat` (`Cattrace.Bicategory.Monoidal.Struct`), `lunitInvNaturality`
(`Cattrace.Bicategory.Monoidal.NecklaceMoves`).

**Source.** No document states it; it is a formal consequence of the modification axiom of the unit of the adjoint equivalence
`L ⊣ L•`. It is the left twin of `boxOfRunit_scalarBoxNat` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`), the same square
for the right scalar box `R•_W ⊙ (U_W ⊗ s) ⊙ R_W` behind the right unitor; the proof is that theorem's with the left cells in the
places of the right ones — this module is generated from its text by a token table
(`lean/.sandbox/G2/frame_FR/g4loan/tools/port_unit_L.py`: do not edit, change the generator). The module
`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.BoxSquare` has the square for the box in FRONT of `L•`
(`boxOfLunitInv_scalarBoxLNat`); this one is the square behind `L`.

**The consumer.** `scalarBoxLSquare_of_shiftCellMirror` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.LeftBoxTransfer`) takes it
at a 1-cell between two tensor objects, and `boxOfLunit_isModif` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.LeftBoxTensorRight`)
reads it as a modification axiom.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **(U1_L), the unit square of the left scalar box at a 1-cell, behind `L`**: reading the bare block as a left box behind `L_X` and
passing `f` as a box (`scalarBoxLNat f s`) is passing `f` as a bare block — `L_f⁻¹`, the interchange of `s` and `f`, the box behind
`L_Y`, `L_f` (the left twin of `boxOfRunit_scalarBoxNat`, ported). -/
theorem boxOfLunit_scalarBoxLNat {X Y : B} (f : X ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    (boxOfLunit X s).hom ▷ f ≫ (α_ (lunit X) (scalarBoxL s) f).hom ≫ lunit X ◁ (scalarBoxLNat f s).hom =
      (α_ (s ⊗ₘ 𝟙 X) (lunit X) f).hom ≫ (s ⊗ₘ 𝟙 X) ◁ (lunitNat f).inv ≫ (α_ _ _ _).inv ≫
        (blockInterchange s f).inv ▷ lunit Y ≫ (α_ _ _ _).hom ≫ (𝟙 (unitObj B) ⊗ₘ f) ◁ (boxOfLunit Y s).hom ≫
        (α_ _ _ _).inv ≫ (lunitNat f).hom ▷ scalarBoxL s ≫ (α_ _ _ _).hom := by
  have hmod := lUnit_whiskerRight_lunitInvNaturality f
  have hex : (lUnit X).hom ▷ ((s ⊗ₘ 𝟙 X) ≫ (lunit X ≫ f)) ≫ (lunit X ≫ lunitInv X) ◁
        ((s ⊗ₘ 𝟙 X) ◁ (lunitNat f).inv ≫ (α_ (s ⊗ₘ 𝟙 X) (𝟙 (unitObj B) ⊗ₘ f) (lunit Y)).inv ≫
          (blockInterchange s f).inv ▷ lunit Y ≫ (α_ (𝟙 (unitObj B) ⊗ₘ f) (s ⊗ₘ 𝟙 Y) (lunit Y)).hom) =
      𝟙 (unitObj B ⊗ X) ◁ ((s ⊗ₘ 𝟙 X) ◁ (lunitNat f).inv ≫ (α_ (s ⊗ₘ 𝟙 X) (𝟙 (unitObj B) ⊗ₘ f) (lunit Y)).inv ≫
          (blockInterchange s f).inv ▷ lunit Y ≫ (α_ (𝟙 (unitObj B) ⊗ₘ f) (s ⊗ₘ 𝟙 Y) (lunit Y)).hom) ≫
        (lUnit X).hom ▷ ((𝟙 (unitObj B) ⊗ₘ f) ≫ ((s ⊗ₘ 𝟙 Y) ≫ lunit Y)) := by
    rw [← whisker_exchange]
  simp only [boxOfLunit, scalarBoxLNat, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.id_comp, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫ ((lUnit X).hom ▷ ((s ⊗ₘ 𝟙 X) ≫ (lunit X ≫ f)) ≫ (lunit X ≫ lunitInv X) ◁
            ((s ⊗ₘ 𝟙 X) ◁ (lunitNat f).inv ≫ (α_ (s ⊗ₘ 𝟙 X) (𝟙 (unitObj B) ⊗ₘ f) (lunit Y)).inv ≫
              (blockInterchange s f).inv ▷ lunit Y ≫ (α_ (𝟙 (unitObj B) ⊗ₘ f) (s ⊗ₘ 𝟙 Y) (lunit Y)).hom)) ⊗≫
          lunit X ◁ (lunitInvNaturality f).inv ▷ ((s ⊗ₘ 𝟙 Y) ≫ lunit Y) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((s ⊗ₘ 𝟙 X) ◁ (lunitNat f).inv ≫ (α_ (s ⊗ₘ 𝟙 X) (𝟙 (unitObj B) ⊗ₘ f) (lunit Y)).inv ≫
            (blockInterchange s f).inv ▷ lunit Y ≫ (α_ (𝟙 (unitObj B) ⊗ₘ f) (s ⊗ₘ 𝟙 Y) (lunit Y)).hom) ⊗≫
          ((lUnit X).hom ▷ (𝟙 (unitObj B) ⊗ₘ f) ≫ (α_ _ _ _).hom ≫ lunit X ◁ (lunitInvNaturality f).inv) ▷
            ((s ⊗ₘ 𝟙 Y) ≫ lunit Y) ⊗≫ 𝟙 _ := by
        rw [hex]
        bicategory
    _ = _ := by
        rw [hmod]
        bicategory

end Cattrace.MonoidalBicategory
