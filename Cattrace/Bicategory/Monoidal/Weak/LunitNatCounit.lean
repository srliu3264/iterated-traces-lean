import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeakBricks
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.WhiskerNatLean
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct

/-!
# The pseudonaturality of the left unitor at a pair of 1-cells with a counit: `U_I ⊗ ε` against `L ◁ ε`

Two theorems over a fully weak monoidal bicategory, proved, no `sorry` (proved by SHEAF G4 hand UN, 2026-12-02). Generic: 1-cells
`s : X ⟶ Y`, `s' : Y ⟶ X` and a 2-isomorphism `ε : s ≫ s' ≅ 𝟙 X`. `I` is the unit 0-cell, `U_I` its identity 1-cell, `L_W : I ⊗ W ⟶ W` the left
unitor, `lunitNat f : (U_I ⊗ f) ⊙ L_{X'} ≅ L_X ⊙ f` its pseudonaturality square at `f : X ⟶ X'`.

* `lunitNat_pair_counit ε` — `(U_I ⊗ ε) ▷ L_X`, where `U_I ⊗ ε` is `whiskerLeftEquivCounit I ε` (the tensorator of `U_I ⊗ −` at `(s, s')`, then
  `I ⊗ ε`, then the unit constraint), followed by the left unitor of the bicategory, equals the square of `L` at `s'` (whiskered by
  `U_I ⊗ s`), the square at `s` (whiskered by `s'`), then `L_X ◁ ε` and the right unitor of the bicategory, with the associators between:
  2-cells `((U_I ⊗ s) ⊙ (U_I ⊗ s')) ⊙ L_X ⟹ L_X`.
* `lunitNat_pair_counit_residue ε` — the same fact as a 2-automorphism of `(U_I ⊗ s) ⊙ (L_Y ⊙ s')` equal to the identity: the inverse square
  at `s'`, `(U_I ⊗ ε) ▷ L_X`, `L_X ◁ ε⁻¹`, the inverse square at `s`, with the unitors and associators of the bicategory between.

**The class.** Both are typed over and bind `MonoidalBicategoryWeak`; no braiding enters (the namespace
`Cattrace.BraidedMonoidalBicategory` is that of the consumer).

**Proof.** The three laws of the pseudonatural transformation `L` in their landed forms: at a composite (`Cattrace.lunitNat_comp`,
`Cattrace/Bicategory/Monoidal/WhiskerNatLean.lean`), at a 2-cell (`lunitNat_natural₂`,
`Cattrace/Bicategory/Monoidal/SyllepsisUnitLeftWeakBricks.lean`), at an identity (`Cattrace.MonoidalBicategory.lunitNat_id`,
`Cattrace/Bicategory/Monoidal/SlotRemovalSteps.lean`); the second theorem is the first with its invertible cells carried to one side.
Nothing else of the class is used.

**Source.** No document states it; it is a formal consequence of the pseudonaturality of `L`.

**The consumer.** `unitSyllepsisProduct_of_hexProduct` (`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProductBridge`) takes the
second theorem at `(s, s', ε) = (b_{X,Z}, b_{Z,X}, ν_{X,Z})`, the braiding at two 0-cells with the syllepsis; there it is cited as (B8).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`L` at a pair with a counit**: `(U_I ⊗ ε) ▷ L_X ; l°` is the pasting of the two pseudonaturality squares of `L` followed by `L_X ◁ ε ; r°`. -/
theorem lunitNat_pair_counit {X Y : B} {s : X ⟶ Y} {s' : Y ⟶ X} (ε : s ≫ s' ≅ 𝟙 X) :
    (whiskerLeftEquivCounit (unitObj B) ε).hom ▷ lunit X ≫ (λ_ (lunit X)).hom =
      (α_ (𝟙 (unitObj B) ⊗ₘ s) (𝟙 (unitObj B) ⊗ₘ s') (lunit X)).hom ≫ (𝟙 (unitObj B) ⊗ₘ s) ◁ (lunitNat s').hom ≫
        (α_ (𝟙 (unitObj B) ⊗ₘ s) (lunit Y) s').inv ≫ (lunitNat s).hom ▷ s' ≫ (α_ (lunit X) s s').hom ≫
        lunit X ◁ ε.hom ≫ (ρ_ (lunit X)).hom := by
  have hc := congrArg Iso.hom (lunitNat_comp s s')
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, MonoidalBicategory.squarePaste_hom] at hc
  have hn := lunitNat_natural₂ ε.hom
  have hi := congrArg Iso.hom (MonoidalBicategory.lunitNat_id X)
  rw [MonoidalBicategory.unitSwapIso_hom] at hi
  simp only [Iso.refl_inv, whiskerLeft_id, Category.comp_id] at hi
  have hw : (whiskerLeftEquivCounit (unitObj B) ε).hom =
      (tensorLeftComp (unitObj B) s s').hom ≫ tensorLeftHom₁₁ (unitObj B) ε.hom ≫
        ((tensorFun B).mapId (unitObj B, X)).hom := rfl
  have h1 : ((tensorFun B).mapId (unitObj B, X)).hom ▷ lunit X ≫ (λ_ (lunit X)).hom =
      (lunitNat (𝟙 X)).hom ≫ (ρ_ (lunit X)).hom := by
    rw [hi]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hw]
  simp only [comp_whiskerRight, Category.assoc]
  rw [h1, ← Category.assoc (tensorLeftHom₁₁ (unitObj B) ε.hom ▷ lunit X), hn, hc]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc]

/-- **The residue of the bridge**: the inverse square of `L` at `s'`, `U_I ⊗ ε`, `L_X ◁ ε⁻¹` and the inverse square of `L` at `s` compose to the
identity of `(U_I ⊗ s) ⊙ (L_Y ⊙ s')`. -/
theorem lunitNat_pair_counit_residue {X Y : B} {s : X ⟶ Y} {s' : Y ⟶ X} (ε : s ≫ s' ≅ 𝟙 X) :
    (𝟙 (unitObj B) ⊗ₘ s) ◁ (lunitNat s').inv ≫ (α_ (𝟙 (unitObj B) ⊗ₘ s) (𝟙 (unitObj B) ⊗ₘ s') (lunit X)).inv ≫
        (whiskerLeftEquivCounit (unitObj B) ε).hom ▷ lunit X ≫ (λ_ (lunit X)).hom ≫ (ρ_ (lunit X)).inv ≫
        lunit X ◁ ε.inv ≫ (α_ (lunit X) s s').inv ≫ (lunitNat s).inv ▷ s' ≫
        (α_ (𝟙 (unitObj B) ⊗ₘ s) (lunit Y) s').hom =
      𝟙 ((𝟙 (unitObj B) ⊗ₘ s) ≫ (lunit Y ≫ s')) := by
  rw [← Category.assoc ((whiskerLeftEquivCounit (unitObj B) ε).hom ▷ lunit X), lunitNat_pair_counit ε]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, whiskerLeft_inv_hom_assoc,
    whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id]

end BraidedMonoidalBicategory

end Cattrace
