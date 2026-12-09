import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorMapUnitorSlots
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift

/-!
# The slot `(−) ⊗ U_W` on "a counit at the head of the sink"

One named proposition and its proof, no `sorry` (proved by SHEAF G4 hand RF, 2026-12-02); typed over and bound to
`MonoidalBicategoryWeak`. The mirror of `Cattrace.Bicategory.Monoidal.Weak.TensorRightHeadCounit`: a coherence statement of the
pseudofunctor `(−) ⊗ U_W` (`tensorRight W`) alone; no datum, no braiding, no triangle. For 1-cells `C• : Y ⟶ X`, `C : X ⟶ Y`,
`F : Y ⟶ Z` and a 2-cell `ε : C• ⊙ C ⟹ U_Y`, the 2-cell `π = a⁻¹ ; (ε ▷ F) ; l : C• ⊙ (C ⊙ F) ⟹ F` ("`ε` at the head of the sink") is
carried by the slot to the same composite of slot lifts: `TensorRightTailCounit ε F W`, proved for all `ε`, `F`, `W` as
`tensorRight_map₂_tailCounit`.

**Proof.** The slot laws of `(−) ⊗ U_W` on a vertical composite, an inverse associator, a whiskering and a unitor, in their landed
forms (the steps are named in the theorem's docstring; `Cattrace/Bicategory/Monoidal/Weak/ThreeBlockCells/TensorSlotPasting.lean`,
`Cattrace/Bicategory/Monoidal/Weak/ThreeBlockCells/TensorMapUnitorSlots.lean`,
`Cattrace/Bicategory/Monoidal/TensoratorCellsNatural.lean`).

**Source.** No document states it; a formal consequence of the pseudofunctoriality of `⊗`. **Consumers.** Leaves of G4's direct
route for the weak big square, in later modules.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The slot `(−) ⊗ U_W` on `π = a⁻¹ ; (ε ▷ F) ; l`** (a proposition; no datum): with `[x] = x ⊗ U_W` and the tensorator
`φ_{x,y} = tensorRightComp x y W : [x] ⊙ [y] ≅ [x ⊙ y]`,
`φ_{C•, C⊙F} ; [π] = ([C•] ◁ φ_{C,F}⁻¹) ; a⁻¹ ; ((φ_{C•,C} ; [ε] ; ι) ▷ [F]) ; l`, 2-cells `[C•] ⊙ [C ⊙ F] ⟹ [F]`.
Proof in words: `[−]` is functorial on 2-cells (`map₂_mkHom_comp_id`), and its values on an inverse associator, a right whiskering
and a left unitor are the landed slot lifts `tensorRight_map₂_associator_inv`, `tensorRight_map₂_whiskerRight_weak`,
`tensorRight_map₂_leftUnitor`; the tensorators between consecutive lifts cancel.
Triangle weights: `(0, 0) = (0, 0)` (no datum; `ε` once on each side). -/
def TensorRightTailCounit {X Y Z : B} {Cs : Y ⟶ X} {C : X ⟶ Y} (ε : Cs ≫ C ⟶ 𝟙 Y) (F : Y ⟶ Z) (W : B) : Prop :=
  (tensorRightComp Cs (C ≫ F) W).hom ≫
      (tensorFun B).map₂ (((α_ Cs C F).inv ≫ ε ▷ F ≫ (λ_ F).hom) ×ₘ 𝟙 (𝟙 W)) =
    (Cs ⊗ₘ 𝟙 W) ◁ (tensorRightComp C F W).inv ≫ (α_ (Cs ⊗ₘ 𝟙 W) (C ⊗ₘ 𝟙 W) (F ⊗ₘ 𝟙 W)).inv ≫
      ((tensorRightComp Cs C W).hom ≫ (tensorFun B).map₂ (ε ×ₘ 𝟙 (𝟙 W)) ≫
        ((tensorFun B).mapId (Y, W)).hom) ▷ (F ⊗ₘ 𝟙 W) ≫ (λ_ (F ⊗ₘ 𝟙 W)).hom

/-- `TensorRightTailCounit ε F W` holds for all `ε`, `F`, `W`. Steps: `map₂_mkHom_comp_id` (twice, backwards),
`tensorRight_map₂_associator_inv`, `tensorRight_map₂_whiskerRight_weak`, `tensorRight_map₂_leftUnitor`, cancellation of the
tensorators. -/
theorem tensorRight_map₂_tailCounit {X Y Z : B} {Cs : Y ⟶ X} {C : X ⟶ Y} (ε : Cs ≫ C ⟶ 𝟙 Y) (F : Y ⟶ Z) (W : B) :
    TensorRightTailCounit ε F W := by
  unfold TensorRightTailCounit
  rw [← map₂_mkHom_comp_id, ← map₂_mkHom_comp_id]
  rw [tensorRight_map₂_associator_inv, tensorRight_map₂_whiskerRight_weak, tensorRight_map₂_leftUnitor]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Bicategory.comp_whiskerRight]

end Cattrace.MonoidalBicategory
