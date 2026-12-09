import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpSquares
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift

/-!
# The slot `(−) ⊗ U_W` on "a 2-cell into the head, then a counit"

One named proposition and its proof, no `sorry` (proved by SHEAF G4 hand RF, 2026-12-02); typed over and bound to
`MonoidalBicategoryWeak`. A coherence statement of the pseudofunctor `(−) ⊗ U_W` (`tensorRight W`) alone: no datum, no braiding, no
triangle. For 1-cells `G : X ⟶ Y`, `C• : Y ⟶ X`, `C : X ⟶ Y`, `s : X ⟶ X` and 2-cells `σ : s ⟹ G ⊙ C•`, `ε : C• ⊙ C ⟹ U_Y`, the 2-cell
`χ = (σ ▷ C) ; a ; (G ◁ ε) ; r : s ⊙ C ⟹ G` ("`ε` read at the head of the source") is carried by the slot to the same composite of
slot lifts: `TensorRightHeadCounit σ ε W`, proved for all `σ`, `ε`, `W` as `tensorRight_map₂_headCounit`.

**Proof.** The slot laws of `(−) ⊗ U_W` on a vertical composite, a whiskering, an associator and a unitor, in their landed forms
(the steps are named in the theorem's docstring; `Cattrace/Bicategory/Monoidal/Weak/ThreeBlockCells/TensorSlotPasting.lean`,
`Cattrace/Bicategory/Monoidal/SlotUnitForms/JumpSquares.lean`, `Cattrace/Bicategory/Monoidal/TensoratorCellsNatural.lean`).

**Source.** No document states it; a formal consequence of the pseudofunctoriality of `⊗`. **Consumers.** Leaves of G4's direct
route for the weak big square, in later modules.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The slot `(−) ⊗ U_W` on `χ = (σ ▷ C) ; a ; (G ◁ ε) ; r`** (a proposition; no datum): with `[x] = x ⊗ U_W` and the tensorator
`φ_{x,y} = tensorRightComp x y W : [x] ⊙ [y] ≅ [x ⊙ y]`,
`φ_{s,C} ; [χ] = ([σ] ▷ [C]) ; (φ_{G,C•}⁻¹ ▷ [C]) ; a ; ([G] ◁ (φ_{C•,C} ; [ε] ; ι)) ; r`, 2-cells `[s] ⊙ [C] ⟹ [G]`.
Proof in words: `[−]` is functorial on 2-cells (`map₂_mkHom_comp_id`), and its values on a right whiskering, an associator, a left
whiskering and a right unitor are the landed slot lifts `tensorRight_map₂_whiskerRight_weak`, `tensorRight_map₂_associator`,
`tensorRight_map₂_whiskerLeft_weak`, `tensorRightComp_map₂_rightUnitor_hom`; the tensorators between consecutive lifts cancel.
Triangle weights: `(0, 0) = (0, 0)` (no datum; `ε` once on each side). -/
def TensorRightHeadCounit {X Y : B} {s : X ⟶ X} {G : X ⟶ Y} {Cs : Y ⟶ X} {C : X ⟶ Y}
    (σ : s ⟶ G ≫ Cs) (ε : Cs ≫ C ⟶ 𝟙 Y) (W : B) : Prop :=
  (tensorRightComp s C W).hom ≫
      (tensorFun B).map₂ ((σ ▷ C ≫ (α_ G Cs C).hom ≫ G ◁ ε ≫ (ρ_ G).hom) ×ₘ 𝟙 (𝟙 W)) =
    (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ▷ (C ⊗ₘ 𝟙 W) ≫ (tensorRightComp G Cs W).inv ▷ (C ⊗ₘ 𝟙 W) ≫
      (α_ (G ⊗ₘ 𝟙 W) (Cs ⊗ₘ 𝟙 W) (C ⊗ₘ 𝟙 W)).hom ≫
      (G ⊗ₘ 𝟙 W) ◁ ((tensorRightComp Cs C W).hom ≫ (tensorFun B).map₂ (ε ×ₘ 𝟙 (𝟙 W)) ≫
        ((tensorFun B).mapId (Y, W)).hom) ≫ (ρ_ (G ⊗ₘ 𝟙 W)).hom

/-- `TensorRightHeadCounit σ ε W` holds for all `σ`, `ε`, `W`. Steps: `map₂_mkHom_comp_id` (three times, backwards),
`tensorRight_map₂_whiskerRight_weak`, `tensorRight_map₂_associator`, `tensorRight_map₂_whiskerLeft_weak`,
`tensorRightComp_map₂_rightUnitor_hom`, cancellation of the tensorators. -/
theorem tensorRight_map₂_headCounit {X Y : B} {s : X ⟶ X} {G : X ⟶ Y} {Cs : Y ⟶ X} {C : X ⟶ Y}
    (σ : s ⟶ G ≫ Cs) (ε : Cs ≫ C ⟶ 𝟙 Y) (W : B) : TensorRightHeadCounit σ ε W := by
  unfold TensorRightHeadCounit
  rw [← map₂_mkHom_comp_id, ← map₂_mkHom_comp_id, ← map₂_mkHom_comp_id]
  rw [tensorRight_map₂_whiskerRight_weak, tensorRight_map₂_associator, tensorRight_map₂_whiskerLeft_weak,
    tensorRightComp_map₂_rightUnitor_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Bicategory.whiskerLeft_comp]

end Cattrace.MonoidalBicategory
