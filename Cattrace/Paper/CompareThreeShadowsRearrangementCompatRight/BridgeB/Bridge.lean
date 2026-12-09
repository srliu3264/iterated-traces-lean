import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.SlotStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.PentStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.RhoBOpen

/-! # `CompareThreeShadowsRearrangementCompatRight.BridgeB.Bridge`: the right bridge `RB` between the opened `B`-side normal forms

G3 (right residue worker, 2026-10-30). No `sorry`. The two `N_full` stages (`BridgeB/SlotStage`, `BridgeB/PentStage`) end on words that
agree in their sources, boxes and sinks and differ in the braid block only: `G2a G2b c₁ b b' c₂ G1` against `G2a G2b G1`, where `c₁ = ⟦c1A* ▷ c1A⟧`,
`b = ⟦c1A ▷ c1A*⟧` (under `ccA, e8A*, pA`) and `b' = ⟦eyA* ▷ eyA⟧`, `c₂ = ⟦eyA ▷ eyA*⟧` (under five strands) are adjacent inverse crossings. The
braid-block comparison `rcR_RBbraid` is their cancellation by the syllepsis (`rcR_crossCancel` nested under the strands, `rcR_cancel3`/`rcR_cancel5`), a
cast under the quasistrict fields, and the bridge is `rcR_RB = rcRbrBslot ≪≫ rcR_RBbraid ≪≫ rcRbrBpent⁻¹ : rcRWBslotText ≅ rcRWBpentText`
(the start words of the two stages are the opened normal forms of `OpenF`, by definition). This is the `RB` of `Xi`, `SideB`
(`rcR_xi_of_routes`, `rcR_sideB_of_routes`); the leaves `leaf`/`leafB` are the Route E instances `instances/R/`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- A cancellation `a ≫ b ≅ 𝟙` (`a : X ⟶ Y`, `b : Y ⟶ X`) nested under three strands (`tlComp₂₁` and the unit constraint `mapId` of `⊗` strand by strand). -/
def rcR_cancel3 (x₁ x₂ x₃ : B) {X Y : B} {a : X ⟶ Y} {b : Y ⟶ X} (h : a ≫ b ≅ 𝟙 X) :
    (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ a))) ≫ (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ b))) ≅ 𝟙 (x₁ ⊗ (x₂ ⊗ (x₃ ⊗ X))) :=
  tlComp₂₁ x₁ (tlComp₂₁ x₂ (tlComp₂₁ x₃ h ≪≫ (tensorFun B).mapId (x₃, X)) ≪≫ (tensorFun B).mapId (x₂, x₃ ⊗ X)) ≪≫
    (tensorFun B).mapId (x₁, x₂ ⊗ (x₃ ⊗ X))

/-- The same under five strands. -/
def rcR_cancel5 (x₁ x₂ x₃ x₄ x₅ : B) {X Y : B} {a : X ⟶ Y} {b : Y ⟶ X} (h : a ≫ b ≅ 𝟙 X) :
    (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 x₅ ⊗ₘ a))))) ≫ (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 x₅ ⊗ₘ b))))) ≅
      𝟙 (x₁ ⊗ (x₂ ⊗ (x₃ ⊗ (x₄ ⊗ (x₅ ⊗ X))))) :=
  tlComp₂₁ x₁ (tlComp₂₁ x₂ (rcR_cancel3 x₃ x₄ x₅ h) ≪≫ (tensorFun B).mapId (x₂, x₃ ⊗ (x₄ ⊗ (x₅ ⊗ X)))) ≪≫
    (tensorFun B).mapId (x₁, x₂ ⊗ (x₃ ⊗ (x₄ ⊗ (x₅ ⊗ X))))

/-- **The braid-block comparison of the two `B`-side `N_full` words**: the adjacent inverse crossings `c₁ ⊙ b` (after ten factors, under
`ccA, e8A*, pA`) and `b' ⊙ c₂` (then after ten factors again, under five strands) cancel by the syllepsis; what remains is `rcRbrBpent`'s end word. -/
def rcR_RBbraid (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRbrBslotWord14 d M N P ≅ rcRbrBpentWord8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
    (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (rcR_cancel3 A d.dual A (rcR_crossCancel d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) _ ≪≫ λ_ _)))))))))) ≪≫
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
    (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (rcR_cancel5 A d.dual A d.dual A (rcR_crossCancel d.dual A (d.dual ⊗ (d.dual ⊗ A)))) _ ≪≫ λ_ _))))))))))

/-- **The right bridge `RB`**: the slot-side `N_full` stage, the braid-block comparison, the pentagon-side stage backwards. -/
def rcR_RB (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRWBslotText d M N P ≅ rcRWBpentText d M N P :=
  rcRbrBslot d M N P ≪≫ rcR_RBbraid d M N P ≪≫ (rcRbrBpent d M N P).symm

end

end TwoDualizableData

end Cattrace
