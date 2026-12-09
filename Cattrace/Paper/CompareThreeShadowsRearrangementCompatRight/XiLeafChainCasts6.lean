import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.Bridge
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-! # `XiLeafChainCasts6`: the cast certificates of the B-side braid comparison `rcR_RBbraid`

G3 (D2 core hand, for the right-residue hand RESIDUE_R), 2026-10-31; module
`Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts6` (sorry-free). The leaf `rcR_xi_leaf`
(`CompareThreeShadowsRearrangementCompatRight.Leaves`) is a 12-rung ladder whose rung casts are built from the four landed braid
chains; under the quasistrict fields (`coord/changes/quasistrict.md`) every cell of those chains — the stations' `rebr`s, the hexagon
variants, the Yang–Baxter atoms, the syllepsis, the whisker and context wrappers — is a cast (`IsCastIso`, `Cattrace.Bicategory.Monoidal.Quasistrict`),
and the certificates here say so segment by segment, closed by G4's `kit_closure` (`NecklaceCasts.Tactic`: the closure of the cast kit along the
structure of the cell, leaves by the `isCast_<cell>` convention — which is why the theorems below are named `isCast_<segment>`, so that the
certificate of a composite reaches them by name). This part: the syllepsis cancellation `rcR_crossCancel` (`RhoBOpen`), its nestings `rcR_cancel3`, `rcR_cancel5` under three and five strands (`BridgeB/Bridge`; stated in the kit's `_of` form, the cancellation's cast a hypothesis the closure discharges) and `rcR_RBbraid` itself. Pattern: G4's `NecklaceCasts/Beta/S*.lean`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The syllepsis cancellation `(b_{y₁,y₂} ⊗ U_T) ⊙ (b_{y₂,y₁} ⊗ U_T) ≅ U` of `RhoBOpen` is a cast (the unit and counit of `a`, the
tensorator, the whiskered syllepsis, the unit constraint of `⊗`). -/
theorem isCast_rcR_crossCancel (y₁ y₂ T : B) : IsCastIso (rcR_crossCancel y₁ y₂ T) := by
  unfold rcR_crossCancel
  kit_closure

/-- A cast cancellation nested under three strands is a cast (`tlComp₂₁` and `mapId` strand by strand). -/
theorem isCast_rcR_cancel3_of (x₁ x₂ x₃ : B) {X Y : B} {a : X ⟶ Y} {b : Y ⟶ X} (h : a ≫ b ≅ 𝟙 X) (hc : IsCastIso h) :
    IsCastIso (rcR_cancel3 x₁ x₂ x₃ h) := by
  unfold rcR_cancel3
  exact ((xqs_isCast_tlComp₂₁ _ (((xqs_isCast_tlComp₂₁ _ (((xqs_isCast_tlComp₂₁ _ hc).trans (isCast_mapId _)))).trans
    (isCast_mapId _)))).trans (isCast_mapId _))

/-- A cast cancellation nested under five strands is a cast. -/
theorem isCast_rcR_cancel5_of (x₁ x₂ x₃ x₄ x₅ : B) {X Y : B} {a : X ⟶ Y} {b : Y ⟶ X} (h : a ≫ b ≅ 𝟙 X) (hc : IsCastIso h) :
    IsCastIso (rcR_cancel5 x₁ x₂ x₃ x₄ x₅ h) := by
  unfold rcR_cancel5
  exact ((xqs_isCast_tlComp₂₁ _ (((xqs_isCast_tlComp₂₁ _ (isCast_rcR_cancel3_of x₃ x₄ x₅ h hc)).trans (isCast_mapId _)))).trans
    (isCast_mapId _))

/-- **The B-side braid comparison `rcR_RBbraid` is a cast**: the two syllepsis cancellations under their strands, whiskered. -/
theorem isCast_rcR_RBbraid (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcR_RBbraid d M N P) := by
  unfold rcR_RBbraid
  kit_closure

end Cattrace
