import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Shapes_stmt
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW9

/-! # `XiCoreL_S1Transport.ShapeW_stmt`: the W shape of the transport (T), statement

STATEMENT MODULE (split off `Shapes_stmt` on 2026-10-30; one `sorry`, `xcLS1_t_W_sq`, the W theorem of `Shapes_stmt` byte for byte;
every definition it uses stays in `Shapes_stmt`). The theorem moved here because the helper modules of its proof (`ShapeW1`–`ShapeW4`,
`ShapeW_B7_*`, `ShapeW_rebr_iface`, G1) import `Shapes_stmt`, so the proof cannot live there without an import cycle. Proved by G1
(piece A of G3's `lem_gamma1_slot_xi`); the consumers are `Letter5_stmt` and `Letter2_stmt`. Route: the module docstring of `Shapes_stmt`,
"Route for piece A, W". -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

section W

variable (y₁ y₂ Z₁ Z₂ W : B) (T : Obj B)
variable {y₁ y₂} (F : y₁ ⊗ y₂ ⟶ unitObj B) {T} (e : T.eval ⟶ T.eval)

/-- **The W shape.** G4's generic W-bundle sink brick is the transport-and-erase square of the W template, inverted, between the
bookkeeping `rebr`s, the sink forms and the merge (statement; see the module docstring for the route). -/
theorem xcLS1_t_W_sq (ι : e ≅ 𝟙 T.eval) :
    sinkAcrossWg F Z₁ Z₂ W T.eval =
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (rebr (Word.comp (xcLS1_tWcross y₁ y₂ Z₁ Z₂ W T) (xcLS1_tWAIn₁ y₁ y₂ Z₁ Z₂ W T))
        (Word.comp (xcLS1_tWAIn₀ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tWtplσ y₁ y₂ Z₁ Z₂ W T)) (xcLS1_tW_br y₁ y₂ Z₁ Z₂ W T)) _ ≪≫
      α_ _ _ _ ≪≫
      whiskerLeftIso _
        (whiskerLeftIso _ (xcLS1_tSinkBr F (𝟙 W ⊗ₘ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ e)))
            (xcLS1_tιCons W (xcLS1_tιCons Z₁ (xcLS1_tιCons Z₂ ι)))).symm ≪≫
          (squarePaste (xcLS1_tW𝕋 Z₁ Z₂ W F e) (xcLS1_tW𝔼 Z₁ Z₂ W e)).symm ≪≫
          whiskerRightIso (xcLS1_tSinkD2 Z₁ Z₂ F (𝟙 W ⊗ₘ e) (xcLS1_tιCons W ι)) _ ≪≫
          whiskerLeftIso _ (rebr (xcLS1_tWtplE Z₁ Z₂ W T) (xcLS1_tWcross' Z₁ Z₂ W T) (xcLS1_tW_brE Z₁ Z₂ W T))) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (xcLS1_tWM₀ Z₁ Z₂ W F) _ := by
  exact xcLS1_tw_main y₁ y₂ Z₁ Z₂ W T F e ι

end W

end

end TwoDualizableData

end Cattrace
