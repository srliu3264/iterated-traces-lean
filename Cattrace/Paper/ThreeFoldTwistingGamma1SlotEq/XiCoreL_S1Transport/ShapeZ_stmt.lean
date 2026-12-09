import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Shapes_stmt
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ11
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ_RB_iface

/-! # `XiCoreL_S1Transport.ShapeZ_stmt`: the Z shape of the transport (T), statement

STATEMENT MODULE (split off `Shapes_stmt` on 2026-10-30; one `sorry`, `xcLS1_t_Z_sq`, the Z theorem of `Shapes_stmt` byte for byte;
every definition it uses stays in `Shapes_stmt`). The theorem moved here because the helper modules of its proof (`ShapeZ1`–`ShapeZ8`,
`ShapeZ_E7_*`, `ShapeZ_RB_*`, G1) import `Shapes_stmt`, so the proof cannot live there without an import cycle. Proved by G1
(piece A of G3's `lem_gamma1_slot_xi`); the consumers are `Letter3_stmt` and `Letter1_stmt`. Route: the module docstring of `Shapes_stmt`,
"Route for piece A, Z". -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

section Z

variable (y₁ y₂ W : B) (Z T Zn Zn' : Obj B) (Ew : Word Zn (Z.tensor ((Obj.atom W).tensor T))) (E'w : Word (Z.tensor T) Zn')
variable {y₁ y₂} (F : y₁ ⊗ y₂ ⟶ unitObj B) {Z T Zn Zn'} (eZ : Z.eval ⟶ Z.eval) (eT : T.eval ⟶ T.eval) (en : Zn.eval ⟶ Zn.eval)
  (en' : Zn'.eval ⟶ Zn'.eval)

/-- **The Z shape.** G4's generic Z-bundle sink brick is the transport-and-erase square of the Z template, inverted, between the bookkeeping
`rebr`s, the sink forms and the merge at the end station; the nesting letters enter through their unit swaps (statement; see the module
docstring for the route). -/
theorem xcLS1_t_Z_sq (ιZ : eZ ≅ 𝟙 Z.eval) (ιT : eT ≅ 𝟙 T.eval) (ιn : en ≅ 𝟙 Zn.eval) (ιn' : en' ≅ 𝟙 Zn'.eval) :
    sinkAcrossZF F Z.eval W T.eval Ew.eval E'w.eval =
      whiskerLeftIso _ (tensorLeftComp W (assocInv y₁ y₂ Zn'.eval) ((F ⊗ₘ 𝟙 Zn'.eval) ≫ lunit Zn'.eval)).symm ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (rebr (Word.comp (xcLS1_tZcross y₁ y₂ W Z T Zn Zn' Ew E'w) (xcLS1_tZAIn₁ y₁ y₂ W Zn'))
        (Word.comp (xcLS1_tZAIn₀ y₁ y₂ Zn) (xcLS1_tZtplσ y₁ y₂ W Z T Zn Zn' Ew E'w)) (xcLS1_tZ_br y₁ y₂ W Z T Zn Zn' Ew E'w)) _ ≪≫
      α_ _ _ _ ≪≫
      whiskerLeftIso _
        (whiskerLeftIso _ (xcLS1_tSinkD1 W F en' ιn').symm ≪≫
          (squarePaste
            (xcLS1_tZ𝕋 W Ew E'w F eZ eT en en' (unitSwapIso ιn (xcLS1_tιTens ιZ (xcLS1_tιCons W ιT)) Ew.eval)
              (unitSwapIso (xcLS1_tιTens ιZ ιT) ιn' E'w.eval))
            (xcLS1_tZ𝔼 W Ew E'w eZ eT en en' (unitSwapIso ιn (xcLS1_tιTens ιZ (xcLS1_tιCons W ιT)) Ew.eval)
              (unitSwapIso (xcLS1_tιTens ιZ ιT) ιn' E'w.eval))).symm ≪≫
          whiskerRightIso (xcLS1_tSinkBr F en ιn) _ ≪≫
          whiskerLeftIso _ (rebr (xcLS1_tZtplE W Z T Zn Zn' Ew E'w) (xcLS1_tZcross' W Z T Zn Zn' Ew E'w) (xcLS1_tZ_brE W Z T Zn Zn' Ew E'w))) ≪≫
      (α_ _ _ _).symm := by
  apply Iso.symm_eq_iff.mp
  refine (xcLS1_tz_brick₀ W Ew.eval E'w.eval F ιZ ιT ιn ιn').trans ?_
  refine Eq.trans ?_ (xcLS1_tz_rhs_generic _ _ _ _ _ _).symm
  erw [← xcLS1_tz_rowB_rebr y₁ y₂ W Z T Zn Zn' Ew E'w, xcLS1_tz_M_eq W Ew E'w F ιZ ιT ιn ιn']
  exact xcLS1_tz_asm_generic (xcLS1_tz_rowBg y₁ y₂ W Ew.eval E'w.eval) (xcLS1_tz_K W Ew.eval E'w.eval F ιZ ιT ιn ιn')
    (xcLS1_tz_cS y₁ y₂ W Z T Zn Zn' Ew E'w) (xcLS1_tz_cT₁ y₁ y₂ W Ew.eval E'w.eval) (xcLS1_tz_cT₂ y₁ y₂ W Ew.eval E'w.eval)
    (xcLS1_tz_c₁ W Ew.eval E'w.eval) (xcLS1_tz_c₂ W Ew.eval E'w.eval)
    (tensorLeftComp W (assocInv y₁ y₂ Zn'.eval) ((F ⊗ₘ 𝟙 Zn'.eval) ≫ lunit Zn'.eval))

end Z

end

end TwoDualizableData

end Cattrace
