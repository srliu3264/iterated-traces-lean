import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafSquaresB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafSquaresJ
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungCerts1
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungCerts2b
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-! # The right xi leaf: the squares of the pentagon stage (8–12)

`lean/.sandbox/G3/residues/R/SCOPE_XI_R_DIRECT.md` §7.3; G3 worker K5B_T35, 2026-10-31. Squares 9–12 are `XiLeafSquaresB`, imported; this
module adds the junction square 8: the pass `C7/E6` (the sink `C7` past the sink `E6`, letters 17–18 of `rcRbrApentWord12`, 12–13 of
`rcRbrBpentWord7`) against the rung casts `rcRxl_p12` (through the pentagon stage back to Ξ_pent) and `rcRxl_p13` (through the braid-block
casts and the slot stage). Any two casts between the same words agree (`IsCastIso.ext`), so both rung casts are replaced by the cast
`rcRxl_sq8_cA`/`cA'` that rewrites the braid block (letters 9–16, D2's `rcRxl_sq8_Z : rcRxl_sq8_blkA d ≅ rcRxl_sq8_blkB d`, the g6
chain of `XiLeafSquaresJ`) in place, under the eight letters before it and over the untouched tail; the square is then the exchange of
the pass on the tail with the block's rewriting (`xlc_blk8_3`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

set_option linter.unusedVariables false

/-- The block cast at `rcRbrApentWord12`: `rcRxl_sq8_Z` on the braid block (letters 9–16 regrouped, then the three output letters
unregrouped), under the eight letters before it; a cast between the same words as `rcRxl_p12`. -/
noncomputable def rcRxl_sq8_cA (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRbrApentWord12 d M N P ≅ rcRbrBpentWord7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (rcRxl_sq8_Z d) _ ≪≫ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm)))))))))

/-- The same block cast at `rcRbrApentWord13` (after the pass `C7/E6`); a cast between the same words as `rcRxl_p13`. -/
noncomputable def rcRxl_sq8_cA' (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRbrApentWord13 d M N P ≅ rcRbrBpentWord8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (rcRxl_sq8_Z d) _ ≪≫ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm)))))))))

theorem isCast_rcRxl_sq8_cA (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRxl_sq8_cA d M N P) := by
  unfold rcRxl_sq8_cA; kit_closure

theorem isCast_rcRxl_sq8_cA' (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRxl_sq8_cA' d M N P) := by
  unfold rcRxl_sq8_cA'; kit_closure

/-- Square 8 (`(C7/E6)⁻¹`, the junction), read forwards: the rung casts replaced by the block casts (`IsCastIso.ext`), then the
exchange of the pass with the block's rewriting under eight letters. -/
theorem rcRxl_sq8_iso (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcRbrApentStep13 d M N P ≪≫ rcRxl_p13 d M N P = rcRxl_p12 d M N P ≪≫ rcRbrBpentStep8 d M N P := by
  rw [IsCastIso.ext (isCast_rcRxl_p12 d M N P) (isCast_rcRxl_sq8_cA d M N P),
    IsCastIso.ext (isCast_rcRxl_p13 d M N P) (isCast_rcRxl_sq8_cA' d M N P)]
  unfold rcRxl_sq8_cA rcRxl_sq8_cA' rcRbrApentStep13 rcRbrBpentStep8
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_blk8_3 _ _))))))))

/-- **Square 8** of §7.3. -/
theorem rcRxl_sq8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrApentStep13 d M N P).inv ≫ (rcRxl_p12 d M N P).hom = (rcRxl_p13 d M N P).hom ≫ (rcRbrBpentStep8 d M N P).inv :=
  xlc_sq_inv_hom (rcRxl_sq8_iso d M N P)

end TwoDualizableData
end Cattrace
