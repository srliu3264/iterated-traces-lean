import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningBridge
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Glue
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Fold
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Bridge
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Boundaries
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Paper
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Chains
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitLeafCasts
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools
import Cattrace.Bicategory.Monoidal.BraidingNatRunitInv
import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3
import Cattrace.Paper.ShadowThreeBlockOpeningUpper.Dictionary

/-!
# `rcrRS_squares`, core III: the cast cells of the hand's run

`rcl1AStep3`, `rcl1AStep4` and `rcbStep1 … rcbStep17` are casts under the quasistrict ruling (the kit's `kit_closure`), and so is
their chain (`rs_castChain`).
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace.RSCore
open TwoDualizableData MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory ShadowDatum Cattrace.CastConj
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid
noncomputable section
variable (d : TwoDualizableData A) (M N P : A ⟶ A)

theorem rs_k1 : IsCast (rcl1AStep3 d M N P).hom := by kit_closure
theorem rs_k2 : IsCast (rcl1AStep4 d M N P).hom := by kit_closure
theorem rs_k3 : IsCast (rcbStep1 d M N P).hom := by kit_closure
theorem rs_k4 : IsCast (rcbStep2 d M N P).hom := by kit_closure
theorem rs_k5 : IsCast (rcbStep3 d M N P).hom := by kit_closure
theorem rs_k6 : IsCast (rcbStep4 d M N P).hom := by kit_closure
theorem rs_k7 : IsCast (rcbStep5 d M N P).hom := by kit_closure
theorem rs_k8 : IsCast (rcbStep6 d M N P).hom := by kit_closure
theorem rs_k9 : IsCast (rcbStep7 d M N P).hom := by kit_closure
theorem rs_k10 : IsCast (rcbStep8 d M N P).hom := by kit_closure
theorem rs_k11 : IsCast (rcbStep9 d M N P).hom := by kit_closure
theorem rs_k12 : IsCast (rcbStep10 d M N P).hom := by kit_closure
theorem rs_k13 : IsCast (rcbStep11 d M N P).hom := by kit_closure
theorem rs_k14 : IsCast (rcbStep12 d M N P).hom := by kit_closure
theorem rs_k15 : IsCast (rcbStep13 d M N P).hom := by kit_closure
theorem rs_k16 : IsCast (rcbStep14 d M N P).hom := by kit_closure
theorem rs_k17 : IsCast (rcbStep15 d M N P).hom := by kit_closure
theorem rs_k18 : IsCast (rcbStep16 d M N P).hom := by kit_closure
theorem rs_k19 : IsCast (rcbStep17 d M N P).hom := by kit_closure

/-- The 19 cast steps between the insertions and the first Σ of the bridge, as one cast (the rewrite rules composed). -/
theorem rs_castChain : IsCast ((rcl1AStep3 d M N P).hom ≫ (rcl1AStep4 d M N P).hom ≫ (rcbStep1 d M N P).hom ≫ (rcbStep2 d M N P).hom ≫
    (rcbStep3 d M N P).hom ≫ (rcbStep4 d M N P).hom ≫ (rcbStep5 d M N P).hom ≫ (rcbStep6 d M N P).hom ≫ (rcbStep7 d M N P).hom ≫
    (rcbStep8 d M N P).hom ≫ (rcbStep9 d M N P).hom ≫ (rcbStep10 d M N P).hom ≫ (rcbStep11 d M N P).hom ≫ (rcbStep12 d M N P).hom ≫
    (rcbStep13 d M N P).hom ≫ (rcbStep14 d M N P).hom ≫ (rcbStep15 d M N P).hom ≫ (rcbStep16 d M N P).hom ≫ (rcbStep17 d M N P).hom) := by
  rw [(rs_k1 d M N P).eq_eqToHom, (rs_k2 d M N P).eq_eqToHom, (rs_k3 d M N P).eq_eqToHom, (rs_k4 d M N P).eq_eqToHom,
    (rs_k5 d M N P).eq_eqToHom, (rs_k6 d M N P).eq_eqToHom, (rs_k7 d M N P).eq_eqToHom, (rs_k8 d M N P).eq_eqToHom,
    (rs_k9 d M N P).eq_eqToHom, (rs_k10 d M N P).eq_eqToHom, (rs_k11 d M N P).eq_eqToHom, (rs_k12 d M N P).eq_eqToHom,
    (rs_k13 d M N P).eq_eqToHom, (rs_k14 d M N P).eq_eqToHom, (rs_k15 d M N P).eq_eqToHom, (rs_k16 d M N P).eq_eqToHom,
    (rs_k17 d M N P).eq_eqToHom, (rs_k18 d M N P).eq_eqToHom, (rs_k19 d M N P).eq_eqToHom]
  simp only [eqToHom_trans]
  exact IsCast.eqToHom _
end
end Cattrace.RSCore
