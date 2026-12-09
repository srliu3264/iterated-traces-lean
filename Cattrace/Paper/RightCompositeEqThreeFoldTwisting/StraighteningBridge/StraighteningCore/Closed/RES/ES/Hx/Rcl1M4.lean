import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.K.P116
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcrRES: the bridge of `rcl1M4` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcl1M4` differ as 1-cells; the Bridge is κ(w)'s tail after the 0 shared bricks read backwards, the step's cast
re-spelled at the common words, κ(w′)'s tail after its 0 shared bricks; the hex is PROVED by the faces below (far commutations of the cast past the shared bricks, cast segments).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcrRES

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- **Bridge of `rcl1M4`** (J pattern, cut (0, 0)): κ(w) read backwards, the step itself, κ(w′) — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcl1M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL0Word15 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL1Word14 d M N P :=
  (Cattrace.TwoDualizableData.RcrRES.kL0Step15 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL0Step14 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL0Step13 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL0Step12 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL0Step11 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL0Step10 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL0Step9 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL0Step8 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL0Step7 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL0Step6 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL0Step5 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL0Step4 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL0Step3 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL0Step2 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL0Step1 d M N P).symm ≪≫
    rcl1M4 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL1Step1 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL1Step2 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL1Step3 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL1Step4 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL1Step5 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL1Step6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL1Step7 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL1Step8 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL1Step9 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL1Step10 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL1Step11 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL1Step12 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL1Step13 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL1Step14 d M N P

/-- **The hex square of `rcl1M4`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — κ(w) cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcl1M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcl1M4 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL1C d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL0C d M N P).hom ≫ (Bridge_rcl1M4 d M N P).hom := by
  unfold Bridge_rcl1M4 Cattrace.TwoDualizableData.RcrRES.kL0C Cattrace.TwoDualizableData.RcrRES.kL1C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]


end

end RcrRES

end TwoDualizableData

end Cattrace
