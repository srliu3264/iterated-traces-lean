import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.K.P116
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcrRES: the bridge of `rcgStep74` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST_OPEN step `rcgStep74` differ as 1-cells; the Bridge is κ(w)'s tail after the 0 shared bricks read backwards, the step's cast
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

/-- **Bridge of `rcgStep74`** (J pattern, cut (0, 0)): κ(w) read backwards, the step itself, κ(w′) — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcgStep74 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kR95Word10 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kR96Word12 d M N P :=
  (Cattrace.TwoDualizableData.RcrRES.kR95Step10 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR95Step9 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR95Step8 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR95Step7 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR95Step6 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR95Step5 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR95Step4 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR95Step3 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR95Step2 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR95Step1 d M N P).symm ≪≫
    rcgStep74 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR96Step1 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR96Step2 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR96Step3 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR96Step4 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR96Step5 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR96Step6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR96Step7 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR96Step8 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR96Step9 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR96Step10 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR96Step11 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR96Step12 d M N P

/-- **The hex square of `rcgStep74`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — κ(w) cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcgStep74 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep74 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR96C d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kR95C d M N P).hom ≫ (Bridge_rcgStep74 d M N P).hom := by
  unfold Bridge_rcgStep74 Cattrace.TwoDualizableData.RcrRES.kR95C Cattrace.TwoDualizableData.RcrRES.kR96C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]


end

end RcrRES

end TwoDualizableData

end Cattrace
