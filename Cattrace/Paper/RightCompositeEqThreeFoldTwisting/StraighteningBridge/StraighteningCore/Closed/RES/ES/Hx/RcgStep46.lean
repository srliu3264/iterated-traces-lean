import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.K.P116
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcrRES: the bridge of `rcgStep46` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcgStep46` differ as 1-cells; the Bridge is κ(w)'s tail after the 0 shared bricks read backwards, the step's cast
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

/-- **Bridge of `rcgStep46`** (J pattern, cut (0, 0)): κ(w) read backwards, the step itself, κ(w′) — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcgStep46 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kR67Word3 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kR68Word4 d M N P :=
  (Cattrace.TwoDualizableData.RcrRES.kR67Step3 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR67Step2 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR67Step1 d M N P).symm ≪≫
    rcgStep46 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR68Step1 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR68Step2 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR68Step3 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR68Step4 d M N P

/-- **The hex square of `rcgStep46`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — κ(w) cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcgStep46 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep46 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR68C d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kR67C d M N P).hom ≫ (Bridge_rcgStep46 d M N P).hom := by
  unfold Bridge_rcgStep46 Cattrace.TwoDualizableData.RcrRES.kR67C Cattrace.TwoDualizableData.RcrRES.kR68C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]


end

end RcrRES

end TwoDualizableData

end Cattrace
