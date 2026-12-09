import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.K.P116
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcrRES: the bridge of `rcbStep17` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcbStep17` differ as 1-cells; the Bridge is κ(w)'s tail after the 0 shared bricks read backwards, the step's cast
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

/-- **Bridge of `rcbStep17`** (J pattern, cut (0, 0)): κ(w) read backwards, the step itself, κ(w′) — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcbStep17 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kR16Word23 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kR17Word16 d M N P :=
  (Cattrace.TwoDualizableData.RcrRES.kR16Step23 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step22 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step21 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step20 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step19 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step18 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step17 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step16 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step15 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step14 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step13 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step12 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step11 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step10 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step9 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step8 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step7 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step6 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step5 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step4 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step3 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step2 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR16Step1 d M N P).symm ≪≫
    rcbStep17 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR17Step1 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR17Step2 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR17Step3 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR17Step4 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR17Step5 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR17Step6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR17Step7 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR17Step8 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR17Step9 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR17Step10 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR17Step11 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR17Step12 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR17Step13 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR17Step14 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR17Step15 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR17Step16 d M N P

/-- **The hex square of `rcbStep17`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — κ(w) cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcbStep17 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcbStep17 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR17C d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kR16C d M N P).hom ≫ (Bridge_rcbStep17 d M N P).hom := by
  unfold Bridge_rcbStep17 Cattrace.TwoDualizableData.RcrRES.kR16C Cattrace.TwoDualizableData.RcrRES.kR17C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]


end

end RcrRES

end TwoDualizableData

end Cattrace
