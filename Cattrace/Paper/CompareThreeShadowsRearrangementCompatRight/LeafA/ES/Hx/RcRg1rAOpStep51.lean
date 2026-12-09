import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.K.P203
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcR_sideA_leaf: the bridge of `rcRg1rAOpStep51` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcRg1rAOpStep51` differ as 1-cells; the Bridge is κ(w)'s tail after the 0 shared bricks read backwards, the step's cast
re-spelled at the common words, κ(w′)'s tail after its 0 shared bricks; the hex is PROVED by the faces below (far commutations of the cast past the shared bricks, cast segments).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- **Bridge of `rcRg1rAOpStep51`** (J pattern, cut (0, 0)): κ(w) read backwards, the step itself, κ(w′) — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcRg1rAOpStep51 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL50Word13 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL51Word3 d M N P :=
  (Cattrace.TwoDualizableData.RcRSideALeaf.kL50Step13 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL50Step12 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL50Step11 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL50Step10 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL50Step9 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL50Step8 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL50Step7 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL50Step6 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL50Step5 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL50Step4 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL50Step3 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL50Step2 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL50Step1 d M N P).symm ≪≫
    rcRg1rAOpStep51 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL51Step1 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL51Step2 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL51Step3 d M N P

/-- **The hex square of `rcRg1rAOpStep51`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — κ(w) cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcRg1rAOpStep51 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcRg1rAOpStep51 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL51C d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL50C d M N P).hom ≫ (Bridge_rcRg1rAOpStep51 d M N P).hom := by
  unfold Bridge_rcRg1rAOpStep51 Cattrace.TwoDualizableData.RcRSideALeaf.kL50C Cattrace.TwoDualizableData.RcRSideALeaf.kL51C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
