import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.K.P203
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcR_sideA_leaf: the bridge of `rcRbrAslotStep4` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcRbrAslotStep4` differ as 1-cells; the Bridge is κ(w)'s tail after the 0 shared bricks read backwards, the step's cast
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

/-- **Bridge of `rcRbrAslotStep4`** (J pattern, cut (0, 0)): κ(w) read backwards, the step itself, κ(w′) — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcRbrAslotStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL66Word9 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL67Word16 d M N P :=
  (Cattrace.TwoDualizableData.RcRSideALeaf.kL66Step9 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL66Step8 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL66Step7 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL66Step6 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL66Step5 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL66Step4 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL66Step3 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL66Step2 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL66Step1 d M N P).symm ≪≫
    rcRbrAslotStep4 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL67Step1 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL67Step2 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL67Step3 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL67Step4 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL67Step5 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL67Step6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL67Step7 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL67Step8 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL67Step9 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL67Step10 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL67Step11 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL67Step12 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL67Step13 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL67Step14 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL67Step15 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL67Step16 d M N P

/-- **The hex square of `rcRbrAslotStep4`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — κ(w) cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcRbrAslotStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcRbrAslotStep4 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL67C d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL66C d M N P).hom ≫ (Bridge_rcRbrAslotStep4 d M N P).hom := by
  unfold Bridge_rcRbrAslotStep4 Cattrace.TwoDualizableData.RcRSideALeaf.kL66C Cattrace.TwoDualizableData.RcRSideALeaf.kL67C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
