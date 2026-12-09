import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.K.P160
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcL_sideB_leaf: the bridge of `rcLg1sBOpStep34` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST_OPEN step `rcLg1sBOpStep34` differ as 1-cells; the Bridge is κ(w)'s tail after the 0 shared bricks read backwards, the step's cast
re-spelled at the common words, κ(w′)'s tail after its 0 shared bricks; the hex is PROVED by the faces below (far commutations of the cast past the shared bricks, cast segments).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- **Bridge of `rcLg1sBOpStep34`** (J pattern, cut (0, 0)): κ(w) read backwards, the step itself, κ(w′) — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcLg1sBOpStep34 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Word28 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR34Word13 d M N P :=
  (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step28 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step27 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step26 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step25 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step24 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step23 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step22 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step21 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step20 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step19 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step18 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step17 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step16 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step15 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step14 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step13 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step12 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step11 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step10 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step9 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step8 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step7 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step6 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step5 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step4 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step3 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step2 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33Step1 d M N P).symm ≪≫
    rcLg1sBOpStep34 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR34Step1 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR34Step2 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR34Step3 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR34Step4 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR34Step5 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR34Step6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR34Step7 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR34Step8 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR34Step9 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR34Step10 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR34Step11 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR34Step12 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR34Step13 d M N P

/-- **The hex square of `rcLg1sBOpStep34`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — κ(w) cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcLg1sBOpStep34 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLg1sBOpStep34 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR34C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR33C d M N P).hom ≫ (Bridge_rcLg1sBOpStep34 d M N P).hom := by
  unfold Bridge_rcLg1sBOpStep34 Cattrace.TwoDualizableData.RcLSideBLeaf.kR33C Cattrace.TwoDualizableData.RcLSideBLeaf.kR34C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
