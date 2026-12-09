import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.K.P160
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcL_sideB_leaf: the bridge of `pentLRhoBStep6` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST_SIGMACROSS step `pentLRhoBStep6` differ as 1-cells; the Bridge is κ(w)'s tail after the 0 shared bricks read backwards, the step's cast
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

/-- **Bridge of `pentLRhoBStep6`** (J pattern, cut (0, 0)): κ(w) read backwards, the step itself, κ(w′) — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_pentLRhoBStep6 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kL4Word13 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kL5Word14 d M N P :=
  (Cattrace.TwoDualizableData.RcLSideBLeaf.kL4Step13 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kL4Step12 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kL4Step11 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kL4Step10 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kL4Step9 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kL4Step8 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kL4Step7 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kL4Step6 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kL4Step5 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kL4Step4 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kL4Step3 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kL4Step2 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kL4Step1 d M N P).symm ≪≫
    pentLRhoBStep6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kL5Step1 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kL5Step2 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kL5Step3 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kL5Step4 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kL5Step5 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kL5Step6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kL5Step7 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kL5Step8 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kL5Step9 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kL5Step10 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kL5Step11 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kL5Step12 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kL5Step13 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kL5Step14 d M N P

/-- **The hex square of `pentLRhoBStep6`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — κ(w) cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_pentLRhoBStep6 (d : TwoDualizableData A) (M N P : A ⟶ A) : (pentLRhoBStep6 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kL5C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kL4C d M N P).hom ≫ (Bridge_pentLRhoBStep6 d M N P).hom := by
  unfold Bridge_pentLRhoBStep6 Cattrace.TwoDualizableData.RcLSideBLeaf.kL4C Cattrace.TwoDualizableData.RcLSideBLeaf.kL5C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
