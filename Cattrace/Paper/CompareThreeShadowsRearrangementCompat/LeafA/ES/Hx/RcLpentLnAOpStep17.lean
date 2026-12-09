import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.K.P251
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcL_sideA_leaf: the bridge of `rcLpentLnAOpStep17` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcLpentLnAOpStep17` differ as 1-cells; the Bridge is κ(w)'s tail after the 0 shared bricks read backwards, the step's cast
re-spelled at the common words, κ(w′)'s tail after its 0 shared bricks; the hex is PROVED by the faces below (far commutations of the cast past the shared bricks, cast segments).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- **Bridge of `rcLpentLnAOpStep17`** (J pattern, cut (0, 0)): κ(w) read backwards, the step itself, κ(w′) — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcLpentLnAOpStep17 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR62Word24 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR63Word15 d M N P :=
  (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step24 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step23 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step22 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step21 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step20 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step19 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step18 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step17 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step16 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step15 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step14 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step13 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step12 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step11 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step10 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step9 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step8 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step7 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step6 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step5 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step4 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step3 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step2 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR62Step1 d M N P).symm ≪≫
    rcLpentLnAOpStep17 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR63Step1 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR63Step2 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR63Step3 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR63Step4 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR63Step5 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR63Step6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR63Step7 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR63Step8 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR63Step9 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR63Step10 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR63Step11 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR63Step12 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR63Step13 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR63Step14 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR63Step15 d M N P

/-- **The hex square of `rcLpentLnAOpStep17`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — κ(w) cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcLpentLnAOpStep17 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLpentLnAOpStep17 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR63C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR62C d M N P).hom ≫ (Bridge_rcLpentLnAOpStep17 d M N P).hom := by
  unfold Bridge_rcLpentLnAOpStep17 Cattrace.TwoDualizableData.RcLSideALeaf.kR62C Cattrace.TwoDualizableData.RcLSideALeaf.kR63C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
