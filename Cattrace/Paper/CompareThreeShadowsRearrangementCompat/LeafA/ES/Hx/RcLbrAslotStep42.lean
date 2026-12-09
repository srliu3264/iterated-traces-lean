import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.K.P251
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcL_sideA_leaf: the bridge of `rcLbrAslotStep42` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcLbrAslotStep42` differ as 1-cells; the Bridge is κ(w)'s tail after the 0 shared bricks read backwards, the step's cast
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

/-- **Bridge of `rcLbrAslotStep42`** (J pattern, cut (0, 0)): κ(w) read backwards, the step itself, κ(w′) — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcLbrAslotStep42 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL76Word4 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL77Word8 d M N P :=
  (Cattrace.TwoDualizableData.RcLSideALeaf.kL76Step4 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL76Step3 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL76Step2 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL76Step1 d M N P).symm ≪≫
    rcLbrAslotStep42 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL77Step1 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL77Step2 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL77Step3 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL77Step4 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL77Step5 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL77Step6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL77Step7 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL77Step8 d M N P

/-- **The hex square of `rcLbrAslotStep42`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — κ(w) cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcLbrAslotStep42 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLbrAslotStep42 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL77C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL76C d M N P).hom ≫ (Bridge_rcLbrAslotStep42 d M N P).hom := by
  unfold Bridge_rcLbrAslotStep42 Cattrace.TwoDualizableData.RcLSideALeaf.kL76C Cattrace.TwoDualizableData.RcLSideALeaf.kL77C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
