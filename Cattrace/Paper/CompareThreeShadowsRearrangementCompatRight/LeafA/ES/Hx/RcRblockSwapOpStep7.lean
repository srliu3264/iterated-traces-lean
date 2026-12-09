import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.K.P203
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcR_sideA_leaf: the bridge of `rcRblockSwapOpStep7` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST_SIGMACROSS step `rcRblockSwapOpStep7` differ as 1-cells; the Bridge is κ(w)'s tail after the 0 shared bricks read backwards, the step's cast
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

/-- **Bridge of `rcRblockSwapOpStep7`** (J pattern, cut (0, 0)): κ(w) read backwards, the step itself, κ(w′) — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcRblockSwapOpStep7 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR6Word31 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR7Word32 d M N P :=
  (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step31 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step30 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step29 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step28 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step27 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step26 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step25 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step24 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step23 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step22 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step21 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step20 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step19 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step18 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step17 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step16 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step15 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step14 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step13 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step12 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step11 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step10 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step9 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step8 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step7 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step6 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step5 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step4 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step3 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step2 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR6Step1 d M N P).symm ≪≫
    rcRblockSwapOpStep7 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step1 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step2 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step3 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step4 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step5 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step7 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step8 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step9 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step10 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step11 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step12 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step13 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step14 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step15 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step16 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step17 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step18 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step19 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step20 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step21 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step22 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step23 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step24 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step25 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step26 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step27 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step28 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step29 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step30 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step31 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step32 d M N P

/-- **The hex square of `rcRblockSwapOpStep7`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — κ(w) cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcRblockSwapOpStep7 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcRblockSwapOpStep7 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR7C d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR6C d M N P).hom ≫ (Bridge_rcRblockSwapOpStep7 d M N P).hom := by
  unfold Bridge_rcRblockSwapOpStep7 Cattrace.TwoDualizableData.RcRSideALeaf.kR6C Cattrace.TwoDualizableData.RcRSideALeaf.kR7C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
