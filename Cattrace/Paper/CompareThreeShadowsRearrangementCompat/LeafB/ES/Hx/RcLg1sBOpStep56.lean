import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.K.P160
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcL_sideB_leaf: the bridge of `rcLg1sBOpStep56` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcLg1sBOpStep56` differ as 1-cells; the Bridge is κ(w)'s tail after the 0 shared bricks read backwards, the step's cast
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

/-- **Bridge of `rcLg1sBOpStep56`** (J pattern, cut (0, 0)): κ(w) read backwards, the step itself, κ(w′) — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcLg1sBOpStep56 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kR55Word1 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR56Word2 d M N P :=
  (Cattrace.TwoDualizableData.RcLSideBLeaf.kR55Step1 d M N P).symm ≪≫
    rcLg1sBOpStep56 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR56Step1 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR56Step2 d M N P

/-- **The hex square of `rcLg1sBOpStep56`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — κ(w) cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcLg1sBOpStep56 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLg1sBOpStep56 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR56C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR55C d M N P).hom ≫ (Bridge_rcLg1sBOpStep56 d M N P).hom := by
  unfold Bridge_rcLg1sBOpStep56 Cattrace.TwoDualizableData.RcLSideBLeaf.kR55C Cattrace.TwoDualizableData.RcLSideBLeaf.kR56C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
