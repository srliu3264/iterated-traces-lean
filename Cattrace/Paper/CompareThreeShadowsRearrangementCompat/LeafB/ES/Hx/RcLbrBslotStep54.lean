import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.K.P160
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcL_sideB_leaf: the bridge of `rcLbrBslotStep54` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcLbrBslotStep54` differ as 1-cells; the Bridge is κ(w)'s tail after the 0 shared bricks read backwards, the step's cast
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

/-- **Bridge of `rcLbrBslotStep54`** (J pattern, cut (0, 0)): κ(w) read backwards, the step itself, κ(w′) — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcLbrBslotStep54 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kR125Word4 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR126Word8 d M N P :=
  (Cattrace.TwoDualizableData.RcLSideBLeaf.kR125Step4 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR125Step3 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR125Step2 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR125Step1 d M N P).symm ≪≫
    rcLbrBslotStep54 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR126Step1 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR126Step2 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR126Step3 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR126Step4 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR126Step5 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR126Step6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR126Step7 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR126Step8 d M N P

/-- **The hex square of `rcLbrBslotStep54`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — κ(w) cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcLbrBslotStep54 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLbrBslotStep54 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR126C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR125C d M N P).hom ≫ (Bridge_rcLbrBslotStep54 d M N P).hom := by
  unfold Bridge_rcLbrBslotStep54 Cattrace.TwoDualizableData.RcLSideBLeaf.kR125C Cattrace.TwoDualizableData.RcLSideBLeaf.kR126C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
