import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.K.P170
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcL_sideB_leaf: the bridge of `rcLg1sBOpStep60` (plan (b′) 2026-10-31; RESIDUE_R, G3)
The two κ-ends of the [CAST] step `rcLg1sBOpStep60` (Step 60: (B5) the block of `ZPC2` with its enclosed `E6` slides over `ebA*`.) differ as 1-cells: κ(w) = `kR59` ends `Cc, C1, Eb, C5, M, N, G1, G2a, G2b, s2, s3, Ed, E6, ZPC2, Ca`, κ(w′) = `kR60` ends `Cc, C1, Eb, C5, M, N, G1, G2a, G2b, s2, s3, s4, Ed, E6, Ca, ZPC2` (the
crossing `s4` appears and `Ca` passes `ZPC2`). The runs share no brick (their first bricks `Ed` past `ZPC2` are spelled on either side of `s4`:
`sinkBottomPast` against `tlComp₂₂Top (sinkTopEmptyPast …)`), so the Bridge is the connecting run of kit cells through the step's own words:
κ(w) read backwards (`kR59Step2⁻¹ ≫ kR59Step1⁻¹`), the step's own cast `rcLg1sBOpStep60` at its own word (`kR59Word0` is `rcLg1sBOpWord59` verbatim,
`kR60Word0` is `rcLg1sBOpWord60`), then κ(w′) forwards (`kR60Step1 ≫ kR60Step2 ≫ kR60Step3`). No new cast, no new Σ, no 1-cell equation.
PENDING (the designer's far-commutation generator, from the engine-run spec `runspecs/rcLg1sBOpStep60.py`):
    theorem hex_rcLg1sBOpStep60 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLg1sBOpStep60 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR60C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR59C d M N P).hom ≫ (Bridge_rcLg1sBOpStep60 d M N P).hom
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

/-- **Bridge of `rcLg1sBOpStep60`**: κ(w)'s end word ≅ κ(w′)'s end word — κ(w) = `kR59` read backwards, the step's own cast at its own word, κ(w′) = `kR60`
forwards (all kit cells of the κ-runs and the step; no new cast, no new Σ). -/
noncomputable def Bridge_rcLg1sBOpStep60 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR59Word2 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR60Word3 d M N P :=
  (Cattrace.TwoDualizableData.RcLSideBLeaf.kR59Step2 d M N P).symm ≪≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR59Step1 d M N P).symm ≪≫
    rcLg1sBOpStep60 d M N P ≪≫ Cattrace.TwoDualizableData.RcLSideBLeaf.kR60Step1 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR60Step2 d M N P ≪≫ Cattrace.TwoDualizableData.RcLSideBLeaf.kR60Step3 d M N P


/-! ## The hex square, by the designer's far-commutation generator (plan (b′), 2026-10-31): 0 faces (0 far, 0 cast segments). -/

/-- **The hex square of `rcLg1sBOpStep60`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — 0 faces between the shared bricks (far commutations of the step's cast, cast segments), then κ(w)'s tail cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcLg1sBOpStep60 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep60 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR60C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR59C d M N P).hom ≫ (Bridge_rcLg1sBOpStep60 d M N P).hom := by
  unfold Bridge_rcLg1sBOpStep60 Cattrace.TwoDualizableData.RcLSideBLeaf.kR59C Cattrace.TwoDualizableData.RcLSideBLeaf.kR60C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
