import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.GenEqErase
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.GenLanded
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core2

/-!
# (GEN_eq) step (C), kind 3 — the whole cells of the landed prefix without a GEN step: START `rcrUnitRemove⁻¹` (the unit slot inserted; the cast of the slot erasure of `pentRnAWord0`, here in hom and inv form) and the eqToHom form of the landed `isCast_assocCounit`; the MIDDLE one, `pentRNA_eq_NB (𝟙 X)` ↔ `rcgStep51`, is `rcgSq_mid` (GenEqSquaresB, by definition); the END one, `(pentRFrameBOpen (𝟙 X))⁻¹ ≫ pentREB = eqToHom (rcgEraseB0)`, did NOT close by the generic lemmas + `tensor_mapId_eqToIso` + the assocCounit cast (stop rule: reported, not fought) and enters `GenEqHead.lean` as the hypothesis `hEnd`.

G1 hand RS, 2026-11-17 (node `lem_rcg_head_whole_cells`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory RcrRES

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- START: `rcrUnitRemove : pentRnAWord0 (𝟙 X) ≅ rcrS0` is the erasure of `pentRnAWord0` (the unitor `λ_`, a cast in the strict `B`, whiskered). -/
theorem rcgWhole_start (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcrUnitRemove d M N P).hom = eqToHom (rcgEraseA0 d M N P) := by
  simp only [rcrUnitRemove, whiskerLeftIso_hom, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, Bicategory.whiskerLeft_eqToHom]

/-- START, inverse form (the cell of `rcGenLanded`). -/
theorem rcgWhole_start_inv (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcrUnitRemove d M N P).inv = eqToHom (rcgEraseA0 d M N P).symm := by
  simp only [rcrUnitRemove, whiskerLeftIso_inv, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.inv, Bicategory.whiskerLeft_eqToHom]

/-- The eqToHom form of the landed `isCast_assocCounit`. -/
theorem assocCounit_hom_eqToHom' (X Y Z : B) : (assocCounit X Y Z).hom = eqToHom (isCast_assocCounit X Y Z).choose :=
  IsCast.eq_of (isCast_assocCounit X Y Z) _


end TwoDualizableData

end Cattrace
