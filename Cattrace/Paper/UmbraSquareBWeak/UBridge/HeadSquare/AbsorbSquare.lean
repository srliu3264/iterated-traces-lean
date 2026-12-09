import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.AbsorbSquareAbstract
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Reduction
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockCastsMap2
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The absorption square of the head square: proved

One theorem, proved, no `sorry` (proved by SHEAF G4 hand UM, 2026-12-02):

`ShadowEventsUpper.headAbsorbSquare dR dS M N : HeadAbsorbSquare dR dS M N`,

for raw upper events `dR`, `dS` (duals `R'`, `S'`, sources `c_R`, `c_S`) and boxes `M : R ⟶ S`, `N : S ⟶ R`. The proposition — marked
(LC) in the declaration docstring — is stated in `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut`; it is one of the seven
block squares of the head square `KappaHeadSquarePrime dR dS M N`. It says: the inverse mirror head swap
`(headSwapMirror dS dR N M)⁻¹` of the exchanged data — its cells are `s1Mirror` and `s2Mirror` — equals the absorption
`sourcePassAbsorb c_M c″` of the block crossing at the sources with the boxes read in, `c_M = headSrc dR M = c_R ⊙ (U_{R'} ⊗ M)` and
`c″ = headSrc dS N = c_S ⊙ (U_{S'} ⊗ N)`, between the tensorators `headSrcSplit dS dR N M`, inverted, and `headSrcSplit dR dS M N`.
The absorption is the pseudonaturality cell `braidNat c_M c″` followed by the unit cell `braidUnitRunitInvIso : R•_I ⊙ b_{I,I} ≅ R•_I`.

**The class.** Typed over `SymmetricMonoidalBicategoryWeak`, and the theorem binds it. The events are raw: no relation between source
and sink is used.

**Proof.** The pseudonaturality cell of the braiding at the composite sources `c_M`, `c″` is the pasting of `braidNat c_R c_S` and
`braidNat (U_{R'} ⊗ M) (U_{S'} ⊗ N)` between the tensorators: the landed `braidNat_comp_conj_weak`
(`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a`) at two identity isomorphisms, which
`xtb_map₂Iso_prod_refl_refl` (`Cattrace.Bicategory.Monoidal.ShadowThreeBlockCastsMap2`) removes; `squarePaste`
(`Cattrace.Bicategory.Monoidal.SlotRemovalSteps`) is unfolded. With this as its first hypothesis and the texts of the head swap and
of the absorption as the other two, the abstract pasting `Cattrace.KappaHeadAbsorbAbstract.absorb_abs`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.AbsorbSquareAbstract`) gives the square: the unit cell slides past a
tensorator by the interchange law. The unit cell `braidUnitRunitInvIso` enters as a letter on both sides: no fact about it is used.

**Source.** No document states it; the absorption square is a block of the cut of the head square made in this formalization.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R)

/-- **(LC), the absorption square** (PROVED). Raw events, no triangle 2-cell, no syllepsis. -/
theorem headAbsorbSquare : HeadAbsorbSquare dR dS M N := by
  unfold HeadAbsorbSquare
  have hc : braidNat (headSrc dR M) (headSrc dS N) = _ :=
    braidNat_comp_conj_weak (Iso.refl (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M))) (Iso.refl (dS.coev ≫ (𝟙 dS.dual ⊗ₘ N)))
  have key := Cattrace.KappaHeadAbsorbAbstract.absorb_abs (r := runitInv (unitObj B))
    (braidUnitRunitInvIso (B := B)).hom (braidNat dR.coev dS.coev).hom
    (braidNat (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)).hom (braidNat (headSrc dR M) (headSrc dS N)).hom
    (headSrcSplit dS dR N M) (headSrcSplit dR dS M N)
    (headSwapMirror dS dR N M).inv (sourcePassAbsorb (headSrc dR M) (headSrc dS N)).hom
    (by
      rw [hc, xtb_map₂Iso_prod_refl_refl, xtb_map₂Iso_prod_refl_refl]
      simp only [headSrcSplit, squarePaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
        Iso.refl_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv]
      bicategory)
    (by
      simp only [headSwapMirror, s1Mirror, s2Mirror, bicategoricalIsoComp, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv,
        Iso.symm_hom, Iso.refl_inv, Iso.refl_hom, whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeftIso_hom,
        whiskerRightIso_hom]
      bicategory)
    (by
      simp only [sourcePassAbsorb, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom]
      bicategory)
  apply Iso.ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom]
  refine Eq.trans ?_ (key.trans ?_) <;> bicategory

end ShadowEventsUpper

end Cattrace
