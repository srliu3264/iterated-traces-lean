import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region7a
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.NecklaceMoves

/-!
# Region 6e₅a: the slide of a strand across a composite / a 2-cell — WEAK twins (bricks N1, N2)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.4.3, bricks N1/N2). The slides of the
moving strand `S` in `M₅` (`braidNat (𝟙 S) (braid W S')`, `braidNat (𝟙 S) (braid Z R')`) are decomposed to strand level by three generic facts about
the pseudonatural braiding at `(𝟙 Z, −)`: naturality in the event (a 2-cell `μ`), the composition axiom (a composite event `g ⊙ g'`), and their
combination. The library states them in `Cattrace.Bicategory.Monoidal.SlotUnitForms.AcrossSq` (`braidNat_comp_conj`, `braidNat_id_conj`,
`braidNat_id_comp`) under the QUASISTRICT binder `[SyllepticMonoidalBicategory B]`, unusable here; their proofs use only the weak-generic
`braidNat_natural` (BraidingNaturality) and `braidNat_comp` (SlotRemovalSteps), so this module states the three WEAK twins
(`[BraidedMonoidalBicategoryStructWeak B]`) by the same proofs, suffixed `_weak`; cite these, not the quasistrict ones.

Mirror dictionary for BB: generic bricks, reuse (the mirror's moving strand sits in the second slot: the twins with `braidNat (−) (𝟙 Z)`,
`trWhisk`/`tlWhisk` exchanged, `tensorRightComp`/`tensorLeftComp` exchanged — a mirror module if the mirror chain needs them).
-/

universe w v u
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- `braidNat u v` for `u ≅ f ⊙ f'`, `v ≅ g ⊙ g'` is the pasting of `braidNat f g` and `braidNat f' g'` between the tensorators (weak twin of
`braidNat_comp_conj`). -/
theorem braidNat_comp_conj_weak {X X' X'' Y Y' Y'' : B} {f : X ⟶ X'} {f' : X' ⟶ X''} {g : Y ⟶ Y'} {g' : Y' ⟶ Y''}
    {u : X ⟶ X''} {v : Y ⟶ Y''} (I₁ : u ≅ f ≫ f') (I₂ : v ≅ g ≫ g') :
    braidNat u v =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod I₁ I₂) ≪≫ (tensorFun B).mapComp (f ×ₘ g) (f' ×ₘ g'))
          (braid X'' Y'') ≪≫
        squarePaste (braidNat f g) (braidNat f' g') ≪≫
        whiskerLeftIso (braid X Y)
          ((tensorFun B).map₂Iso (Iso.prod I₂ I₁) ≪≫ (tensorFun B).mapComp (g ×ₘ f) (g' ×ₘ f')).symm := by
  have hn := braidNat_natural I₁.hom I₂.hom
  rw [braidNat_comp] at hn
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at hn
  rw [← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom, ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom] at hn
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [← cancel_mono (braid X Y ◁ ((tensorFun B).map₂Iso (Iso.prod I₂ I₁)).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  exact hn.symm

/-- N2: `braidNat (𝟙 Z) (g ⊙ g')` is the pasting of `braidNat (𝟙 Z) g` and `braidNat (𝟙 Z) g'` between the tensorators `tensorLeftComp`,
`tensorRightComp` (weak twin of `braidNat_id_comp`). -/
theorem braidNat_id_comp_weak (Z : B) {Y Y' Y'' : B} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    braidNat (𝟙 Z) (g ≫ g') =
      whiskerRightIso (tensorLeftComp Z g g').symm (braid Z Y'') ≪≫
        squarePaste (braidNat (𝟙 Z) g) (braidNat (𝟙 Z) g') ≪≫
        whiskerLeftIso (braid Z Y) (tensorRightComp g g' Z) := by
  rw [braidNat_comp_conj_weak (λ_ (𝟙 Z)).symm (Iso.refl (g ≫ g'))]
  rfl

/-- N1: `braidNat (𝟙 Z) −` is natural in the event: along `μ : G' ≅ G` it is conjugated by `tlWhisk Z μ` and `trWhisk μ Z` (weak twin of
`braidNat_id_conj`). -/
theorem braidNat_id_conj_weak (Z : B) {W W' : B} {G' G : W ⟶ W'} (μ : G' ≅ G) :
    braidNat (𝟙 Z) G =
      whiskerRightIso (tlWhisk Z μ).symm (braid Z W') ≪≫ braidNat (𝟙 Z) G' ≪≫
        whiskerLeftIso (braid Z W) (trWhisk μ Z) := by
  have hn := braidNat_natural (𝟙 (𝟙 Z)) μ.hom
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, tlWhisk, trWhisk,
    PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_inv, Iso.prod_hom, Iso.refl_inv, Iso.refl_hom]
  rw [← hn, ← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
  have : (𝟙 (𝟙 Z) ×ₘ μ.inv) ≫ (𝟙 (𝟙 Z) ×ₘ μ.hom) = 𝟙 _ := Prod.ext (by simp) (by simp)
  rw [this, PrelaxFunctor.map₂_id, Bicategory.id_whiskerRight, Category.id_comp]

end BraidedMonoidalBicategory
end Cattrace
