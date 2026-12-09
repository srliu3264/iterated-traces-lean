import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.BraidingNatRunitInv
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TriangleCoherence
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageSquaresRB

/-!
# The braid of `Y` past a creation `R•_X ⊙ (U_X ⊗ E)`, with a block `P` on the created strand
(`lem_right_composite_opening_braid_cancellation`)

For a 1-cell `E : I ⟶ Y ⊗ X` (a source event, `E*_y` of a 2-dualizable datum) and a block `P : X ⟶ X` sitting, after the braid, on
the strand created by `E` (as `(U_X ⊗ (U_Y ⊗ P)) ⊗ U_Y`), the braid `b_{Y, X ⊗ (Y ⊗ X)}` after the creation `R•_X ⊙ (U_X ⊗ E)` on the
strand `X` can be moved before it in two ways: by the pseudonaturality of `b` at the creation (`braidNat`, then Stay's `μ` for `R•`,
the naturality of `a•` at `(U_X, E, U_Y)`, the block past `a•_{X,Y⊗X,Y}` backwards, `pentRevShift`, the block past `U_X ⊗ a_{Y,X,Y}`: the
generator's route, `upperTriangleOpen`), or by the route of `κ°`/`conn'` (`runitInvTensor`, the naturality of `a`, `pentagonInvPairMirror`
on `a•_{X,Y,X} ⊗ U`, the block past `a_{X,Y⊗X,Y}`, the hexagon `R`, the interchange with `E`, the naturality of `R•` at the braid,
`runitInvTensor⁻¹`, the braid of `Y` past `E` to `b_{Y,I}` and `b_{Y,I}` undone against `R•_Y` by `braidUnitInvZeta`, the block past
`U_X ⊗ a_{Y,X,Y}`). The two agree (`braidCreationPass_eq`): the one place in the right opening bridge where the braiding is compared
on the two sides. The block is passive (it passes two associators on each side by their naturality); it has to be in the word because
it lives on the strand created inside the triangle and cannot leave the word of the comparison.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

/-- Unfold `⊗≫` and the iso constructors to explicit structural 2-cells (the normal form `bicategory` reads). -/
local macro "bcp_norm" : tactic => `(tactic| simp only [bicategoricalComp, bicategoricalIsoComp,
  BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
  BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left_iso,
  BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso,
  BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso, Iso.trans_hom, Iso.symm_hom,
  Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv,
  whiskerLeftIso_inv, id_whiskerRight, Bicategory.whiskerLeft_id, Bicategory.whiskerLeft_comp, comp_whiskerRight,
  Category.id_comp, Category.comp_id, Category.assoc])

section Helpers


section Monoidal

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- (H5) `pentagonInvPairMirror` is the unit of `a_{X,Y⊗Z,W}` followed by `pentRevShift`. -/
theorem pentagonInvPairMirror_hom_eq (X Y Z W : B) :
    (pentagonInvPairMirror X Y Z W).hom =
      (λ_ _).inv ≫ (assocUnit X (Y ⊗ Z) W).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        assoc X (Y ⊗ Z) W ◁ (pentRevShift X Y Z W).hom := by
  simp only [pentagonInvPairMirror, pentRevShift, varSrcFirst, whiskerLeftEquivUnit, Iso.trans_hom, Iso.symm_hom,
    Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight,
    Bicategory.whiskerLeft_comp]

/-- (H4') The unit of `a` passes the 1-cell `(f ⊗ g) ⊗ h`: the modification axiom `assocUnit_isModif` solved for
`(a•)_{(f,g,h)}⁻¹`. -/
theorem assocUnit_pass {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (assocUnit X Y Z).hom ▷ ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ _ _ _).hom ≫ assoc X Y Z ◁ (assocInvNat f g h).inv =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom ≫ (α_ _ _ _).inv ≫
        (assocNat f g h).hom ▷ assocInv X' Y' Z' ≫ (α_ _ _ _).hom := by
  have E := (assocUnit_isModif f g h).eq
  simp only [compNat_hom, idNat_hom, Category.assoc] at E
  rw [← cancel_mono (assoc X Y Z ◁ (assocInvNat f g h).hom ≫ (α_ _ _ _).inv)]
  simp only [Category.assoc, E, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id_assoc]

end Monoidal

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStruct B]

/-- (H1) The composition axiom of the braiding at `(U_Y, g ⊙ g')`, with the tensorators of the two routes:
`braidNat_comp_hom'` at `(𝟙 Y, 𝟙 Y, g, g')` corrected by the unitor `l_{U_Y}` through `braidNat_natural`. -/
theorem braidNat_id_comp_tensorators (Y : B) {A A' A'' : B} (g : A ⟶ A') (g' : A' ⟶ A'') :
    (tensorLeftComp Y g g').hom ▷ braid Y A'' ≫ (braidNat (𝟙 Y) (g ≫ g')).hom ≫
        braid Y A ◁ (tensorRightComp g g' Y).inv =
      (α_ _ _ _).hom ≫ (𝟙 Y ⊗ₘ g) ◁ (braidNat (𝟙 Y) g').hom ≫ (α_ _ _ _).inv ≫
        (braidNat (𝟙 Y) g).hom ▷ (g' ⊗ₘ 𝟙 Y) ≫ (α_ _ _ _).hom := by
  have h1 := braidNat_natural (f := 𝟙 Y ≫ 𝟙 Y) (f₁ := 𝟙 Y) (g := g ≫ g') (g₁ := g ≫ g') (λ_ (𝟙 Y)).hom
    (𝟙 (g ≫ g'))
  have h2 := (braidEquiv B).hom.naturality_comp_hom (𝟙 Y ×ₘ g) (𝟙 Y ×ₘ g')
  have h3 : ((braidTarget B (tensorFun B)).mapComp (𝟙 Y ×ₘ g) (𝟙 Y ×ₘ g')).inv =
      ((tensorFun B).mapComp (g ×ₘ 𝟙 Y) (g' ×ₘ 𝟙 Y)).inv := by
    show ((tensorFun B).mapComp (g ×ₘ 𝟙 Y) (g' ×ₘ 𝟙 Y)).inv ≫ (tensorFun B).map₂ (𝟙 _) = _
    rw [PrelaxFunctor.map₂_id, Category.comp_id]
  rw [h3] at h2
  have h2' : (braidNat (𝟙 Y ≫ 𝟙 Y) (g ≫ g')).hom =
      ((tensorFun B).mapComp (𝟙 Y ×ₘ g) (𝟙 Y ×ₘ g')).hom ▷ braid Y A'' ≫ (α_ _ _ _).hom ≫
        (𝟙 Y ⊗ₘ g) ◁ (braidNat (𝟙 Y) g').hom ≫ (α_ _ _ _).inv ≫ (braidNat (𝟙 Y) g).hom ▷ (g' ⊗ₘ 𝟙 Y) ≫
        (α_ _ _ _).hom ≫ braid Y A ◁ ((tensorFun B).mapComp (g ×ₘ 𝟙 Y) (g' ×ₘ 𝟙 Y)).inv := h2
  have h4 : (tensorFun B).map₂ (Prod.mkHom (𝟙 (g ≫ g')) (λ_ (𝟙 Y)).hom :
        ((g ≫ g', 𝟙 Y ≫ 𝟙 Y) : (A, Y) ⟶ (A'', Y)) ⟶ (g ≫ g', 𝟙 Y)) ≫
      (tensorFun B).map₂ (Prod.mkHom (𝟙 (g ≫ g')) (λ_ (𝟙 Y)).inv :
        ((g ≫ g', 𝟙 Y) : (A, Y) ⟶ (A'', Y)) ⟶ (g ≫ g', 𝟙 Y ≫ 𝟙 Y)) = 𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_id]
    congr 1
    exact Prod.ext (by simp) (by simp)
  simp only [tensorLeftComp, tensorRightComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h1, h2']
  simp only [Category.assoc, ← Bicategory.whiskerLeft_comp, reassoc_of% h4, Category.id_comp, Iso.inv_hom_id,
    Bicategory.whiskerLeft_id, Category.comp_id, ← comp_whiskerRight_assoc, id_whiskerRight]

end Braided

end Helpers

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] (X Y : B) (E : unitObj B ⟶ Y ⊗ X) (P : X ⟶ X)

/-- The source word: the creation under `U_Y ⊗ −`, the braid of `Y` past `X ⊗ (Y ⊗ X)`, the block `(U_X ⊗ (U_Y ⊗ P)) ⊗ U_Y` on the
created strand, then `a•_{X,Y,X} ⊗ U_Y`. -/
abbrev braidCreationSrc : Y ⊗ X ⟶ ((X ⊗ Y) ⊗ X) ⊗ Y :=
  (𝟙 Y ⊗ₘ runitInv X) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ braid Y (X ⊗ (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)

/-- The target word: `b_{Y,X}`, the creation as the events `U_X ⊗ (L•_Y ⊙ (E ⊗ U_Y) ⊙ a_{Y,X,Y})`, the block as
`U_X ⊗ (U_Y ⊗ (P ⊗ U_Y))`, then the two `a•`. -/
abbrev braidCreationTgt : Y ⊗ X ⟶ ((X ⊗ Y) ⊗ X) ⊗ Y :=
  braid Y X ≫ (𝟙 X ⊗ₘ (lunitInv Y ≫ (E ⊗ₘ 𝟙 Y) ≫ assoc Y X Y)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y))) ≫ assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y

/-- The route of `κ°` and `conn'`: (k4°) `runitInvTensor Y X`, (k6°) the naturality of `a` at `(U, U, E)` with the unit constraint,
(k15°) `pentagonInvPairMirror` on `a•_{X,Y,X} ⊗ U_Y` (after the block), the block past `a_{X,Y⊗X,Y}` (the naturality of `a`), (s1) the
hexagon `R`, (s8) the interchange of `b_{Y,X}` with `E`, (s9) the naturality of `R•` at `b_{Y,X}`, (s12) the naturality of `a` at
`(U, U, E)` back, (s13) `runitInvTensor X Y⁻¹`, (s14) under `U_X ⊗ −`: the braid of `Y` past `E` (`braidNat`), `R•_Y ⊙ b_{Y,I} ≅ L•_Y`
(`braidUnitInvZeta`), the block past `a_{Y,X,Y}` (the naturality of `a`), the tensorators merging the three factors. -/
noncomputable def braidCreationPassL : braidCreationSrc X Y E P ⟶ braidCreationTgt X Y E P :=
  𝟙 (braidCreationSrc X Y E P) ⊗≫
    ((runitInvTensor Y X).hom ▷ ((𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ braid Y (X ⊗ (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))) ⊗≫
    (runitInv (Y ⊗ X) ◁ (((assocNat (𝟙 Y) (𝟙 X) E).symm ≪≫ whiskerRightIso (tensorIdLeft Y X E) (assoc Y X (Y ⊗ X))).hom ▷
      (braid Y (X ⊗ (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)))) ⊗≫
    (runitInv (Y ⊗ X) ◁ ((𝟙 (Y ⊗ X) ⊗ₘ E) ◁ (assoc Y X (Y ⊗ X) ◁ (braid Y (X ⊗ (Y ⊗ X)) ◁ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ◁ (pentagonInvPairMirror X Y X Y).hom))))) ⊗≫
    (runitInv (Y ⊗ X) ◁ ((𝟙 (Y ⊗ X) ⊗ₘ E) ◁ (assoc Y X (Y ⊗ X) ◁ (braid Y (X ⊗ (Y ⊗ X)) ◁ ((assocNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y)).hom ▷ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
    (runitInv (Y ⊗ X) ◁ ((𝟙 (Y ⊗ X) ⊗ₘ E) ◁ ((hexR Y X (Y ⊗ X)).hom ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Y X Y) ≫ assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))) ⊗≫
    (runitInv (Y ⊗ X) ◁ ((blockInterchange (braid Y X) E).hom ▷ (assoc X Y (Y ⊗ X) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Y X Y) ≫ assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))) ⊗≫
    ((runitInvNaturality (braid Y X)).inv ▷ ((𝟙 (X ⊗ Y) ⊗ₘ E) ≫ assoc X Y (Y ⊗ X) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Y X Y) ≫ assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)) ⊗≫
    (braid Y X ◁ (runitInv (X ⊗ Y) ◁ ((whiskerRightIso (tensorIdLeft X Y E).symm (assoc X Y (Y ⊗ X)) ≪≫ assocNat (𝟙 X) (𝟙 Y) E).hom ▷
      ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Y X Y) ≫ assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))) ⊗≫
    (braid Y X ◁ ((runitInvTensor X Y).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Y X Y) ≫ assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))) ⊗≫
    (braid Y X ◁ ((𝟙 X ⊗ₘ runitInv Y) ◁ ((tensorLeftComp X (𝟙 Y ⊗ₘ E) (braid Y (Y ⊗ X))).hom ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Y X Y) ≫ assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))) ⊗≫
    (braid Y X ◁ ((𝟙 X ⊗ₘ runitInv Y) ◁ (((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (braidNat (𝟙 Y) E))).hom ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Y X Y) ≫ assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))) ⊗≫
    (braid Y X ◁ ((𝟙 X ⊗ₘ runitInv Y) ◁ ((tensorLeftComp X (braid Y (unitObj B)) (E ⊗ₘ 𝟙 Y)).inv ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Y X Y) ≫ assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))) ⊗≫
    (braid Y X ◁ ((tensorLeftComp X (runitInv Y) (braid Y (unitObj B))).hom ▷ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Y X Y) ≫ assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))) ⊗≫
    (braid Y X ◁ (((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (braidUnitInvZeta Y))).hom ▷ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Y X Y) ≫ assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))) ⊗≫
    (braid Y X ◁ ((𝟙 X ⊗ₘ lunitInv Y) ◁ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((tensorLeftComp X ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y) (assoc Y X Y) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (assocNat (𝟙 Y) P (𝟙 Y))) ≪≫ (tensorLeftComp X (assoc Y X Y) (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y))).symm).hom ▷ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫
    (braid Y X ◁ ((tensorLeftComp₃ X (lunitInv Y) (E ⊗ₘ 𝟙 Y) (assoc Y X Y)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y))) ≫ assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))) ⊗≫
    𝟙 (braidCreationTgt X Y E P)

/-- The generator's route: the creation merged (`tensorLeftComp`), the pseudonaturality of `b` at it (`braidNat`), the creation split
again (`tensorRightComp⁻¹`), Stay's `μ` for `R•` (`middleTwoUnitorRev`), the naturality of `a•` at `(U_X, E, U_Y)`, the block past
`a•_{X,Y⊗X,Y}` backwards (the naturality of `a•`), `pentRevShift`, the block past `U_X ⊗ a_{Y,X,Y}`, the tensorators merging the three
factors (`upperTriangleOpen`'s cells on the creation, with the block carried along). -/
noncomputable def braidCreationPassR : braidCreationSrc X Y E P ⟶ braidCreationTgt X Y E P :=
  𝟙 (braidCreationSrc X Y E P) ⊗≫
    ((tensorLeftComp Y (runitInv X) (𝟙 X ⊗ₘ E)).hom ▷ (braid Y (X ⊗ (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))) ⊗≫
    ((braidNat (𝟙 Y) (runitInv X ≫ (𝟙 X ⊗ₘ E))).hom ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))) ⊗≫
    (braid Y X ◁ ((tensorRightComp (runitInv X) (𝟙 X ⊗ₘ E) Y).inv ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)))) ⊗≫
    (braid Y X ◁ ((middleTwoUnitorRev X Y).hom ▷ (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)))) ⊗≫
    (braid Y X ◁ ((𝟙 X ⊗ₘ lunitInv Y) ◁ ((assocInvNat (𝟙 X) E (𝟙 Y)).inv ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
    (braid Y X ◁ ((𝟙 X ⊗ₘ lunitInv Y) ◁ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((assocInvNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y)).inv ▷ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
    (braid Y X ◁ ((𝟙 X ⊗ₘ lunitInv Y) ◁ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ◁ (pentRevShift X Y X Y).hom)))) ⊗≫
    (braid Y X ◁ ((𝟙 X ⊗ₘ lunitInv Y) ◁ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((tensorLeftComp X ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y) (assoc Y X Y) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (assocNat (𝟙 Y) P (𝟙 Y))) ≪≫ (tensorLeftComp X (assoc Y X Y) (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y))).symm).hom ▷ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫
    (braid Y X ◁ ((tensorLeftComp₃ X (lunitInv Y) (E ⊗ₘ 𝟙 Y) (assoc Y X Y)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y))) ≫ assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))) ⊗≫
    𝟙 (braidCreationTgt X Y E P)


/-- The common tail of the two routes: the block past `U_X ⊗ a_{Y,X,Y}` and the tensorator merging the three factors. -/
noncomputable def bcpTail :
    braid Y X ≫ (𝟙 X ⊗ₘ lunitInv Y) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Y X Y) ≫ assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y ⟶
      braidCreationTgt X Y E P :=
  𝟙 _ ⊗≫
      braid Y X ◁ ((𝟙 X ⊗ₘ lunitInv Y) ◁ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((tensorLeftComp X ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y) (assoc Y X Y) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (assocNat (𝟙 Y) P (𝟙 Y))) ≪≫ (tensorLeftComp X (assoc Y X Y) (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y))).symm).hom ▷ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))) ⊗≫
      braid Y X ◁ ((tensorLeftComp₃ X (lunitInv Y) (E ⊗ₘ 𝟙 Y) (assoc Y X Y)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y))) ≫ assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)) ⊗≫
      𝟙 _

/-- The associator part of the generator's route: `E` and the block pass `a•_{X,Y⊗X,Y}` backwards, then `pentRevShift`. -/
noncomputable def bcpThetaR :
    assocInv X (unitObj B) Y ≫ ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y) ⟶ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y) :=
  𝟙 _ ⊗≫
      (assocInvNat (𝟙 X) E (𝟙 Y)).inv ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)) ⊗≫
      (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((assocInvNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y)).inv ▷ (assocInv X Y X ⊗ₘ 𝟙 Y)) ⊗≫
      (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ◁ (pentRevShift X Y X Y).hom) ⊗≫
      𝟙 _

/-- (R-dec) The generator's route, with its `braidNat` split by the composition axiom. -/
theorem braidCreationPassR_eq :
    braidCreationPassR X Y E P =
      𝟙 _ ⊗≫ ((𝟙 Y ⊗ₘ runitInv X) ◁ ((braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)).hom ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)))) ⊗≫ (((braidNat (𝟙 Y) (runitInv X)).hom ≫ braid Y X ◁ (middleTwoUnitorRev X Y).hom) ▷ (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))) ⊗≫
        ((braid Y X ≫ (𝟙 X ⊗ₘ lunitInv Y)) ◁ bcpThetaR X Y E P) ⊗≫ bcpTail X Y E P := by
  have e1 : braidCreationPassR X Y E P =
      𝟙 _ ⊗≫
      (((tensorLeftComp Y (runitInv X) (𝟙 X ⊗ₘ E)).hom ▷ braid Y (X ⊗ (Y ⊗ X)) ≫ (braidNat (𝟙 Y) (runitInv X ≫ (𝟙 X ⊗ₘ E))).hom ≫ braid Y X ◁ (tensorRightComp (runitInv X) (𝟙 X ⊗ₘ E) Y).inv) ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))) ⊗≫
      braid Y X ◁ ((middleTwoUnitorRev X Y).hom ▷ (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))) ⊗≫
      braid Y X ◁ ((𝟙 X ⊗ₘ lunitInv Y) ◁ ((assocInvNat (𝟙 X) E (𝟙 Y)).inv ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)))) ⊗≫
      braid Y X ◁ ((𝟙 X ⊗ₘ lunitInv Y) ◁ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((assocInvNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y)).inv ▷ (assocInv X Y X ⊗ₘ 𝟙 Y)))) ⊗≫
      braid Y X ◁ ((𝟙 X ⊗ₘ lunitInv Y) ◁ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ◁ (pentRevShift X Y X Y).hom))) ⊗≫
      braid Y X ◁ ((𝟙 X ⊗ₘ lunitInv Y) ◁ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((tensorLeftComp X ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y) (assoc Y X Y) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (assocNat (𝟙 Y) P (𝟙 Y))) ≪≫ (tensorLeftComp X (assoc Y X Y) (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y))).symm).hom ▷ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))) ⊗≫
      braid Y X ◁ ((tensorLeftComp₃ X (lunitInv Y) (E ⊗ₘ 𝟙 Y) (assoc Y X Y)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y))) ≫ assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)) ⊗≫
      𝟙 _ := by
    simp only [braidCreationPassR]
    bcp_norm
    all_goals bicategory
  rw [e1, braidNat_id_comp_tensorators]
  simp only [bcpTail, bcpThetaR]
  bcp_norm
  all_goals bicategory


/-- The associator part on the suffix `Bl ⊙ (a•_{X,Y,X} ⊗ U_Y)`: the unit of `a_{X,Y⊗X,Y}`, `pentRevShift`, the block past `a`. -/
noncomputable def bcpThetaPre : (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)) ⟶ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))) :=
  𝟙 _ ⊗≫
      (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ◁ (((assocUnit X (Y ⊗ X) Y).hom) ▷ (assocInv X Y X ⊗ₘ 𝟙 Y))) ⊗≫
      (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ◁ (assoc X (Y ⊗ X) Y ◁ ((pentRevShift X Y X Y).hom))) ⊗≫
      (((assocNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y)).hom) ▷ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))) ⊗≫
      𝟙 _

/-- The associator part of the route of `κ°`: `bcpThetaPre` after `E`, then `E` past `a_{X,Y⊗X,Y}`. -/
noncomputable def bcpThetaL : (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))) ⟶ (assoc X (unitObj B) Y ≫ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) :=
  𝟙 _ ⊗≫
      (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ◁ (bcpThetaPre X Y P)) ⊗≫
      (((assocNat (𝟙 X) E (𝟙 Y)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))) ⊗≫
      𝟙 _

/-- The unit part of the route of `κ°`: `ρ` for `R•`, the hexagon `R(Y,X,I)`, `R•` past `b`, `ρ⁻¹`, `U_X ⊗ ζ•_Y`. -/
noncomputable def bcpUpsL : ((𝟙 Y ⊗ₘ runitInv X) ≫ (braid Y (X ⊗ unitObj B) ≫ assoc X (unitObj B) Y)) ⟶ (braid Y X ≫ (𝟙 X ⊗ₘ lunitInv Y)) :=
  𝟙 _ ⊗≫
      (((runitInvTensor Y X).hom) ▷ (braid Y (X ⊗ unitObj B) ≫ assoc X (unitObj B) Y)) ⊗≫
      (runitInv (Y ⊗ X) ◁ ((hexR Y X (unitObj B)).hom)) ⊗≫
      (((runitInvNaturality (braid Y X)).inv) ▷ (assoc X Y (unitObj B) ≫ (𝟙 X ⊗ₘ braid Y (unitObj B)))) ⊗≫
      (braid Y X ◁ (((runitInvTensor X Y).inv) ▷ (𝟙 X ⊗ₘ braid Y (unitObj B)))) ⊗≫
      (braid Y X ◁ ((tlComp₂₁ X (braidUnitInvZeta Y)).hom)) ⊗≫
      𝟙 _

/-- (L-A) The route of `κ°` with its compound cells split (`pentagonInvPairMirror` as the unit of `a` and
`pentRevShift`; the three tensorator cells of `U_X ⊗ b_{(U_Y,E)}` as `whiskerNatLeft`; `U_X ⊗ ζ•_Y` as `tlComp₂₁`). -/
theorem braidCreationPassL_A :
    braidCreationPassL X Y E P =
      𝟙 _ ⊗≫
      (((runitInvTensor Y X).hom) ▷ ((𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((assocNat (𝟙 Y) (𝟙 X) E).inv) ▷ (braid Y (X ⊗ (Y ⊗ X)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ ((((tensorIdLeft Y X E).hom) ▷ assoc Y X (Y ⊗ X)) ▷ (braid Y (X ⊗ (Y ⊗ X)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ ((𝟙 (Y ⊗ X) ⊗ₘ E) ◁ (assoc Y X (Y ⊗ X) ◁ (braid Y (X ⊗ (Y ⊗ X)) ◁ (bcpThetaPre X Y P))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ ((𝟙 (Y ⊗ X) ⊗ₘ E) ◁ (((hexR Y X (Y ⊗ X)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((blockInterchange (braid Y X) E).hom) ▷ (assoc X Y (Y ⊗ X) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (((runitInvNaturality (braid Y X)).inv) ▷ ((𝟙 (X ⊗ Y) ⊗ₘ E) ≫ (assoc X Y (Y ⊗ X) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (braid Y X ◁ (runitInv (X ⊗ Y) ◁ ((((tensorIdLeft X Y E).inv) ▷ assoc X Y (Y ⊗ X)) ▷ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (braid Y X ◁ (runitInv (X ⊗ Y) ◁ (((assocNat (𝟙 X) (𝟙 Y) E).hom) ▷ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (braid Y X ◁ (((runitInvTensor X Y).inv) ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (braid Y X ◁ ((𝟙 X ⊗ₘ runitInv Y) ◁ (((whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) E)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (braid Y X ◁ (((tlComp₂₁ X (braidUnitInvZeta Y)).hom) ▷ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (bcpTail X Y E P) ⊗≫
      𝟙 _ := by
  rw [whiskerNatLeft_id_eq]
  simp only [braidCreationPassL, pentagonInvPairMirror_hom_eq, bcpTail, bcpThetaPre, tlComp₂₂, tlComp₂₁, tlWhisk]
  bcp_norm


/-- The associator part `bcpThetaPre` on the suffix passes the two cells on `a_{Y,X,I} ⊙ (U_Y ⊗ (U_X ⊗ E))`. -/
theorem bcp_exB {w z : Y ⊗ X ⟶ ((X ⊗ Y) ⊗ X) ⊗ Y} (κ : w ⟶ z) [BicategoricalCoherence (runitInv (Y ⊗ X) ≫ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ (assoc Y X (Y ⊗ X) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) w] :
    (runitInv (Y ⊗ X) ◁ (((assocNat (𝟙 Y) (𝟙 X) E).inv) ▷ (braid Y (X ⊗ (Y ⊗ X)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ ((((tensorIdLeft Y X E).hom) ▷ assoc Y X (Y ⊗ X)) ▷ (braid Y (X ⊗ (Y ⊗ X)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ ((𝟙 (Y ⊗ X) ⊗ₘ E) ◁ (assoc Y X (Y ⊗ X) ◁ (braid Y (X ⊗ (Y ⊗ X)) ◁ (bcpThetaPre X Y P))))) ⊗≫ κ =
      𝟙 (runitInv (Y ⊗ X) ≫ ((assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ ((assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))) ◁ (braid Y (X ⊗ (Y ⊗ X)) ◁ (bcpThetaPre X Y P)))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((assocNat (𝟙 Y) (𝟙 X) E).inv) ▷ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((tensorIdLeft Y X E).hom) ▷ (assoc Y X (Y ⊗ X) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫
      𝟙 (runitInv (Y ⊗ X) ≫ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ (assoc Y X (Y ⊗ X) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫ κ := by
  have core : (runitInv (Y ⊗ X) ◁ (((assocNat (𝟙 Y) (𝟙 X) E).inv) ▷ (braid Y (X ⊗ (Y ⊗ X)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ ((((tensorIdLeft Y X E).hom) ▷ assoc Y X (Y ⊗ X)) ▷ (braid Y (X ⊗ (Y ⊗ X)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ ((𝟙 (Y ⊗ X) ⊗ₘ E) ◁ (assoc Y X (Y ⊗ X) ◁ (braid Y (X ⊗ (Y ⊗ X)) ◁ (bcpThetaPre X Y P))))) =
      𝟙 (runitInv (Y ⊗ X) ≫ ((assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ ((assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))) ◁ (braid Y (X ⊗ (Y ⊗ X)) ◁ (bcpThetaPre X Y P)))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((assocNat (𝟙 Y) (𝟙 X) E).inv) ▷ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((tensorIdLeft Y X E).hom) ▷ (assoc Y X (Y ⊗ X) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫
      𝟙 (runitInv (Y ⊗ X) ≫ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ (assoc Y X (Y ⊗ X) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) := by
    calc _ = 𝟙 _ ⊗≫ (((runitInv (Y ⊗ X) ◁ ((assocNat (𝟙 Y) (𝟙 X) E).inv ≫ ((tensorIdLeft Y X E).hom) ▷ assoc Y X (Y ⊗ X))) ▷ braid Y (X ⊗ (Y ⊗ X))) ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)) ≫ ((runitInv (Y ⊗ X) ≫ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ assoc Y X (Y ⊗ X))) ≫ braid Y (X ⊗ (Y ⊗ X))) ◁ (bcpThetaPre X Y P)) ⊗≫ 𝟙 _ := by bcp_norm; all_goals bicategory
      _ = 𝟙 _ ⊗≫ (((runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)))) ≫ braid Y (X ⊗ (Y ⊗ X))) ◁ (bcpThetaPre X Y P) ≫ ((runitInv (Y ⊗ X) ◁ ((assocNat (𝟙 Y) (𝟙 X) E).inv ≫ ((tensorIdLeft Y X E).hom) ▷ assoc Y X (Y ⊗ X))) ▷ braid Y (X ⊗ (Y ⊗ X))) ▷ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫ 𝟙 _ := by rw [← whisker_exchange ((runitInv (Y ⊗ X) ◁ ((assocNat (𝟙 Y) (𝟙 X) E).inv ≫ ((tensorIdLeft Y X E).hom) ▷ assoc Y X (Y ⊗ X))) ▷ braid Y (X ⊗ (Y ⊗ X))) (bcpThetaPre X Y P)]
      _ = _ := by bcp_norm; all_goals bicategory
  simp only [bicategoricalComp, Category.id_comp, Category.comp_id] at core ⊢
  rw [reassoc_of% core]

/-- The naturality of `R•` at `b_{Y,X}` passes the unit constraint and the naturality of `a` at `(U_X, U_Y, E)`. -/
theorem bcp_exD {w z : Y ⊗ X ⟶ ((X ⊗ Y) ⊗ X) ⊗ Y} (κ : w ⟶ z) [BicategoricalCoherence (braid Y X ≫ (runitInv (X ⊗ Y) ≫ ((assoc X Y (unitObj B) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E))) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) w] :
    (((runitInvNaturality (braid Y X)).inv) ▷ ((𝟙 (X ⊗ Y) ⊗ₘ E) ≫ (assoc X Y (Y ⊗ X) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (braid Y X ◁ (runitInv (X ⊗ Y) ◁ ((((tensorIdLeft X Y E).inv) ▷ assoc X Y (Y ⊗ X)) ▷ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (braid Y X ◁ (runitInv (X ⊗ Y) ◁ (((assocNat (𝟙 X) (𝟙 Y) E).hom) ▷ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫ κ =
      𝟙 ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 (X ⊗ Y) ⊗ₘ E) ≫ (assoc X Y (Y ⊗ X) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ◁ ((((tensorIdLeft X Y E).inv) ▷ assoc X Y (Y ⊗ X)) ▷ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ◁ (((assocNat (𝟙 X) (𝟙 Y) E).hom) ▷ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (((runitInvNaturality (braid Y X)).inv) ▷ (assoc X Y (unitObj B) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      𝟙 (braid Y X ≫ (runitInv (X ⊗ Y) ≫ ((assoc X Y (unitObj B) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E))) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫ κ := by
  have core : (((runitInvNaturality (braid Y X)).inv) ▷ ((𝟙 (X ⊗ Y) ⊗ₘ E) ≫ (assoc X Y (Y ⊗ X) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (braid Y X ◁ (runitInv (X ⊗ Y) ◁ ((((tensorIdLeft X Y E).inv) ▷ assoc X Y (Y ⊗ X)) ▷ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (braid Y X ◁ (runitInv (X ⊗ Y) ◁ (((assocNat (𝟙 X) (𝟙 Y) E).hom) ▷ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) =
      𝟙 ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 (X ⊗ Y) ⊗ₘ E) ≫ (assoc X Y (Y ⊗ X) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ◁ ((((tensorIdLeft X Y E).inv) ▷ assoc X Y (Y ⊗ X)) ▷ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ◁ (((assocNat (𝟙 X) (𝟙 Y) E).hom) ▷ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (((runitInvNaturality (braid Y X)).inv) ▷ (assoc X Y (unitObj B) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      𝟙 (braid Y X ≫ (runitInv (X ⊗ Y) ≫ ((assoc X Y (unitObj B) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E))) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) := by
    calc _ = 𝟙 _ ⊗≫ (((runitInvNaturality (braid Y X)).inv) ▷ (((𝟙 (X ⊗ Y) ⊗ₘ E) ≫ assoc X Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ≫ (braid Y X ≫ runitInv (X ⊗ Y)) ◁ ((((tensorIdLeft X Y E).inv) ▷ assoc X Y (Y ⊗ X)) ▷ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))) ≫ ((assocNat (𝟙 X) (𝟙 Y) E).hom) ▷ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ 𝟙 _ := by bcp_norm; all_goals bicategory
      _ = 𝟙 _ ⊗≫ ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ◁ ((((tensorIdLeft X Y E).inv) ▷ assoc X Y (Y ⊗ X)) ▷ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))) ≫ ((assocNat (𝟙 X) (𝟙 Y) E).hom) ▷ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ≫ ((runitInvNaturality (braid Y X)).inv) ▷ ((assoc X Y (unitObj B) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E))) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ 𝟙 _ := by rw [← whisker_exchange ((runitInvNaturality (braid Y X)).inv) ((((tensorIdLeft X Y E).inv) ▷ assoc X Y (Y ⊗ X)) ▷ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))) ≫ ((assocNat (𝟙 X) (𝟙 Y) E).hom) ▷ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))]
      _ = _ := by bcp_norm; all_goals bicategory
  simp only [bicategoricalComp, Category.id_comp, Category.comp_id] at core ⊢
  rw [reassoc_of% core]

/-- The unit constraint `tensorIdLeft Y X E` passes the hexagon `R(Y, X, Y ⊗ X)`. -/
theorem bcp_exC {w z : Y ⊗ X ⟶ ((X ⊗ Y) ⊗ X) ⊗ Y} (κ : w ⟶ z) [BicategoricalCoherence (runitInv (Y ⊗ X) ≫ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ (((braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (assoc X Y (Y ⊗ X) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) w] :
    (runitInv (Y ⊗ X) ◁ (((tensorIdLeft Y X E).hom) ▷ (assoc Y X (Y ⊗ X) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ (assoc Y X (Y ⊗ X) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ ((𝟙 (Y ⊗ X) ⊗ₘ E) ◁ (((hexR Y X (Y ⊗ X)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ κ =
      𝟙 (runitInv (Y ⊗ X) ≫ (((𝟙 Y ⊗ₘ 𝟙 X) ⊗ₘ E) ≫ (assoc Y X (Y ⊗ X) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((𝟙 Y ⊗ₘ 𝟙 X) ⊗ₘ E) ◁ (((hexR Y X (Y ⊗ X)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((tensorIdLeft Y X E).hom) ▷ (((braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (assoc X Y (Y ⊗ X) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      𝟙 (runitInv (Y ⊗ X) ≫ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ (((braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (assoc X Y (Y ⊗ X) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ κ := by
  have core : (runitInv (Y ⊗ X) ◁ (((tensorIdLeft Y X E).hom) ▷ (assoc Y X (Y ⊗ X) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ (assoc Y X (Y ⊗ X) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ ((𝟙 (Y ⊗ X) ⊗ₘ E) ◁ (((hexR Y X (Y ⊗ X)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) =
      𝟙 (runitInv (Y ⊗ X) ≫ (((𝟙 Y ⊗ₘ 𝟙 X) ⊗ₘ E) ≫ (assoc Y X (Y ⊗ X) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((𝟙 Y ⊗ₘ 𝟙 X) ⊗ₘ E) ◁ (((hexR Y X (Y ⊗ X)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((tensorIdLeft Y X E).hom) ▷ (((braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (assoc X Y (Y ⊗ X) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      𝟙 (runitInv (Y ⊗ X) ≫ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ (((braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (assoc X Y (Y ⊗ X) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) := by
    calc _ = 𝟙 _ ⊗≫ (runitInv (Y ⊗ X) ◁ (((tensorIdLeft Y X E).hom) ▷ ((assoc Y X (Y ⊗ X) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ assoc X (Y ⊗ X) Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))) ≫ (𝟙 (Y ⊗ X) ⊗ₘ E) ◁ (((hexR Y X (Y ⊗ X)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ 𝟙 _ := by bcp_norm; all_goals bicategory
      _ = 𝟙 _ ⊗≫ (runitInv (Y ⊗ X) ◁ (((𝟙 Y ⊗ₘ 𝟙 X) ⊗ₘ E) ◁ (((hexR Y X (Y ⊗ X)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))) ≫ ((tensorIdLeft Y X E).hom) ▷ (((braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (assoc X Y (Y ⊗ X) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ 𝟙 _ := by rw [← whisker_exchange ((tensorIdLeft Y X E).hom) (((hexR Y X (Y ⊗ X)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))]
      _ = _ := by bcp_norm
  simp only [bicategoricalComp, Category.id_comp, Category.comp_id] at core ⊢
  rw [reassoc_of% core]

/-- `runitInvTensor X Y⁻¹` passes `U_X ⊗ b_{(U_Y,E)}`. -/
theorem bcp_exE {w z : Y ⊗ X ⟶ ((X ⊗ Y) ⊗ X) ⊗ Y} (κ : w ⟶ z) [BicategoricalCoherence (braid Y X ≫ ((𝟙 X ⊗ₘ runitInv Y) ≫ (((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) w] :
    (braid Y X ◁ (((runitInvTensor X Y).inv) ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (braid Y X ◁ ((𝟙 X ⊗ₘ runitInv Y) ◁ (((whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) E)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ κ =
      𝟙 (braid Y X ≫ ((runitInv (X ⊗ Y) ≫ assoc X Y (unitObj B)) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (braid Y X ◁ ((runitInv (X ⊗ Y) ≫ assoc X Y (unitObj B)) ◁ (((whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) E)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (braid Y X ◁ (((runitInvTensor X Y).inv) ▷ ((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      𝟙 (braid Y X ≫ ((𝟙 X ⊗ₘ runitInv Y) ≫ (((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ κ := by
  have core : (braid Y X ◁ (((runitInvTensor X Y).inv) ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (braid Y X ◁ ((𝟙 X ⊗ₘ runitInv Y) ◁ (((whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) E)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) =
      𝟙 (braid Y X ≫ ((runitInv (X ⊗ Y) ≫ assoc X Y (unitObj B)) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (braid Y X ◁ ((runitInv (X ⊗ Y) ≫ assoc X Y (unitObj B)) ◁ (((whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) E)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (braid Y X ◁ (((runitInvTensor X Y).inv) ▷ ((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      𝟙 (braid Y X ≫ ((𝟙 X ⊗ₘ runitInv Y) ≫ (((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) := by
    calc _ = 𝟙 _ ⊗≫ (braid Y X ◁ (((runitInvTensor X Y).inv) ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))) ≫ (𝟙 X ⊗ₘ runitInv Y) ◁ (((whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) E)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ 𝟙 _ := by bcp_norm; all_goals bicategory
      _ = 𝟙 _ ⊗≫ (braid Y X ◁ ((runitInv (X ⊗ Y) ≫ assoc X Y (unitObj B)) ◁ (((whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) E)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))) ≫ ((runitInvTensor X Y).inv) ▷ (((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ 𝟙 _ := by rw [← whisker_exchange ((runitInvTensor X Y).inv) (((whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) E)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))]
      _ = _ := by bcp_norm; all_goals bicategory
  simp only [bicategoricalComp, Category.id_comp, Category.comp_id] at core ⊢
  rw [reassoc_of% core]

/-- The naturality of `R•` at `b_{Y,X}` passes `U_X ⊗ b_{(U_Y,E)}`. -/
theorem bcp_exF {w z : Y ⊗ X ⟶ ((X ⊗ Y) ⊗ X) ⊗ Y} (κ : w ⟶ z) [BicategoricalCoherence (braid Y X ≫ ((runitInv (X ⊗ Y) ≫ assoc X Y (unitObj B)) ≫ (((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) w] :
    (((runitInvNaturality (braid Y X)).inv) ▷ (assoc X Y (unitObj B) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (𝟙 (braid Y X ≫ (runitInv (X ⊗ Y) ≫ ((assoc X Y (unitObj B) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E))) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫
      (𝟙 (braid Y X ≫ ((runitInv (X ⊗ Y) ≫ assoc X Y (unitObj B)) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫
      (braid Y X ◁ ((runitInv (X ⊗ Y) ≫ assoc X Y (unitObj B)) ◁ (((whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) E)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ κ =
      𝟙 ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ≫ (assoc X Y (unitObj B) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ◁ (assoc X Y (unitObj B) ◁ (((whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) E)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (((runitInvNaturality (braid Y X)).inv) ▷ (assoc X Y (unitObj B) ≫ ((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      𝟙 (braid Y X ≫ ((runitInv (X ⊗ Y) ≫ assoc X Y (unitObj B)) ≫ (((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ κ := by
  have core : (((runitInvNaturality (braid Y X)).inv) ▷ (assoc X Y (unitObj B) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (𝟙 (braid Y X ≫ (runitInv (X ⊗ Y) ≫ ((assoc X Y (unitObj B) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E))) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫
      (𝟙 (braid Y X ≫ ((runitInv (X ⊗ Y) ≫ assoc X Y (unitObj B)) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫
      (braid Y X ◁ ((runitInv (X ⊗ Y) ≫ assoc X Y (unitObj B)) ◁ (((whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) E)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) =
      𝟙 ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ≫ (assoc X Y (unitObj B) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ◁ (assoc X Y (unitObj B) ◁ (((whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) E)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (((runitInvNaturality (braid Y X)).inv) ▷ (assoc X Y (unitObj B) ≫ ((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      𝟙 (braid Y X ≫ ((runitInv (X ⊗ Y) ≫ assoc X Y (unitObj B)) ≫ (((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) := by
    calc _ = 𝟙 _ ⊗≫ (((runitInvNaturality (braid Y X)).inv) ▷ (assoc X Y (unitObj B) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ≫ (braid Y X ≫ runitInv (X ⊗ Y)) ◁ (assoc X Y (unitObj B) ◁ (((whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) E)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ 𝟙 _ := by bcp_norm; all_goals bicategory
      _ = 𝟙 _ ⊗≫ ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ◁ (assoc X Y (unitObj B) ◁ (((whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) E)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ≫ ((runitInvNaturality (braid Y X)).inv) ▷ (assoc X Y (unitObj B) ≫ (((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ 𝟙 _ := by rw [← whisker_exchange ((runitInvNaturality (braid Y X)).inv) (assoc X Y (unitObj B) ◁ (((whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) E)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))]
      _ = _ := by bcp_norm; all_goals bicategory
  simp only [bicategoricalComp, Category.id_comp, Category.comp_id] at core ⊢
  rw [reassoc_of% core]

/-- The five cells after the hexagon are the naturality square of its target `hexRTgtNat (𝟙 Y) (𝟙 X) E`. -/
theorem bcp_exG {w z : Y ⊗ X ⟶ ((X ⊗ Y) ⊗ X) ⊗ Y} (κ : w ⟶ z) [BicategoricalCoherence ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ≫ (assoc X Y (unitObj B) ≫ (((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) w] :
    (runitInv (Y ⊗ X) ◁ (((tensorIdLeft Y X E).hom) ▷ (((braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (assoc X Y (Y ⊗ X) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ (((braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (assoc X Y (Y ⊗ X) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((blockInterchange (braid Y X) E).hom) ▷ (assoc X Y (Y ⊗ X) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (𝟙 ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 (X ⊗ Y) ⊗ₘ E) ≫ (assoc X Y (Y ⊗ X) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫
      ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ◁ ((((tensorIdLeft X Y E).inv) ▷ assoc X Y (Y ⊗ X)) ▷ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ◁ (((assocNat (𝟙 X) (𝟙 Y) E).hom) ▷ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (𝟙 ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ≫ (assoc X Y (unitObj B) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫
      ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ◁ (assoc X Y (unitObj B) ◁ (((whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) E)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ κ =
      𝟙 (runitInv (Y ⊗ X) ≫ (((𝟙 Y ⊗ₘ 𝟙 X) ⊗ₘ E) ≫ (((braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (assoc X Y (Y ⊗ X) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((hexRTgtNat (𝟙 Y) (𝟙 X) E).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫
      𝟙 ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ≫ (assoc X Y (unitObj B) ≫ (((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ κ := by
  have core : (runitInv (Y ⊗ X) ◁ (((tensorIdLeft Y X E).hom) ▷ (((braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (assoc X Y (Y ⊗ X) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ (((braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (assoc X Y (Y ⊗ X) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((blockInterchange (braid Y X) E).hom) ▷ (assoc X Y (Y ⊗ X) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (𝟙 ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 (X ⊗ Y) ⊗ₘ E) ≫ (assoc X Y (Y ⊗ X) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫
      ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ◁ ((((tensorIdLeft X Y E).inv) ▷ assoc X Y (Y ⊗ X)) ▷ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ◁ (((assocNat (𝟙 X) (𝟙 Y) E).hom) ▷ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (𝟙 ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ≫ (assoc X Y (unitObj B) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ ((𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫
      ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ◁ (assoc X Y (unitObj B) ◁ (((whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) E)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) =
      𝟙 (runitInv (Y ⊗ X) ≫ (((𝟙 Y ⊗ₘ 𝟙 X) ⊗ₘ E) ≫ (((braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (assoc X Y (Y ⊗ X) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((hexRTgtNat (𝟙 Y) (𝟙 X) E).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫
      𝟙 ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ≫ (assoc X Y (unitObj B) ≫ (((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) := by
    simp only [hexRTgtNat, compNat_hom, whiskerNatRight_braidNat_id_id_hom]
    bcp_norm
    all_goals bicategory
  simp only [bicategoricalComp, Category.id_comp, Category.comp_id] at core ⊢
  rw [reassoc_of% core]

/-- The modification axiom of the hexagon `R` at `(U_Y, U_X, E)`: `E` passes the hexagon's source as it passes its target. -/
theorem bcp_exH {w z : Y ⊗ X ⟶ ((X ⊗ Y) ⊗ X) ⊗ Y} (κ : w ⟶ z) [BicategoricalCoherence (runitInv (Y ⊗ X) ≫ ((((braid Y X ⊗ₘ 𝟙 (unitObj B)) ≫ (assoc X Y (unitObj B) ≫ (𝟙 X ⊗ₘ braid Y (unitObj B)))) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) w] :
    (runitInv (Y ⊗ X) ◁ (((𝟙 Y ⊗ₘ 𝟙 X) ⊗ₘ E) ◁ (((hexR Y X (Y ⊗ X)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ (((𝟙 Y ⊗ₘ 𝟙 X) ⊗ₘ E) ≫ (((braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (assoc X Y (Y ⊗ X) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((hexRTgtNat (𝟙 Y) (𝟙 X) E).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫ κ =
      𝟙 (runitInv (Y ⊗ X) ≫ (((𝟙 Y ⊗ₘ 𝟙 X) ⊗ₘ E) ≫ ((assoc Y X (Y ⊗ X) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ assoc X (Y ⊗ X) Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((hexRSrcNat (𝟙 Y) (𝟙 X) E).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ ((((hexR Y X (unitObj B)).hom) ▷ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫
      𝟙 (runitInv (Y ⊗ X) ≫ ((((braid Y X ⊗ₘ 𝟙 (unitObj B)) ≫ (assoc X Y (unitObj B) ≫ (𝟙 X ⊗ₘ braid Y (unitObj B)))) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫ κ := by
  have core : (runitInv (Y ⊗ X) ◁ (((𝟙 Y ⊗ₘ 𝟙 X) ⊗ₘ E) ◁ (((hexR Y X (Y ⊗ X)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ (((𝟙 Y ⊗ₘ 𝟙 X) ⊗ₘ E) ≫ (((braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (assoc X Y (Y ⊗ X) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((hexRTgtNat (𝟙 Y) (𝟙 X) E).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) =
      𝟙 (runitInv (Y ⊗ X) ≫ (((𝟙 Y ⊗ₘ 𝟙 X) ⊗ₘ E) ≫ ((assoc Y X (Y ⊗ X) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ assoc X (Y ⊗ X) Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((hexRSrcNat (𝟙 Y) (𝟙 X) E).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ ((((hexR Y X (unitObj B)).hom) ▷ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫
      𝟙 (runitInv (Y ⊗ X) ≫ ((((braid Y X ⊗ₘ 𝟙 (unitObj B)) ≫ (assoc X Y (unitObj B) ≫ (𝟙 X ⊗ₘ braid Y (unitObj B)))) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) := by
    calc _ = 𝟙 _ ⊗≫ (runitInv (Y ⊗ X) ◁ ((((𝟙 Y ⊗ₘ 𝟙 X) ⊗ₘ E) ◁ ((hexR Y X (Y ⊗ X)).hom) ≫ (hexRTgtNat (𝟙 Y) (𝟙 X) E).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫ 𝟙 _ := by bcp_norm; all_goals bicategory
      _ = 𝟙 _ ⊗≫ (runitInv (Y ⊗ X) ◁ (((hexRSrcNat (𝟙 Y) (𝟙 X) E).hom ≫ ((hexR Y X (unitObj B)).hom) ▷ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫ 𝟙 _ := by rw [(hexR_isModif (𝟙 Y) (𝟙 X) E).eq]
      _ = _ := by bcp_norm
  simp only [bicategoricalComp, Category.id_comp, Category.comp_id] at core ⊢
  rw [reassoc_of% core]

/-- The naturality square of the hexagon's source `hexRSrcNat (𝟙 Y) (𝟙 X) E`, its first cell cancelled against (k6°). -/
theorem bcp_exI {w z : Y ⊗ X ⟶ ((X ⊗ Y) ⊗ X) ⊗ Y} (κ : w ⟶ z) [BicategoricalCoherence (runitInv (Y ⊗ X) ≫ (((assoc Y X (unitObj B) ≫ (braid Y (X ⊗ unitObj B) ≫ assoc X (unitObj B) Y)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) w] :
    (runitInv (Y ⊗ X) ◁ (((assocNat (𝟙 Y) (𝟙 X) E).inv) ▷ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ (((𝟙 Y ⊗ₘ 𝟙 X) ⊗ₘ E) ≫ (assoc Y X (Y ⊗ X) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ (((𝟙 Y ⊗ₘ 𝟙 X) ⊗ₘ E) ≫ ((assoc Y X (Y ⊗ X) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ assoc X (Y ⊗ X) Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((hexRSrcNat (𝟙 Y) (𝟙 X) E).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫ κ =
      𝟙 (runitInv (Y ⊗ X) ≫ ((assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ (((braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)).hom) ▷ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ (braid Y (X ⊗ unitObj B) ◁ (((assocNat (𝟙 X) E (𝟙 Y)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      𝟙 (runitInv (Y ⊗ X) ≫ (((assoc Y X (unitObj B) ≫ (braid Y (X ⊗ unitObj B) ≫ assoc X (unitObj B) Y)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫ κ := by
  have core : (runitInv (Y ⊗ X) ◁ (((assocNat (𝟙 Y) (𝟙 X) E).inv) ▷ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ (((𝟙 Y ⊗ₘ 𝟙 X) ⊗ₘ E) ≫ (assoc Y X (Y ⊗ X) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ (((𝟙 Y ⊗ₘ 𝟙 X) ⊗ₘ E) ≫ ((assoc Y X (Y ⊗ X) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ assoc X (Y ⊗ X) Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((hexRSrcNat (𝟙 Y) (𝟙 X) E).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) =
      𝟙 (runitInv (Y ⊗ X) ≫ ((assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ (((braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)).hom) ▷ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ (braid Y (X ⊗ unitObj B) ◁ (((assocNat (𝟙 X) E (𝟙 Y)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      𝟙 (runitInv (Y ⊗ X) ≫ (((assoc Y X (unitObj B) ≫ (braid Y (X ⊗ unitObj B) ≫ assoc X (unitObj B) Y)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) := by
    calc _ = 𝟙 _ ⊗≫ (runitInv (Y ⊗ X) ◁ (((assocNat (𝟙 Y) (𝟙 X) E).inv ≫ (assocNat (𝟙 Y) (𝟙 X) E).hom) ▷ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫ runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ (((braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)).hom) ▷ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ (braid Y (X ⊗ unitObj B) ◁ (((assocNat (𝟙 X) E (𝟙 Y)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ 𝟙 _ := by
            simp only [hexRSrcNat, compNat_hom]
            bcp_norm
            all_goals bicategory
      _ = _ := by
            rw [Iso.inv_hom_id]
            bcp_norm
  simp only [bicategoricalComp, Category.id_comp, Category.comp_id] at core ⊢
  rw [reassoc_of% core]

/-- The braid of `Y` past `U_X ⊗ E` passes the associator part on the suffix. -/
theorem bcp_exJ {w z : Y ⊗ X ⟶ ((X ⊗ Y) ⊗ X) ⊗ Y} (κ : w ⟶ z) [BicategoricalCoherence (runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ ((braid Y (X ⊗ unitObj B) ≫ ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) w] :
    (runitInv (Y ⊗ X) ◁ ((assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))) ◁ (braid Y (X ⊗ (Y ⊗ X)) ◁ (bcpThetaPre X Y P)))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ ((assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ (((braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)).hom) ▷ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫ κ =
      𝟙 (runitInv (Y ⊗ X) ≫ ((assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ (((braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)).hom) ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ (braid Y (X ⊗ unitObj B) ◁ (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ◁ (bcpThetaPre X Y P))))) ⊗≫
      𝟙 (runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ ((braid Y (X ⊗ unitObj B) ≫ ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫ κ := by
  have core : (runitInv (Y ⊗ X) ◁ ((assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))) ◁ (braid Y (X ⊗ (Y ⊗ X)) ◁ (bcpThetaPre X Y P)))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ ((assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ (((braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)).hom) ▷ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) =
      𝟙 (runitInv (Y ⊗ X) ≫ ((assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ (((braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)).hom) ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ (braid Y (X ⊗ unitObj B) ◁ (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ◁ (bcpThetaPre X Y P))))) ⊗≫
      𝟙 (runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ ((braid Y (X ⊗ unitObj B) ≫ ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) := by
    calc _ = 𝟙 _ ⊗≫ ((runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ ((𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ braid Y (X ⊗ (Y ⊗ X))))) ◁ (bcpThetaPre X Y P) ≫ (runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ ((braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)).hom))) ▷ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫ 𝟙 _ := by bcp_norm; all_goals bicategory
      _ = 𝟙 _ ⊗≫ ((runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ ((braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)).hom))) ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)) ≫ (runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ (braid Y (X ⊗ unitObj B) ≫ ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y)))) ◁ (bcpThetaPre X Y P)) ⊗≫ 𝟙 _ := by rw [whisker_exchange (runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ ((braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)).hom))) (bcpThetaPre X Y P)]
      _ = _ := by bcp_norm; all_goals bicategory
  simp only [bicategoricalComp, Category.id_comp, Category.comp_id] at core ⊢
  rw [reassoc_of% core]

/-- The braid of `Y` past `U_X ⊗ E` passes `ρ` for `R•` at `(Y, X)`. -/
theorem bcp_exK {w z : Y ⊗ X ⟶ ((X ⊗ Y) ⊗ X) ⊗ Y} (κ : w ⟶ z) [BicategoricalCoherence (runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ ((braid Y (X ⊗ unitObj B) ≫ ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) w] :
    (((runitInvTensor Y X).hom) ▷ ((𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ ((assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ ((assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ (((braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)).hom) ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫ κ =
      𝟙 ((𝟙 Y ⊗ₘ runitInv X) ≫ ((𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      ((𝟙 Y ⊗ₘ runitInv X) ◁ (((braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)).hom) ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)))) ⊗≫
      (((runitInvTensor Y X).hom) ▷ (braid Y (X ⊗ unitObj B) ≫ (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      𝟙 (runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ ((braid Y (X ⊗ unitObj B) ≫ ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫ κ := by
  have core : (((runitInvTensor Y X).hom) ▷ ((𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ ((assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ ((assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ (((braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)).hom) ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) =
      𝟙 ((𝟙 Y ⊗ₘ runitInv X) ≫ ((𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      ((𝟙 Y ⊗ₘ runitInv X) ◁ (((braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)).hom) ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)))) ⊗≫
      (((runitInvTensor Y X).hom) ▷ (braid Y (X ⊗ unitObj B) ≫ (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      𝟙 (runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ ((braid Y (X ⊗ unitObj B) ≫ ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) := by
    calc _ = 𝟙 _ ⊗≫ (((runitInvTensor Y X).hom) ▷ (((𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ braid Y (X ⊗ (Y ⊗ X))) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))) ≫ (runitInv (Y ⊗ X) ≫ assoc Y X (unitObj B)) ◁ (((braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)).hom) ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)))) ⊗≫ 𝟙 _ := by bcp_norm; all_goals bicategory
      _ = 𝟙 _ ⊗≫ ((𝟙 Y ⊗ₘ runitInv X) ◁ (((braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)).hom) ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))) ≫ ((runitInvTensor Y X).hom) ▷ ((braid Y (X ⊗ unitObj B) ≫ ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)))) ⊗≫ 𝟙 _ := by rw [← whisker_exchange ((runitInvTensor Y X).hom) (((braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)).hom) ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)))]
      _ = _ := by bcp_norm; all_goals bicategory
  simp only [bicategoricalComp, Category.id_comp, Category.comp_id] at core ⊢
  rw [reassoc_of% core]

/-- `ρ` for `R•` at `(Y, X)` passes the associator part `bcpThetaL`. -/
theorem bcp_exL {w z : Y ⊗ X ⟶ ((X ⊗ Y) ⊗ X) ⊗ Y} (κ : w ⟶ z) [BicategoricalCoherence (runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ (braid Y (X ⊗ unitObj B) ≫ ((assoc X (unitObj B) Y ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) w] :
    (((runitInvTensor Y X).hom) ▷ (braid Y (X ⊗ unitObj B) ≫ (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ ((braid Y (X ⊗ unitObj B) ≫ ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ (braid Y (X ⊗ unitObj B) ◁ (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ◁ (bcpThetaPre X Y P))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ ((braid Y (X ⊗ unitObj B) ≫ ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ (braid Y (X ⊗ unitObj B) ◁ (((assocNat (𝟙 X) E (𝟙 Y)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫ κ =
      𝟙 ((𝟙 Y ⊗ₘ runitInv X) ≫ (braid Y (X ⊗ unitObj B) ≫ (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (((𝟙 Y ⊗ₘ runitInv X) ≫ braid Y (X ⊗ unitObj B)) ◁ (bcpThetaL X Y E P)) ⊗≫
      (((runitInvTensor Y X).hom) ▷ (braid Y (X ⊗ unitObj B) ≫ (assoc X (unitObj B) Y ≫ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      𝟙 (runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ (braid Y (X ⊗ unitObj B) ≫ ((assoc X (unitObj B) Y ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫ κ := by
  have core : (((runitInvTensor Y X).hom) ▷ (braid Y (X ⊗ unitObj B) ≫ (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ ((braid Y (X ⊗ unitObj B) ≫ ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y)) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ (braid Y (X ⊗ unitObj B) ◁ (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ◁ (bcpThetaPre X Y P))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ ((braid Y (X ⊗ unitObj B) ≫ ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y)) ≫ (assoc X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ (assoc Y X (unitObj B) ◁ (braid Y (X ⊗ unitObj B) ◁ (((assocNat (𝟙 X) E (𝟙 Y)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) =
      𝟙 ((𝟙 Y ⊗ₘ runitInv X) ≫ (braid Y (X ⊗ unitObj B) ≫ (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (((𝟙 Y ⊗ₘ runitInv X) ≫ braid Y (X ⊗ unitObj B)) ◁ (bcpThetaL X Y E P)) ⊗≫
      (((runitInvTensor Y X).hom) ▷ (braid Y (X ⊗ unitObj B) ≫ (assoc X (unitObj B) Y ≫ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      𝟙 (runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ (braid Y (X ⊗ unitObj B) ≫ ((assoc X (unitObj B) Y ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) := by
    calc _ = 𝟙 _ ⊗≫ ((((runitInvTensor Y X).hom) ▷ braid Y (X ⊗ unitObj B)) ▷ (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ≫ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))) ≫ ((runitInv (Y ⊗ X) ≫ assoc Y X (unitObj B)) ≫ braid Y (X ⊗ unitObj B)) ◁ (bcpThetaL X Y E P)) ⊗≫ 𝟙 _ := by
            simp only [bcpThetaL]
            bcp_norm
            all_goals bicategory
      _ = 𝟙 _ ⊗≫ (((𝟙 Y ⊗ₘ runitInv X) ≫ braid Y (X ⊗ unitObj B)) ◁ (bcpThetaL X Y E P) ≫ (((runitInvTensor Y X).hom) ▷ braid Y (X ⊗ unitObj B)) ▷ (assoc X (unitObj B) Y ≫ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ 𝟙 _ := by rw [← whisker_exchange (((runitInvTensor Y X).hom) ▷ braid Y (X ⊗ unitObj B)) (bcpThetaL X Y E P)]
      _ = _ := by bcp_norm; all_goals bicategory
  simp only [bicategoricalComp, Category.id_comp, Category.comp_id] at core ⊢
  rw [reassoc_of% core]

/-- The five cells of the unit part are `bcpUpsL`. -/
theorem bcp_exM {w z : Y ⊗ X ⟶ ((X ⊗ Y) ⊗ X) ⊗ Y} (κ : w ⟶ z) [BicategoricalCoherence (braid Y X ≫ ((𝟙 X ⊗ₘ lunitInv Y) ≫ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) w] :
    (((runitInvTensor Y X).hom) ▷ (braid Y (X ⊗ unitObj B) ≫ (assoc X (unitObj B) Y ≫ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ (braid Y (X ⊗ unitObj B) ≫ ((assoc X (unitObj B) Y ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ (((assoc Y X (unitObj B) ≫ (braid Y (X ⊗ unitObj B) ≫ assoc X (unitObj B) Y)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ ((((hexR Y X (unitObj B)).hom) ▷ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ ((((braid Y X ⊗ₘ 𝟙 (unitObj B)) ≫ (assoc X Y (unitObj B) ≫ (𝟙 X ⊗ₘ braid Y (unitObj B)))) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (𝟙 ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ≫ (assoc X Y (unitObj B) ≫ (((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (((runitInvNaturality (braid Y X)).inv) ▷ (assoc X Y (unitObj B) ≫ ((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (𝟙 (braid Y X ≫ ((runitInv (X ⊗ Y) ≫ assoc X Y (unitObj B)) ≫ (((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (braid Y X ◁ (((runitInvTensor X Y).inv) ▷ ((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (𝟙 (braid Y X ≫ ((𝟙 X ⊗ₘ runitInv Y) ≫ (((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (braid Y X ◁ (((tlComp₂₁ X (braidUnitInvZeta Y)).hom) ▷ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ κ =
      𝟙 ((𝟙 Y ⊗ₘ runitInv X) ≫ (braid Y (X ⊗ unitObj B) ≫ (assoc X (unitObj B) Y ≫ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      ((bcpUpsL X Y) ▷ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫
      𝟙 (braid Y X ≫ ((𝟙 X ⊗ₘ lunitInv Y) ≫ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫ κ := by
  have core : (((runitInvTensor Y X).hom) ▷ (braid Y (X ⊗ unitObj B) ≫ (assoc X (unitObj B) Y ≫ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ (braid Y (X ⊗ unitObj B) ≫ ((assoc X (unitObj B) Y ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ (((assoc Y X (unitObj B) ≫ (braid Y (X ⊗ unitObj B) ≫ assoc X (unitObj B) Y)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (runitInv (Y ⊗ X) ◁ ((((hexR Y X (unitObj B)).hom) ▷ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫
      (𝟙 (runitInv (Y ⊗ X) ≫ ((((braid Y X ⊗ₘ 𝟙 (unitObj B)) ≫ (assoc X Y (unitObj B) ≫ (𝟙 X ⊗ₘ braid Y (unitObj B)))) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
      (𝟙 ((runitInv (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 (unitObj B))) ≫ (assoc X Y (unitObj B) ≫ (((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (((runitInvNaturality (braid Y X)).inv) ▷ (assoc X Y (unitObj B) ≫ ((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (𝟙 (braid Y X ≫ ((runitInv (X ⊗ Y) ≫ assoc X Y (unitObj B)) ≫ (((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (braid Y X ◁ (((runitInvTensor X Y).inv) ▷ ((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (𝟙 (braid Y X ≫ ((𝟙 X ⊗ₘ runitInv Y) ≫ (((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      (braid Y X ◁ (((tlComp₂₁ X (braidUnitInvZeta Y)).hom) ▷ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) =
      𝟙 ((𝟙 Y ⊗ₘ runitInv X) ≫ (braid Y (X ⊗ unitObj B) ≫ (assoc X (unitObj B) Y ≫ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))))) ⊗≫
      ((bcpUpsL X Y) ▷ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫
      𝟙 (braid Y X ≫ ((𝟙 X ⊗ₘ lunitInv Y) ≫ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) := by
    simp only [bcpUpsL]
    bcp_norm
    all_goals bicategory
  simp only [bicategoricalComp, Category.id_comp, Category.comp_id] at core ⊢
  rw [reassoc_of% core]

/-- (L-dec) The route of `κ°`: the braid of `Y` past `U_X ⊗ E`, the associator part, the unit part, the tail. -/
theorem braidCreationPassL_eq :
    braidCreationPassL X Y E P =
      𝟙 _ ⊗≫ ((𝟙 Y ⊗ₘ runitInv X) ◁ (((braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)).hom) ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)))) ⊗≫ (((𝟙 Y ⊗ₘ runitInv X) ≫ braid Y (X ⊗ unitObj B)) ◁ (bcpThetaL X Y E P)) ⊗≫ ((bcpUpsL X Y) ▷ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫ bcpTail X Y E P := by
  rw [braidCreationPassL_A, bcp_exB, bcp_exD, bcp_exC, bcp_exE, bcp_exF, bcp_exG, bcp_exH, bcp_exI, bcp_exJ, bcp_exK, bcp_exL, bcp_exM]
  bcp_norm


/-- (3) The associator part of the generator's route is the associator part of the route of `κ°` whiskered by
`a•_{X,I,Y}` and closed by the counit of `a_{X,I,Y}`: `(a•)_{(U_X,E,U_Y)}⁻¹` as the mate of `a_{(U_X,E,U_Y)}`
(`assocInvNat_inv_eq'`), the block passing `a•` backwards as the block passing `a` through the unit of `a`
(`assocUnit_pass`), and three interchanges. -/
theorem bcpThetaR_eq :
    bcpThetaR X Y E P =
      𝟙 _ ⊗≫ assocInv X (unitObj B) Y ◁ bcpThetaL X Y E P ⊗≫ ((assocCounit X (unitObj B) Y).hom) ▷ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))) ⊗≫ 𝟙 _ := by
  rw [bcpThetaR, assocInvNat_inv_eq (𝟙 X) E (𝟙 Y)]
  calc _ = 𝟙 _ ⊗≫
      (assocInv X (unitObj B) Y ◁ (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ◁ (((assocUnit X (Y ⊗ X) Y).hom) ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (assocInv X (unitObj B) Y ◁ ((((assocNat (𝟙 X) E (𝟙 Y)).hom) ▷ assocInv X (Y ⊗ X) Y) ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)))) ⊗≫
      ((((assocCounit X (unitObj B) Y).hom) ▷ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ▷ ((assocInv X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y)) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)) ≫ (𝟙 (X ⊗ (unitObj B ⊗ Y)) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ◁ (((assocInvNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y)).inv) ▷ (assocInv X Y X ⊗ₘ 𝟙 Y) ≫ (α_ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y))) (assocInv X (Y ⊗ X) Y) ((assocInv X Y X ⊗ₘ 𝟙 Y))).hom ≫ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ◁ ((pentRevShift X Y X Y).hom))) ⊗≫
      𝟙 _ := by bcp_norm; all_goals bicategory
    _ = 𝟙 _ ⊗≫
      (assocInv X (unitObj B) Y ◁ (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ◁ (((assocUnit X (Y ⊗ X) Y).hom) ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (assocInv X (unitObj B) Y ◁ (((assocNat (𝟙 X) E (𝟙 Y)).hom) ▷ ((assocInv X (Y ⊗ X) Y ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y)) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)) ≫ (assoc X (unitObj B) Y ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) ◁ (((assocInvNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y)).inv) ▷ (assocInv X Y X ⊗ₘ 𝟙 Y) ≫ (α_ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y))) (assocInv X (Y ⊗ X) Y) ((assocInv X Y X ⊗ₘ 𝟙 Y))).hom ≫ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ◁ ((pentRevShift X Y X Y).hom)))) ⊗≫
      (((assocCounit X (unitObj B) Y).hom) ▷ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫
      𝟙 _ := by rw [← whisker_exchange (((assocCounit X (unitObj B) Y).hom) ▷ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))) (((assocInvNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y)).inv) ▷ (assocInv X Y X ⊗ₘ 𝟙 Y) ≫ (α_ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y))) (assocInv X (Y ⊗ X) Y) ((assocInv X Y X ⊗ₘ 𝟙 Y))).hom ≫ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ◁ ((pentRevShift X Y X Y).hom))]; bcp_norm; all_goals bicategory
    _ = 𝟙 _ ⊗≫
      (assocInv X (unitObj B) Y ◁ (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ◁ ((((assocUnit X (Y ⊗ X) Y).hom) ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (α_ (assoc X (Y ⊗ X) Y) (assocInv X (Y ⊗ X) Y) (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y))).hom ≫ assoc X (Y ⊗ X) Y ◁ ((assocInvNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y)).inv)) ▷ (assocInv X Y X ⊗ₘ 𝟙 Y)))) ⊗≫
      (assocInv X (unitObj B) Y ◁ (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ◁ (assoc X (Y ⊗ X) Y ◁ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ◁ ((pentRevShift X Y X Y).hom))))) ⊗≫
      (assocInv X (unitObj B) Y ◁ (((assocNat (𝟙 X) E (𝟙 Y)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫
      (((assocCounit X (unitObj B) Y).hom) ▷ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫
      𝟙 _ := by rw [← whisker_exchange ((assocNat (𝟙 X) E (𝟙 Y)).hom) (((assocInvNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y)).inv) ▷ (assocInv X Y X ⊗ₘ 𝟙 Y) ≫ (α_ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y))) (assocInv X (Y ⊗ X) Y) ((assocInv X Y X ⊗ₘ 𝟙 Y))).hom ≫ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ◁ ((pentRevShift X Y X Y).hom))]; bcp_norm; all_goals bicategory
    _ = 𝟙 _ ⊗≫
      (assocInv X (unitObj B) Y ◁ (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ◁ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ◁ (((assocUnit X (Y ⊗ X) Y).hom) ▷ (assocInv X Y X ⊗ₘ 𝟙 Y))))) ⊗≫
      (assocInv X (unitObj B) Y ◁ (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Y) ◁ (((assocNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y)).hom) ▷ (assocInv X (Y ⊗ X) Y ≫ (assocInv X Y X ⊗ₘ 𝟙 Y)) ≫ (assoc X (Y ⊗ X) Y ≫ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y))) ◁ ((pentRevShift X Y X Y).hom)))) ⊗≫
      (assocInv X (unitObj B) Y ◁ (((assocNat (𝟙 X) E (𝟙 Y)).hom) ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫
      (((assocCounit X (unitObj B) Y).hom) ▷ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫
      𝟙 _ := by rw [assocUnit_pass]; bcp_norm; all_goals bicategory
    _ = _ := by
      rw [← whisker_exchange ((assocNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y)).hom) ((pentRevShift X Y X Y).hom)]
      simp only [bcpThetaL, bcpThetaPre]
      bcp_norm
      all_goals bicategory


/-- (U') The unit part of the route of `κ°` is the generator's `braidNat (𝟙 Y) (runitInv X)` and `μ` for `R•`, whiskered
by `a_{X,I,Y}` and closed by the counit of `a_{X,I,Y}`: the braided-unit input `braidNat_runitInv`
(`lem_braiding_naturality_runit_inv`), `μ⁻¹ ; μ` cancelled, the counit moved to the inserted unit (one interchange), and
the left triangle identity of `a_{X,I,Y}`. -/
theorem bcpUpsL_eq :
    bcpUpsL X Y =
      𝟙 _ ⊗≫ ((braidNat (𝟙 Y) (runitInv X)).hom ≫ braid Y X ◁ ((middleTwoUnitorRev X Y).hom)) ▷ assoc X (unitObj B) Y ⊗≫ ((braid Y X ≫ (𝟙 X ⊗ₘ lunitInv Y))) ◁ ((assocCounit X (unitObj B) Y).hom) ⊗≫ 𝟙 _ := by
  have T : ((assocUnit X (unitObj B) Y).hom) ▷ assoc X (unitObj B) Y ⊗≫ assoc X (unitObj B) Y ◁ ((assocCounit X (unitObj B) Y).hom) = (λ_ (assoc X (unitObj B) Y)).hom ≫ (ρ_ (assoc X (unitObj B) Y)).inv :=
    ((assocEquiv B).app (X, unitObj B, Y)).left_triangle_hom
  have hμ : ((braidNat (𝟙 Y) (runitInv X)).hom ≫ braid Y X ◁ ((middleTwoUnitorRev X Y).hom)) = 𝟙 _ ⊗≫
      (((runitInvTensor Y X).hom) ▷ braid Y (X ⊗ unitObj B)) ⊗≫
      ((runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ braid Y (X ⊗ unitObj B))) ◁ ((assocUnit X (unitObj B) Y).hom)) ⊗≫
      (runitInv (Y ⊗ X) ◁ (((hexR Y X (unitObj B)).hom) ▷ assocInv X (unitObj B) Y)) ⊗≫
      (((runitInvNaturality (braid Y X)).inv) ▷ (assoc X Y (unitObj B) ≫ ((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ assocInv X (unitObj B) Y))) ⊗≫
      (braid Y X ◁ (((runitInvTensor X Y).inv) ▷ ((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ assocInv X (unitObj B) Y))) ⊗≫
      (braid Y X ◁ (((tlComp₂₁ X (braidUnitInvZeta Y)).hom) ▷ assocInv X (unitObj B) Y)) ⊗≫
      𝟙 _ := by
    rw [braidNat_runitInv]
    simp only [braidNatRunitInvSplit]
    bcp_norm
    simp only [whiskerLeft_inv_hom, Category.comp_id]
  rw [hμ]
  symm
  calc _ = 𝟙 _ ⊗≫
      (((runitInvTensor Y X).hom) ▷ (braid Y (X ⊗ unitObj B) ≫ assoc X (unitObj B) Y)) ⊗≫
      ((runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ braid Y (X ⊗ unitObj B))) ◁ (((assocUnit X (unitObj B) Y).hom) ▷ assoc X (unitObj B) Y)) ⊗≫
      (((𝟙 (runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ (braid Y (X ⊗ unitObj B) ≫ assoc X (unitObj B) Y))) ⊗≫
      (runitInv (Y ⊗ X) ◁ ((hexR Y X (unitObj B)).hom)) ⊗≫
      (((runitInvNaturality (braid Y X)).inv) ▷ (assoc X Y (unitObj B) ≫ (𝟙 X ⊗ₘ braid Y (unitObj B)))) ⊗≫
      (braid Y X ◁ (((runitInvTensor X Y).inv) ▷ (𝟙 X ⊗ₘ braid Y (unitObj B)))) ⊗≫
      (braid Y X ◁ ((tlComp₂₁ X (braidUnitInvZeta Y)).hom)) ⊗≫
      𝟙 (braid Y X ≫ (𝟙 X ⊗ₘ lunitInv Y)))) ▷ (assocInv X (unitObj B) Y ≫ assoc X (unitObj B) Y) ≫ (braid Y X ≫ (𝟙 X ⊗ₘ lunitInv Y)) ◁ ((assocCounit X (unitObj B) Y).hom)) ⊗≫
      𝟙 _ := by bcp_norm; all_goals bicategory
    _ = 𝟙 _ ⊗≫
      (((runitInvTensor Y X).hom) ▷ (braid Y (X ⊗ unitObj B) ≫ assoc X (unitObj B) Y)) ⊗≫
      ((runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ braid Y (X ⊗ unitObj B))) ◁ (((assocUnit X (unitObj B) Y).hom) ▷ assoc X (unitObj B) Y ⊗≫ assoc X (unitObj B) Y ◁ ((assocCounit X (unitObj B) Y).hom))) ⊗≫
      ((𝟙 (runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ (braid Y (X ⊗ unitObj B) ≫ assoc X (unitObj B) Y))) ⊗≫
      (runitInv (Y ⊗ X) ◁ ((hexR Y X (unitObj B)).hom)) ⊗≫
      (((runitInvNaturality (braid Y X)).inv) ▷ (assoc X Y (unitObj B) ≫ (𝟙 X ⊗ₘ braid Y (unitObj B)))) ⊗≫
      (braid Y X ◁ (((runitInvTensor X Y).inv) ▷ (𝟙 X ⊗ₘ braid Y (unitObj B)))) ⊗≫
      (braid Y X ◁ ((tlComp₂₁ X (braidUnitInvZeta Y)).hom)) ⊗≫
      𝟙 (braid Y X ≫ (𝟙 X ⊗ₘ lunitInv Y)))) ⊗≫
      𝟙 _ := by rw [← whisker_exchange ((𝟙 (runitInv (Y ⊗ X) ≫ (assoc Y X (unitObj B) ≫ (braid Y (X ⊗ unitObj B) ≫ assoc X (unitObj B) Y))) ⊗≫
      (runitInv (Y ⊗ X) ◁ ((hexR Y X (unitObj B)).hom)) ⊗≫
      (((runitInvNaturality (braid Y X)).inv) ▷ (assoc X Y (unitObj B) ≫ (𝟙 X ⊗ₘ braid Y (unitObj B)))) ⊗≫
      (braid Y X ◁ (((runitInvTensor X Y).inv) ▷ (𝟙 X ⊗ₘ braid Y (unitObj B)))) ⊗≫
      (braid Y X ◁ ((tlComp₂₁ X (braidUnitInvZeta Y)).hom)) ⊗≫
      𝟙 (braid Y X ≫ (𝟙 X ⊗ₘ lunitInv Y)))) ((assocCounit X (unitObj B) Y).hom)]; bcp_norm; all_goals bicategory
    _ = _ := by
      rw [T]
      simp only [bcpUpsL]
      bcp_norm
      all_goals bicategory

/-- **The braid cancellation of the right opening bridge**: the two routes agree. Proof (DAG node
`lem_right_composite_opening_braid_cancellation`): both sides are structural 2-cells between the same words, built from the
pseudonaturality cells of `b`, `a`, `R•` and the modifications `R` (hexagon), `π` (pentagonator), `μ` and `ζ` (braiding-unit), with the
block passing associators by their naturality. The composition axiom of `b` at `(U_Y, R•_X ⊙ (U_X ⊗ E))` (`braidNat_comp_hom'`)
splits the generator's `braidNat` into `braidNat (𝟙 Y) (runitInv X)` and `braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)`; the modification axiom of `R`
at `(U_Y, U_X, E)` (`hexR_isModif`) carries `E` through the hexagon, after which `braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)` against `a` is the
hexagon's `(U_X ⊗ b_{Y,Y⊗X})` passing `E` (`braidNat (𝟙 Y) E`, the pieces (s8), (s12)); the unit part `braidNat (𝟙 Y) (runitInv X)`
with `runitInvTensor Y X`, `runitInvNaturality (braid Y X)`, `runitInvTensor X Y⁻¹` and `braidUnitInvZeta Y` against
`middleTwoUnitorRev X Y` is the braiding-unit axiom `b_{Y,I} = R•_Y ; L•_Y` (`runitInv_iso_lunitInv_braidUnit`, `braidUnit_isModif`,
`braidUnitZetaPhi_isModif`) with Stay's `μ` (`middleTwoUnitor_isModif`, `rightTwoUnitor_isModif`); the associator part
`pentagonInvPairMirror` against `pentRevShift` is `pentRev` read on the two sides of the unit of `a_{X,Y⊗X,Y}`
(`pentagonInvPairMirror_hom_eq`); the block and `E` pass `a_{X,Y⊗X,Y}` on the left and `a•_{X,Y⊗X,Y}` backwards on the right, and
the two passages agree by `assocUnit_isModif` (`assocUnit_pass`, `assocInvNat_inv_eq`) with the triangle identities of `a_{X,I,Y}`.
Formally: `braidCreationPassL_eq` and `braidCreationPassR_eq` write both routes as the braid of `Y` past `U_X ⊗ E`, an associator
part (`bcpThetaL`, `bcpThetaR`), a unit part (`bcpUpsL`, the generator's `braidNat (𝟙 Y) (runitInv X)` with `middleTwoUnitorRev`)
and the common tail `bcpTail`; `bcpThetaR_eq` and `bcpUpsL_eq` compare the parts, the latter through `braidNat_runitInv`
(`lem_braiding_naturality_runit_inv`, the one braided-unit input, a Q1-blocked `sorry`), and one interchange assembles them. -/
theorem braidCreationPass_eq : braidCreationPassL X Y E P = braidCreationPassR X Y E P := by
  rw [braidCreationPassL_eq, braidCreationPassR_eq, bcpUpsL_eq, bcpThetaR_eq]
  calc _ = 𝟙 _ ⊗≫ (𝟙 Y ⊗ₘ runitInv X) ◁ (((braidNat (𝟙 Y) (𝟙 X ⊗ₘ E)).hom) ▷ (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ (assocInv X Y X ⊗ₘ 𝟙 Y))) ⊗≫ (((𝟙 Y ⊗ₘ runitInv X) ≫ braid Y (X ⊗ unitObj B)) ◁ (bcpThetaL X Y E P) ≫ ((braidNat (𝟙 Y) (runitInv X)).hom ≫ braid Y X ◁ ((middleTwoUnitorRev X Y).hom)) ▷ (assoc X (unitObj B) Y ≫ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y)))))) ⊗≫
        (braid Y X ≫ (𝟙 X ⊗ₘ lunitInv Y)) ◁ (((assocCounit X (unitObj B) Y).hom) ▷ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 X ⊗ₘ assoc Y X Y) ≫ (assocInv X Y (X ⊗ Y) ≫ assocInv (X ⊗ Y) X Y))))) ⊗≫ bcpTail X Y E P := by bcp_norm; all_goals bicategory
    _ = _ := by rw [whisker_exchange ((braidNat (𝟙 Y) (runitInv X)).hom ≫ braid Y X ◁ ((middleTwoUnitorRev X Y).hom)) (bcpThetaL X Y E P)]; bcp_norm; all_goals bicategory

end BraidedMonoidalBicategory

end Cattrace
