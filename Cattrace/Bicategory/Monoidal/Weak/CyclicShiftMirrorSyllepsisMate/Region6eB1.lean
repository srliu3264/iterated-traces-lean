import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB4
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.FullMateVarCommute

/-!
# Region 6e, brick (B1) of the MIRROR mate identity: KitLᵐ's opening of `f'ᵐ` is node F's left-first opening — CR's brick (B4) at the letters `(S, R', R, S')`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's brick B1
(`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB1`, md5 632211b5). Letters `Zᵐ = S' ⊗ R`, `f'ᵐ = b_{R'⊗S,Zᵐ}`,
`a• = a•_{Zᵐ,R',S}`; `f'ᵐ` is node F's block braiding at `(R', S, S', R)`.

**The mirror EXCHANGES CR's two bricks.** `Mᵐ` opens `f'ᵐ` by F's LEFT-first opening (`blockBraidFramedToHalfL R' S S' R`: the hexagon
`S_{R',S,Zᵐ}` alone, no pentagon cell), where the lower `M` opens `f'` right-first (CR's B1, with the frame cells as mates of `pentVar₁`/`pentVar₂`).
And KitLᵐ's opening `cyclicShiftMirrorOpenF R R' S S' : f'ᵐ ⊙ a• ≅ a_{R',S,Zᵐ} ⊙ hexSTgt R' S Zᵐ` (`η_{R',S,Zᵐ}` then `S_{R',S,Zᵐ}`, Region6e2) is,
up to the (V3) variation along `a_{Zᵐ,R',S} ⊣ a•`, the lower chain's own R4' cell at the exchanged letters: `cyclicShiftHexR4 R S' S R' : f'ᵐ ≅
a_{R',S,Zᵐ} ⊙ hexSTgt R' S Zᵐ ⊙ a_{Zᵐ,R',S}` (`cyclicShiftHexR4_exch_eq_varSrcLast_mirrorOpenF`, coherence). So the mirror of B1 is CR's brick B4
at `(S, R', R, S')` — `cyclicShiftHexR4_eq_blockBraidFramedToHalfL S R' R S'`, CITED, not transcribed: units only — read back through the variation:

* `cyclicShiftMirrorOpenF_eq_varTgtLast_hexR4 : cyclicShiftMirrorOpenF R R' S S' = varTgtLast (assocUnit Zᵐ R' S) (cyclicShiftHexR4 R S' S R')`
  (the library's (V3)/(V4) round trip `varTgtLast_varSrcLast`, FullMateVarCommute, with the triangle `assocCounit_inv_assocUnit_inv_left_id Zᵐ R' S`
  of `a• ⊣ a`);
* `cyclicShiftHexR4_eq_blockBraidFramedToHalfL_units (R R' S S') : cyclicShiftHexR4 S S' R R' = F ≪⊗≫ U₄⁻¹ ≪⊗≫ U₃⁻¹ ≪⊗≫ U₂⁻¹ ≪⊗≫ U₁⁻¹ ≪⊗≫ 𝟙` — CR's B4
  solved for the chain cell, GENERIC in the four letters (`F = blockBraidFramedIso R' R S' S ≪≫ Front ◁ blockBraidFramedToHalfL R' R S' S ▷ Back`, `U₁–U₄` CR's
  four unit insertions), the four pairs cancelled from the inside; used at `(S, R', R, S')` here and at `(S', S, R', R)` by B2ᵐ (Region6eB2);
* **(B1ᵐ)** `cyclicShiftMirrorOpenF_eq_blockBraidFramedToHalfL : cyclicShiftMirrorOpenF R R' S S' = varTgtLast (assocUnit Zᵐ R' S) (F ≪⊗≫ U₄⁻¹ ≪⊗≫
  U₃⁻¹ ≪⊗≫ U₂⁻¹ ≪⊗≫ U₁⁻¹ ≪⊗≫ 𝟙)` — the in-place form for the mirror of 6e₂r: `f'ᵐ` in F's HalfL form at the START of `Mᵐ₅`, followed by the four unit
  cancellations and the variation's `ε_{Zᵐ,R',S}`-type closing (`a ◁ η⁻¹`).

NOT a transcription of CR's B1 (which has pentagon frame cells and three interchanges): the mirror brick is units only and cites CR's B4 at the exchanged
letters; no `pentVar₂` and no bridge occurs here (BB's bridge `pentVar₂_eq_pentVar₂Mirror_bridge` lives in `Weak/PentVarMirrorBridge`, for the Θᵐ side).
Generator: `lean/.sandbox/G1/direct_plans/BB/cs/gen_region6eB1_mirror.py` (the U's read off the frozen B4 with R ↔ S).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The lower chain's R4' cell at the exchanged letters is KitLᵐ's opening of `f'ᵐ` varied along `a_{Zᵐ,R',S} ⊣ a•_{Zᵐ,R',S}` (coherence: both are
`η_{R',S,Zᵐ} ▷ _` then `a_{R',S,Zᵐ} ◁ S_{R',S,Zᵐ}`). -/
theorem cyclicShiftHexR4_exch_eq_varSrcLast_mirrorOpenF (R R' S S' : B) :
    cyclicShiftHexR4 R S' S R' =
      varSrcLast (assocCounit (S' ⊗ R) R' S).symm (cyclicShiftMirrorOpenF R R' S S') := by
  ext
  simp only [cyclicShiftHexR4, cyclicShiftMirrorOpenF, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- KitLᵐ's opening of `f'ᵐ` is the lower R4' cell at the exchanged letters, read back through the variation (the round trip with the triangle of
`a•_{Zᵐ,R',S} ⊣ a_{Zᵐ,R',S}`, `assocCounit_inv_assocUnit_inv_left_id`). -/
theorem cyclicShiftMirrorOpenF_eq_varTgtLast_hexR4 (R R' S S' : B) :
    cyclicShiftMirrorOpenF R R' S S' =
      varTgtLast (assocUnit (S' ⊗ R) R' S) (cyclicShiftHexR4 R S' S R') := by
  have tri : (assocCounit (S' ⊗ R) R' S).inv ▷ assocInv (S' ⊗ R) R' S ≫ (α_ _ _ _).hom ≫
      assocInv (S' ⊗ R) R' S ◁ (assocUnit (S' ⊗ R) R' S).inv =
      (λ_ (assocInv (S' ⊗ R) R' S)).hom ≫ (ρ_ (assocInv (S' ⊗ R) R' S)).inv := by
    have h := assocCounit_inv_assocUnit_inv_left_id (S' ⊗ R) R' S
    rw [← cancel_epi (λ_ (assocInv (S' ⊗ R) R' S)).inv, ← cancel_mono (ρ_ (assocInv (S' ⊗ R) R' S)).hom]
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] using h
  have h := varTgtLast_varSrcLast (assocCounit (S' ⊗ R) R' S).symm (assocUnit (S' ⊗ R) R' S).symm tri
    (cyclicShiftMirrorOpenF R R' S S')
  rw [Iso.symm_symm_eq, ← cyclicShiftHexR4_exch_eq_varSrcLast_mirrorOpenF] at h
  exact h.symm

/-- CR's brick B4 solved for the chain cell (generic in the four letters): `cyclicShiftHexR4 S S' R R'` is node F's left-first opening of `g'`
followed by the four unit cancellations (the inverses of CR's insertions, from the inside out). Instances: `(S, R', R, S')` for B1ᵐ (`f'ᵐ`),
`(S', S, R', R)` for B2ᵐ (`g'ᵐ`). -/
theorem cyclicShiftHexR4_eq_blockBraidFramedToHalfL_units (R R' S S' : B) :
    cyclicShiftHexR4 S S' R R' =
      (blockBraidFramedIso R' R S' S ≪≫
        whiskerLeftIso (blockBraidFront R' R S' S)
          (whiskerRightIso (blockBraidFramedToHalfL R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
        (whiskerLeftIso (blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit S' (S ⊗ R') R) ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))).symm ≪⊗≫
        (whiskerLeftIso (blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S)) (whiskerRightIso (whiskerRightEquivCounit (assocUnit S' S R').symm R).symm (assoc (S' ⊗ S) R' R))).symm ≪⊗≫
        (whiskerLeftIso (assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) (whiskerRightIso (assocCounit R' (R ⊗ S') S).symm ((𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))).symm ≪⊗≫
        (whiskerLeftIso (assoc R' R (S' ⊗ S)) (whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit R S' S)).symm (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))).symm ≪⊗≫
        Iso.refl _ := by
  have h := congrArg Iso.hom (cyclicShiftHexR4_eq_blockBraidFramedToHalfL R R' S S')
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv]
  rw [← h]
  symm
  calc _ = 𝟙 _ ⊗≫
          (cyclicShiftHexR4 S S' R R').hom ⊗≫
          (assoc R' R (S' ⊗ S)) ◁ ((whiskerLeftEquivCounit R' (assocCounit R S' S)).inv ▷ (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
          (assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) ◁ ((assocCounit R' (R ⊗ S') S).inv ▷ ((𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
          (blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S)) ◁ ((whiskerRightEquivCounit (assocUnit S' S R').symm R).inv ▷ (assoc (S' ⊗ S) R' R)) ⊗≫
          ((blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ◁ ((assocUnit S' (S ⊗ R') R).hom ▷ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≫ (blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ◁ ((assocUnit S' (S ⊗ R') R).inv ▷ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))) ⊗≫
          (blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S)) ◁ ((whiskerRightEquivCounit (assocUnit S' S R').symm R).hom ▷ (assoc (S' ⊗ S) R' R)) ⊗≫
          (assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) ◁ ((assocCounit R' (R ⊗ S') S).hom ▷ ((𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
          (assoc R' R (S' ⊗ S)) ◁ ((whiskerLeftEquivCounit R' (assocCounit R S' S)).hom ▷ (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (cyclicShiftHexR4 S S' R R').hom ⊗≫
          (assoc R' R (S' ⊗ S)) ◁ ((whiskerLeftEquivCounit R' (assocCounit R S' S)).inv ▷ (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
          (assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) ◁ ((assocCounit R' (R ⊗ S') S).inv ▷ ((𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
          ((blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S)) ◁ ((whiskerRightEquivCounit (assocUnit S' S R').symm R).inv ▷ (assoc (S' ⊗ S) R' R)) ≫ (blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S)) ◁ ((whiskerRightEquivCounit (assocUnit S' S R').symm R).hom ▷ (assoc (S' ⊗ S) R' R))) ⊗≫
          (assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) ◁ ((assocCounit R' (R ⊗ S') S).hom ▷ ((𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
          (assoc R' R (S' ⊗ S)) ◁ ((whiskerLeftEquivCounit R' (assocCounit R S' S)).hom ▷ (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
          𝟙 _ := by
        rw [← whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫
          (cyclicShiftHexR4 S S' R R').hom ⊗≫
          (assoc R' R (S' ⊗ S)) ◁ ((whiskerLeftEquivCounit R' (assocCounit R S' S)).inv ▷ (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
          ((assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) ◁ ((assocCounit R' (R ⊗ S') S).inv ▷ ((𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R)) ≫ (assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) ◁ ((assocCounit R' (R ⊗ S') S).hom ▷ ((𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))) ⊗≫
          (assoc R' R (S' ⊗ S)) ◁ ((whiskerLeftEquivCounit R' (assocCounit R S' S)).hom ▷ (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
          𝟙 _ := by
        rw [← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫
          (cyclicShiftHexR4 S S' R R').hom ⊗≫
          ((assoc R' R (S' ⊗ S)) ◁ ((whiskerLeftEquivCounit R' (assocCounit R S' S)).inv ▷ (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R)) ≫ (assoc R' R (S' ⊗ S)) ◁ ((whiskerLeftEquivCounit R' (assocCounit R S' S)).hom ▷ (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))) ⊗≫
          𝟙 _ := by
        rw [← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id]
        bicategory
    _ = _ := by
        rw [← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id]
        bicategory

/-- **(B1ᵐ)** KitLᵐ's opening `cyclicShiftMirrorOpenF R R' S S'` is node F's `blockBraidFramedIso R' S S' R ≪≫ Front ◁ blockBraidFramedToHalfL R' S S' R ▷ Back`
followed by the four unit cancellations, all read through the variation along `a_{Zᵐ,R',S} ⊣ a•_{Zᵐ,R',S}` (`varTgtLast (assocUnit Zᵐ R' S)`): `f'ᵐ` in
F's HalfL form at the start. CR's B4 at `(S, R', R, S')` + the round trip; units only. -/
theorem cyclicShiftMirrorOpenF_eq_blockBraidFramedToHalfL (R R' S S' : B) :
    cyclicShiftMirrorOpenF R R' S S' =
      varTgtLast (assocUnit (S' ⊗ R) R' S)
        ((blockBraidFramedIso R' S S' R ≪≫
        whiskerLeftIso (blockBraidFront R' S S' R)
          (whiskerRightIso (blockBraidFramedToHalfL R' S S' R) (blockBraidBack R' S S' R))) ≪⊗≫
          (whiskerLeftIso (blockBraidFront R' S S' R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ hexSTgt R' S (S' ⊗ R) ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso (assocUnit S' (R ⊗ R') S) ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S))).symm ≪⊗≫
          (whiskerLeftIso (blockBraidFront R' S S' R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ hexSTgt R' S (S' ⊗ R)) (whiskerRightIso (whiskerRightEquivCounit (assocUnit S' R R').symm S).symm (assoc (S' ⊗ R) R' S))).symm ≪⊗≫
          (whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (whiskerRightIso (assocCounit R' (S ⊗ S') R).symm ((𝟙 R' ⊗ₘ assoc S S' R) ≫ hexSTgt R' S (S' ⊗ R) ≫ assoc (S' ⊗ R) R' S))).symm ≪⊗≫
          (whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit S S' R)).symm (hexSTgt R' S (S' ⊗ R) ≫ assoc (S' ⊗ R) R' S))).symm ≪⊗≫
          Iso.refl _) := by
  rw [cyclicShiftMirrorOpenF_eq_varTgtLast_hexR4, cyclicShiftHexR4_eq_blockBraidFramedToHalfL_units S R' R S']

end BraidedMonoidalBicategory
end Cattrace
