import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20a
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# The Breen bridge, right strand: `braidNat (braid X Y) (𝟙 Z)` through the mirror chain's Yang–Baxter cell `breenFramedIsoMirrorR`

Generic brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (statement, definition and plan: G1 hand BB; proof:
G3 hand BN, text protocol; 2026-12-02; CS's fit of 2026-12-02). The right-strand twin of `braidNatSndViaBreen` / `braidNat_snd_eq_viaBreen`
(`Weak/SyllepsisYangBaxterMirror.lean`, G1): there the second-slot slide `braidNat (𝟙 X) (braid Y Z)` is the Yang–Baxter cell `breenFramedIsoMirror X Y Z`
between an opening and a closing `hexRVar₁`; here the FIRST-slot slide `braidNat (braid X Y) (𝟙 Z)` — the bare slide inside the mirror node's letter
slides, whose strands pass from the right — is the mirror chain's Yang–Baxter cell `breenFramedIsoMirrorR X Y Z` (SU2's mirror Region6f1a: the cell of the
mirror reductions `cyclicShiftMirrorReduce₀/₅`) between an opening and a closing `hexSVar₁`. Mirror dictionary (BB's `cs/s3/gm.py`): objects reversed,
`hexRVar₁ X Z Y ↦ hexSVar₁ Y Z X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`, `braidNat f g ↦ braidNat gᵐ fᵐ`; the statement below is the
image of `braidNat_snd_eq_viaBreen Z Y X` with `X ↔ Z` renamed.

The proof is NOT the mirror of the lower proof: the axiom `breen` is not its own letterwise mirror (its left side has `hexRVar₁` and the second-slot
slide, its right side `hexSVarFirst`, `hexSVarLast` and the first-slot slide), and `breenFramedIsoMirrorR` is built from the SECOND-slot slide. Used by the
mirrors of CR's Region6fT20b/T20e (Breen forms of the whisker slides), of BRK-K′ (`bfm_inv_eq_RB`), of BrickYangBaxterTransport and of BRK-T.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

section Framed

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The first-slot naturality cell `b_{(b_{X,Y}, U_Z)} : (b_{X,Y} ⊗ Z) ⊙ b_{Y⊗X,Z} ≅ b_{X⊗Y,Z} ⊙ (Z ⊗ b_{X,Y})` rebuilt around the mirror chain's
Yang–Baxter cell: `(b_{X,Y} ⊗ Z) ◁ S_1(Y,X,Z)` opens `b_{Y⊗X,Z}` (`hexSVar₁`), `breenFramedIsoMirrorR X Y Z` is read backwards,
`S_1(X,Y,Z)⁻¹ ▷ (Z ⊗ b_{X,Y})` closes `b_{X⊗Y,Z}`. The mirror image of `braidNatSndViaBreen` (no frame to cancel). -/
def braidNatFstViaBreenR (X Y Z : B) :
    (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z ≅ braid (X ⊗ Y) Z ≫ (𝟙 Z ⊗ₘ braid X Y) :=
  whiskerLeftIso (braid X Y ⊗ₘ 𝟙 Z) (hexSVar₁ Y X Z) ≪⊗≫
    (breenFramedIsoMirrorR X Y Z).symm ≪⊗≫
    whiskerRightIso (hexSVar₁ X Y Z).symm (𝟙 Z ⊗ₘ braid X Y)

end Framed

section Frames

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- (S-front.) `S_1(X,Y,Z)` followed by `S'_1(X,Y,Z)⁻¹ ▷ a_{Z,X,Y}` is the insertion `b_{X⊗Y,Z} ◁ (ε^a_{Z,X,Y})⁻¹`: the definition of `hexSVar₁` as
`varSrcLast (assocCounit Z X Y).symm (hexSVarFirst X Y Z)` and `Iso.hom_inv_id`. -/
private theorem hexSVar₁_hom_hexSVarFirst_inv (X Y Z : B) :
    (hexSVar₁ X Y Z).hom ⊗≫ (hexSVarFirst X Y Z).inv ▷ assoc Z X Y =
      𝟙 _ ⊗≫ braid (X ⊗ Y) Z ◁ (assocCounit Z X Y).inv ⊗≫ 𝟙 _ := by
  simp only [hexSVar₁, varSrcLast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ braid (X ⊗ Y) Z ◁ (assocCounit Z X Y).inv ⊗≫
          ((hexSVarFirst X Y Z).hom ≫ (hexSVarFirst X Y Z).inv) ▷ assoc Z X Y ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- (S-back.) `a_{X,Y,Z} ◁ S''_1(X,Y,Z)` followed by `S_1(X,Y,Z)⁻¹` is the removal `(η^a_{X,Y,Z})⁻¹ ▷ b_{X⊗Y,Z}`: `hexS ; hexS⁻¹` cancels, and the
insertion `(ε^a_{Z,X,Y})⁻¹` cancels against the removal `ε^a_{Z,X,Y}` after one `whisker_exchange` with `(η^a_{X,Y,Z})⁻¹`. No triangle. -/
private theorem hexSVarLast_hom_hexSVar₁_inv (X Y Z : B) :
    assoc X Y Z ◁ (hexSVarLast X Y Z).hom ⊗≫ (hexSVar₁ X Y Z).inv =
      𝟙 _ ⊗≫ (assocUnit X Y Z).inv ▷ braid (X ⊗ Y) Z ⊗≫ 𝟙 _ := by
  have ex := whisker_exchange (assocUnit X Y Z).inv (braid (X ⊗ Y) Z ◁ (assocCounit Z X Y).inv)
  simp only [hexSVarLast, hexSVar₁, hexSVarFirst, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  calc _ = 𝟙 _ ⊗≫ assoc X Y Z ◁ ((assocInv X Y Z ≫ braid (X ⊗ Y) Z) ◁ (assocCounit Z X Y).inv) ⊗≫
          assoc X Y Z ◁ (((hexS X Y Z).hom ≫ (hexS X Y Z).inv) ▷ assoc Z X Y) ⊗≫
          (assocUnit X Y Z).inv ▷ (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ assoc Z X Y) ⊗≫
          braid (X ⊗ Y) Z ◁ (assocCounit Z X Y).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((assoc X Y Z ≫ assocInv X Y Z) ◁ (braid (X ⊗ Y) Z ◁ (assocCounit Z X Y).inv) ≫
            (assocUnit X Y Z).inv ▷ (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ assoc Z X Y)) ⊗≫
          braid (X ⊗ Y) Z ◁ (assocCounit Z X Y).hom ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ ((assocUnit X Y Z).inv ▷ (braid (X ⊗ Y) Z ≫ 𝟙 _) ≫
            𝟙 _ ◁ (braid (X ⊗ Y) Z ◁ (assocCounit Z X Y).inv)) ⊗≫
          braid (X ⊗ Y) Z ◁ (assocCounit Z X Y).hom ⊗≫ 𝟙 _ := by
        rw [ex]
    _ = 𝟙 _ ⊗≫ (assocUnit X Y Z).inv ▷ braid (X ⊗ Y) Z ⊗≫
          braid (X ⊗ Y) Z ◁ ((assocCounit Z X Y).inv ≫ (assocCounit Z X Y).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- (R-front.) `R''_1(X,Y,Z)⁻¹` is the insertion `η^a_{X,Y,Z} ▷ (…)` followed by `a_{X,Y,Z} ◁ R_1(X,Y,Z)⁻¹`: the two `η^a_{Y,Z,X}` removals agree,
`hexR⁻¹` passes the insertion by one `whisker_exchange`, and `η^a_{X,Y,Z} ▷ a ; a ◁ ε^a_{X,Y,Z}` is the left triangle of `a ⊣ a•`
(`assocUnit_assocCounit_left`). -/
private theorem hexRVarLast_inv_eq (X Y Z : B) :
    (hexRVarLast X Y Z).inv =
      𝟙 _ ⊗≫ (assocUnit X Y Z).hom ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X) ⊗≫
        assoc X Y Z ◁ (hexRVar₁ X Y Z).inv ⊗≫ 𝟙 _ := by
  have tri := assocUnit_assocCounit_left X Y Z
  have ex := whisker_exchange (assocUnit X Y Z).hom ((hexR X Y Z).inv ▷ assocInv Y Z X)
  simp only [hexRVarLast, hexRVar₁, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv]
  symm
  calc _ = 𝟙 _ ⊗≫ ((assocUnit X Y Z).hom ▷ (hexRTgt X Y Z ≫ assocInv Y Z X) ≫
            (assoc X Y Z ≫ assocInv X Y Z) ◁ ((hexR X Y Z).inv ▷ assocInv Y Z X)) ⊗≫
          assoc X Y Z ◁ ((assocCounit X Y Z).hom ▷ (braid X (Y ⊗ Z) ≫ assoc Y Z X ≫ assocInv Y Z X)) ⊗≫
          (assoc X Y Z ≫ braid X (Y ⊗ Z)) ◁ (assocUnit Y Z X).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ ((hexR X Y Z).inv ▷ assocInv Y Z X) ≫
            (assocUnit X Y Z).hom ▷ (hexRSrc X Y Z ≫ assocInv Y Z X)) ⊗≫
          assoc X Y Z ◁ ((assocCounit X Y Z).hom ▷ (braid X (Y ⊗ Z) ≫ assoc Y Z X ≫ assocInv Y Z X)) ⊗≫
          (assoc X Y Z ≫ braid X (Y ⊗ Z)) ◁ (assocUnit Y Z X).inv ⊗≫ 𝟙 _ := by
        rw [ex]
    _ = 𝟙 _ ⊗≫ (hexR X Y Z).inv ▷ assocInv Y Z X ⊗≫
          ((assocUnit X Y Z).hom ▷ assoc X Y Z ≫ (α_ _ _ _).hom ≫ assoc X Y Z ◁ (assocCounit X Y Z).hom) ▷
            (braid X (Y ⊗ Z) ≫ assoc Y Z X ≫ assocInv Y Z X) ⊗≫
          (assoc X Y Z ≫ braid X (Y ⊗ Z)) ◁ (assocUnit Y Z X).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [tri]; bicategory

/-- (R-back.) `R'_1(X,Y,Z)` is `R_1(X,Y,Z) ▷ a_{Y,Z,X}` followed by the removal `(…) ◁ ε^a_{Y,Z,X}`: by the definition of `hexRVar₁` as
`varSrcLast (assocUnit Y Z X) (hexRVarFirst X Y Z)`, one `whisker_exchange`, and the left triangle of `a ⊣ a•` at `(Y, Z, X)`. -/
private theorem hexRVarFirst_hom_eq (X Y Z : B) :
    (hexRVarFirst X Y Z).hom =
      𝟙 _ ⊗≫ (hexRVar₁ X Y Z).hom ▷ assoc Y Z X ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z)) ◁ (assocCounit Y Z X).hom ⊗≫ 𝟙 _ := by
  have tri := assocUnit_assocCounit_left Y Z X
  have ex := whisker_exchange (hexRVarFirst X Y Z).hom (assocCounit Y Z X).hom
  have h1 : (hexRVar₁ X Y Z).hom =
      𝟙 _ ⊗≫ braid X (Y ⊗ Z) ◁ (assocUnit Y Z X).hom ⊗≫ (hexRVarFirst X Y Z).hom ▷ assocInv Y Z X ⊗≫ 𝟙 _ := by
    simp only [hexRVar₁, hexRVarFirst, varSrcLast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  rw [h1]
  symm
  calc _ = 𝟙 _ ⊗≫ braid X (Y ⊗ Z) ◁ ((assocUnit Y Z X).hom ▷ assoc Y Z X) ⊗≫
          ((hexRVarFirst X Y Z).hom ▷ (assocInv Y Z X ≫ assoc Y Z X) ≫
            (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z)) ◁ (assocCounit Y Z X).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ braid X (Y ⊗ Z) ◁ ((assocUnit Y Z X).hom ▷ assoc Y Z X) ⊗≫
          ((braid X (Y ⊗ Z) ≫ assoc Y Z X) ◁ (assocCounit Y Z X).hom ≫ (hexRVarFirst X Y Z).hom ▷ 𝟙 _) ⊗≫ 𝟙 _ := by
        rw [ex]
    _ = 𝟙 _ ⊗≫ braid X (Y ⊗ Z) ◁ ((assocUnit Y Z X).hom ▷ assoc Y Z X ≫ (α_ _ _ _).hom ≫
            assoc Y Z X ◁ (assocCounit Y Z X).hom) ⊗≫ (hexRVarFirst X Y Z).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [tri]; bicategory

end Frames

section Breen

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- The mirror chain's Yang–Baxter cell inverted is the lower one conjugated by the frame `a_{X,Y,Z}`, `a_{Z,Y,X}`:
`(breenFramedIsoMirrorR X Y Z)⁻¹ = η^a_{X,Y,Z} ▷ (…) ; a_{X,Y,Z} ◁ ((breenFramedIsoMirror X Y Z).hom ▷ a_{Z,Y,X}) ; (…) ◁ ε^a_{Z,Y,X}`.
The two R-frames (`hexRVarLast_inv_eq X Y Z`, `hexRVarFirst_hom_eq X Z Y`) turn `(breenFramedIsoMirrorR X Y Z)⁻¹` into the LEFT side of
Stay's Breen axiom between the insertion and the removal; `breen X Y Z` replaces it by the RIGHT side, which is `breenFramedIsoMirror X Y Z`. -/
private theorem breenFramedIsoMirrorR_inv_eq (X Y Z : B) :
    (breenFramedIsoMirrorR X Y Z).inv =
      𝟙 _ ⊗≫ (assocUnit X Y Z).hom ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫
          (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X) ⊗≫
        assoc X Y Z ◁ ((breenFramedIsoMirror X Y Z).hom ▷ assoc Z Y X) ⊗≫
        (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y)) ◁
          (assocCounit Z Y X).hom ⊗≫ 𝟙 _ := by
  have hb := BraidedMonoidalBicategoryWeak.breen X Y Z
  have h0 : (breenFramedIsoMirrorR X Y Z).inv =
      𝟙 _ ⊗≫ (hexRVarLast X Y Z).inv ▷ ((braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X) ⊗≫
        assoc X Y Z ◁ ((braidNat (𝟙 X) (braid Y Z)).inv ▷ assoc Z Y X) ⊗≫
        (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z)) ◁ (hexRVarFirst X Z Y).hom ⊗≫ 𝟙 _ := by
    simp only [breenFramedIsoMirrorR, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv]
    bicategory
  rw [h0, hexRVarLast_inv_eq X Y Z, hexRVarFirst_hom_eq X Z Y]
  calc _ = 𝟙 _ ⊗≫ (assocUnit X Y Z).hom ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫
            (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X) ⊗≫
          assoc X Y Z ◁ ((𝟙 (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫
                (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
              (hexRVar₁ X Y Z).inv ▷ (braid Y Z ⊗ₘ 𝟙 X) ⊗≫
              (braidNat (𝟙 X) (braid Y Z)).inv ⊗≫
              (𝟙 X ⊗ₘ braid Y Z) ◁ (hexRVar₁ X Z Y).hom ⊗≫
              𝟙 ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫
                (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)) ▷ assoc Z Y X) ⊗≫
          (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y)) ◁
            (assocCounit Z Y X).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocUnit X Y Z).hom ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫
            (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X) ⊗≫
          assoc X Y Z ◁ ((𝟙 (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫
                (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
              assocInv X Y Z ◁ (braid X Y ⊗ₘ 𝟙 Z) ◁ (hexSVarFirst Y X Z).inv ⊗≫
              assocInv X Y Z ◁ ((braidNat (braid X Y) (𝟙 Z)).hom ▷ assocInv Z Y X) ⊗≫
              (hexSVarLast X Y Z).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) ⊗≫
              𝟙 ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫
                (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)) ▷ assoc Z Y X) ⊗≫
          (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y)) ◁
            (assocCounit Z Y X).hom ⊗≫ 𝟙 _ := by
        rw [hb]
    _ = _ := by
        simp only [breenFramedIsoMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom]
        bicategory

/-- **The Breen bridge, right strand.** `braidNat (braid X Y) (𝟙 Z) = braidNatFstViaBreenR X Y Z`.

Source: the mirror of `braidNat_snd_eq_viaBreen` (`Weak/SyllepsisYangBaxterMirror.lean`); Stay's Breen polytope axiom (`BraidedMonoidalBicategoryWeak.breen`,
`Weak/Braided.lean` l. 454).

**Proof (in words; every cell named).** Write `a = assoc`, `a• = assocInv`, `η_{X,Y,Z} = assocUnit X Y Z : 𝟙 ≅ a ≫ a•`, `ε_{X,Y,Z} = assocCounit X Y Z :
a• ≫ a ≅ 𝟙`, `b = braid`. Recall (`Weak/Braided.lean`, mirror Region6f1a): `hexRVarFirst X Y Z = varSrcFirst ε_{X,Y,Z} (hexR X Y Z)`,
`hexRVarLast X Y Z = varSrcLast η_{Y,Z,X} (α ≪≫ hexR X Y Z)`, `hexRVar₁ X Y Z = varSrcLast η_{Y,Z,X} (hexRVarFirst X Y Z)`;
`hexSVarFirst X Y Z = varSrcFirst η_{X,Y,Z}.symm (hexS X Y Z)`, `hexSVarLast X Y Z = varSrcLast ε_{Z,X,Y}.symm (α ≪≫ hexS X Y Z)`,
`hexSVar₁ X Y Z = varSrcLast ε_{Z,X,Y}.symm (hexSVarFirst X Y Z)`;
`breenFramedIsoMirror X Y Z = a•_{X,Y,Z} ◁ (b_{X,Y} ⊗ Z) ◁ (hexSVarFirst Y X Z)⁻¹ ; a•_{X,Y,Z} ◁ (braidNat (b_{X,Y}) (𝟙 Z) ▷ a•_{Z,Y,X}) ;
hexSVarLast X Y Z ▷ ((Z ⊗ b_{X,Y}) ≫ a•_{Z,Y,X})`;
`breenFramedIsoMirrorR X Y Z = (a_{X,Y,Z} ≫ (X ⊗ b_{Y,Z})) ◁ (hexRVarFirst X Z Y)⁻¹ ; a_{X,Y,Z} ◁ (braidNat (𝟙 X) (b_{Y,Z}) ▷ a_{Z,Y,X}) ;
hexRVarLast X Y Z ▷ ((b_{Y,Z} ⊗ X) ≫ a_{Z,Y,X})`.

1. (The R-frames.) Inside `(breenFramedIsoMirrorR X Y Z)⁻¹` the two hexagon variations around the second-slot slide are re-cut to `hexRVar₁`, up to the
   frame of `a ⊣ a•`:
   (R-front, `hexRVarLast_inv_eq`) `(hexRVarLast X Y Z)⁻¹ = η_{X,Y,Z} ▷ ((b_{X,Y} ⊗ Z) ≫ a_{Y,X,Z} ≫ (Y ⊗ b_{X,Z}) ≫ a•_{Y,Z,X}) ; a_{X,Y,Z} ◁ (hexRVar₁ X Y Z)⁻¹`
   up to associators: unfold `varSrcLast`/`varSrcFirst`; the two `η_{Y,Z,X}` removals agree, `(hexR X Y Z)⁻¹` passes the insertion by one
   `whisker_exchange`, and `η_{X,Y,Z} ▷ a_{X,Y,Z} ; a_{X,Y,Z} ◁ ε_{X,Y,Z}` is the LEFT triangle of `a ⊣ a•` — the landed
   `assocUnit_assocCounit_left X Y Z` (`ThreeBlockCells/AssocEquivTriangles`);
   (R-back, `hexRVarFirst_hom_eq`) `hexRVarFirst X Z Y = hexRVar₁ X Z Y ▷ a_{Z,Y,X} ; (a•_{X,Z,Y} ≫ hexRTgt X Z Y) ◁ ε_{Z,Y,X}` up to associators: by the
   definition `hexRVar₁ X Z Y = varSrcLast η_{Z,Y,X} (hexRVarFirst X Z Y)`, one `whisker_exchange`, and the LEFT triangle again
   (`assocUnit_assocCounit_left Z Y X`).
2. (Breen.) After step 1, `(breenFramedIsoMirrorR X Y Z)⁻¹` is the insertion `η_{X,Y,Z}`, then `a_{X,Y,Z} ◁ (L ▷ a_{Z,Y,X})` with
   `L = (hexRVar₁ X Y Z)⁻¹ ▷ (b_{Y,Z} ⊗ X) ; (braidNat (𝟙 X) (b_{Y,Z}))⁻¹ ; (X ⊗ b_{Y,Z}) ◁ hexRVar₁ X Z Y` — exactly the LEFT side of the axiom
   `BraidedMonoidalBicategoryWeak.breen X Y Z` — then the removal `ε_{Z,Y,X}`. The axiom, used directly, replaces `L` by its RIGHT side, which is
   `(breenFramedIsoMirror X Y Z).hom` by definition. Result (`breenFramedIsoMirrorR_inv_eq`): `(breenFramedIsoMirrorR X Y Z)⁻¹ = η_{X,Y,Z} ▷ (…) ;
   a_{X,Y,Z} ◁ ((breenFramedIsoMirror X Y Z).hom ▷ a_{Z,Y,X}) ; (…) ◁ ε_{Z,Y,X}` — the mirror chain's Yang–Baxter cell is the lower one conjugated by
   the frame `a_{X,Y,Z}`, `a_{Z,Y,X}`.
3. (The S-frames.) Unfold `breenFramedIsoMirror X Y Z`; against the outer `hexSVar₁`s of `braidNatFstViaBreenR`:
   (S-front, `hexSVar₁_hom_hexSVarFirst_inv`) `hexSVar₁ Y X Z ; (hexSVarFirst Y X Z)⁻¹ ▷ a_{Z,Y,X} = b_{Y⊗X,Z} ◁ ε_{Z,Y,X}⁻¹` up to associators
   (definition of `hexSVar₁` as `varSrcLast ε_{Z,Y,X}.symm (hexSVarFirst Y X Z)` and `Iso.hom_inv_id`);
   (S-back, `hexSVarLast_hom_hexSVar₁_inv`) `a_{X,Y,Z} ◁ hexSVarLast X Y Z ; (hexSVar₁ X Y Z)⁻¹ = η_{X,Y,Z}⁻¹ ▷ b_{X⊗Y,Z}` up to associators: unfold
   `hexSVarLast = varSrcLast ε_{Z,X,Y}.symm (α ≪≫ hexS X Y Z)`, `hexSVar₁ = varSrcLast ε_{Z,X,Y}.symm (varSrcFirst η_{X,Y,Z}.symm (hexS X Y Z))`;
   `hexS ; hexS⁻¹` cancels at once and the insertion `ε_{Z,X,Y}⁻¹` cancels against the removal `ε_{Z,X,Y}` after one `whisker_exchange` with
   `η_{X,Y,Z}⁻¹` — no triangle.
4. (The slide.) What is left is `a_{X,Y,Z} ◁ a•_{X,Y,Z} ◁ ((braidNat (b_{X,Y}) (𝟙 Z)).hom ▷ a•_{Z,Y,X}) ▷ a_{Z,Y,X}` between the insertions
   `η_{X,Y,Z}` (front), `ε_{Z,Y,X}⁻¹` (back) and the removals `η_{X,Y,Z}⁻¹`, `ε_{Z,Y,X}`: the conjugation lemmas `whiskerLeft_conj_counit_eq`
   (`ThreeBlockCells/SlotMateKit2`, with the counit-shaped iso `η_{X,Y,Z}.symm`) and `whiskerRight_conj_unit_eq` (Region6fT20a, with the unit-shaped iso
   `ε_{Z,Y,X}.symm`) read backwards give `(braidNat (b_{X,Y}) (𝟙 Z)).hom`; `Iso.ext` concludes.
Every step is `whisker_exchange`, `Iso.hom_inv_id`/`Iso.inv_hom_id`, the left triangle identity `assocUnit_assocCounit_left` (twice), and `bicategory`
for the associator glue; the only axiom of the braiding used is `breen X Y Z`, once. The five frame and conjugation lemmas above are private. -/
theorem braidNat_fst_eq_viaBreenR (X Y Z : B) :
    braidNat (braid X Y) (𝟙 Z) = braidNatFstViaBreenR X Y Z := by
  have ex1 := whisker_exchange (assocUnit X Y Z).hom ((braid X Y ⊗ₘ 𝟙 Z) ◁ (hexSVar₁ Y X Z).hom)
  have ex2 := whisker_exchange ((assoc X Y Z ◁ (hexSVarLast X Y Z).hom) ▷ (𝟙 Z ⊗ₘ braid X Y)) (assocCounit Z Y X).hom
  ext
  simp only [braidNatFstViaBreenR, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [breenFramedIsoMirrorR_inv_eq X Y Z]
  symm
  -- steps 2–3: the frames. What is left is the slide between the insertions `η_{X,Y,Z}`, `ε_{Z,Y,X}⁻¹` and the removals `ε_{Z,Y,X}`, `η_{X,Y,Z}⁻¹`
  trans (𝟙 _ ⊗≫ (assocUnit X Y Z).hom ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ⊗≫
      (assoc X Y Z ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁
        ((hexSVar₁ Y X Z).hom ⊗≫ (hexSVarFirst Y X Z).inv ▷ assoc Z Y X) ⊗≫
      (assoc X Y Z ≫ assocInv X Y Z) ◁ ((braidNat (braid X Y) (𝟙 Z)).hom ▷ (assocInv Z Y X ≫ assoc Z Y X)) ⊗≫
      (assoc X Y Z ≫ assocInv X Y Z ≫ braid (X ⊗ Y) Z ≫ (𝟙 Z ⊗ₘ braid X Y)) ◁ (assocCounit Z Y X).hom ⊗≫
      (assoc X Y Z ◁ (hexSVarLast X Y Z).hom ⊗≫ (hexSVar₁ X Y Z).inv) ▷ (𝟙 Z ⊗ₘ braid X Y) ⊗≫ 𝟙 _)
  · calc _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ ((braid X Y ⊗ₘ 𝟙 Z) ◁ (hexSVar₁ Y X Z).hom) ≫
              (assocUnit X Y Z).hom ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫
                (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X)) ⊗≫
            assoc X Y Z ◁ ((breenFramedIsoMirror X Y Z).hom ▷ assoc Z Y X) ⊗≫
            (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y)) ◁
              (assocCounit Z Y X).hom ⊗≫
            (hexSVar₁ X Y Z).inv ▷ (𝟙 Z ⊗ₘ braid X Y) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ ((assocUnit X Y Z).hom ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ≫
              (assoc X Y Z ≫ assocInv X Y Z) ◁ ((braid X Y ⊗ₘ 𝟙 Z) ◁ (hexSVar₁ Y X Z).hom)) ⊗≫
            assoc X Y Z ◁ ((breenFramedIsoMirror X Y Z).hom ▷ assoc Z Y X) ⊗≫
            (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y)) ◁
              (assocCounit Z Y X).hom ⊗≫
            (hexSVar₁ X Y Z).inv ▷ (𝟙 Z ⊗ₘ braid X Y) ⊗≫ 𝟙 _ := by
          rw [ex1]
      _ = 𝟙 _ ⊗≫ (assocUnit X Y Z).hom ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ⊗≫
            (assoc X Y Z ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁
              ((hexSVar₁ Y X Z).hom ⊗≫ (hexSVarFirst Y X Z).inv ▷ assoc Z Y X) ⊗≫
            (assoc X Y Z ≫ assocInv X Y Z) ◁ ((braidNat (braid X Y) (𝟙 Z)).hom ▷ (assocInv Z Y X ≫ assoc Z Y X)) ⊗≫
            (((assoc X Y Z ◁ (hexSVarLast X Y Z).hom) ▷ (𝟙 Z ⊗ₘ braid X Y)) ▷ (assocInv Z Y X ≫ assoc Z Y X) ≫
              ((assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y) ≫ (𝟙 Z ⊗ₘ braid X Y)) ◁
                (assocCounit Z Y X).hom) ⊗≫
            (hexSVar₁ X Y Z).inv ▷ (𝟙 Z ⊗ₘ braid X Y) ⊗≫ 𝟙 _ := by
          simp only [breenFramedIsoMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom]
          bicategory
      _ = 𝟙 _ ⊗≫ (assocUnit X Y Z).hom ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ⊗≫
            (assoc X Y Z ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁
              ((hexSVar₁ Y X Z).hom ⊗≫ (hexSVarFirst Y X Z).inv ▷ assoc Z Y X) ⊗≫
            (assoc X Y Z ≫ assocInv X Y Z) ◁ ((braidNat (braid X Y) (𝟙 Z)).hom ▷ (assocInv Z Y X ≫ assoc Z Y X)) ⊗≫
            (((assoc X Y Z ≫ assocInv X Y Z ≫ braid (X ⊗ Y) Z) ≫ (𝟙 Z ⊗ₘ braid X Y)) ◁ (assocCounit Z Y X).hom ≫
              ((assoc X Y Z ◁ (hexSVarLast X Y Z).hom) ▷ (𝟙 Z ⊗ₘ braid X Y)) ▷ 𝟙 _) ⊗≫
            (hexSVar₁ X Y Z).inv ▷ (𝟙 Z ⊗ₘ braid X Y) ⊗≫ 𝟙 _ := by
          rw [ex2]
      _ = _ := by
          bicategory
  -- step 4: S-front, S-back, and the slide by the two conjugation lemmas read backwards
  · rw [hexSVar₁_hom_hexSVarFirst_inv Y X Z, hexSVarLast_hom_hexSVar₁_inv X Y Z]
    conv_rhs => rw [whiskerLeft_conj_counit_eq (assocUnit X Y Z).symm (braidNat (braid X Y) (𝟙 Z)).hom,
      whiskerRight_conj_unit_eq (assocCounit Z Y X).symm (braidNat (braid X Y) (𝟙 Z)).hom]
    simp only [Iso.symm_hom, Iso.symm_inv]
    bicategory

end Breen

end BraidedMonoidalBicategory
end Cattrace
