import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideCells
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideAssocFree
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideBoundaryEA
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideBoundaryAO
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideAM4

/-!
# The slide identity of type A: a strand with open block passes `a_{P,Q,T}` (statement)

Region of the word-level tetrahedron brick of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-12-02; CS's `BRIEF_LA_20261202.md` §3
and ruling "cut by slide type"; proof: hand RB), generic in `X P Q T`. The letter slide `braidNat (𝟙 X) (assoc P Q T)` moves the CLOSED block
crossing of `X` across the associator; between the two generic openings of the block (`strandBlockOpenR` before, `strandBlockOpenL` after;
BrickStrandSlideCells) it is the slide cell `strandSlideAssoc X P Q T` (fourteen frame cells on the open words).

**Proof (words).** `(braidNat (𝟙 X) (assoc P Q T)).symm = slideAssocFree X P Q T` (`braidNat_assoc_symm_eq_free`, BrickSlideAssocFree): the slide is
BRK-A (`slideAssocHexR X P Q T`, the eleven faces of Stay's axiom (1,3), `slideAssoc_framed_eq`) between the two counit insertions
`assocCounit X (P ⊗ Q) T`, `whiskerRightEquivCounit (assocCounit X P Q) T` in front and the two unit insertions `assocUnit P (Q ⊗ T) X`,
`whiskerLeftEquivUnit P (assocUnit Q T X)` behind (SU2's flat form: `slideAssocNF`, Region6f4b1; `ENGINE_CELLS.md`, type A: four unit insertions,
the faces 11⁻¹ … 1⁻¹, four unit removals). Four of the eleven faces are hexagons: `hexR X P (Q ⊗ T)` (face 10) and `tensorLeftIso₃₃ P (hexR X Q T)`
(face 7) open `b_{X,P⊗(Q⊗T)}`; `tensorRightIso₃₃ (hexR X P Q) T` (face 5) and `hexR X (P ⊗ Q) T` (face 2) close `b_{X,(P⊗Q)⊗T}`.
`strandBlockOpenR X P Q T` is `hexRVar₁ X P (Q ⊗ T)` — the hexagon `hexR X P (Q ⊗ T)` between `assocCounit X P (Q ⊗ T)` and `assocUnit P (Q ⊗ T) X` —
then `hexRVar₁TensorLeft P X Q T` — `tensorLeftIso₃₃ P (hexR X Q T)` between `whiskerLeftEquivCounit P (assocCounit X Q T)` and
`whiskerLeftEquivUnit P (assocUnit Q T X)`; `strandBlockOpenL X P Q T` is `hexR X (P ⊗ Q) T` between `assocCounit X (P ⊗ Q) T` and
`assocUnit (P ⊗ Q) T X`, then `tensorRightIso₃₃ (hexR X P Q) T` between `whiskerRightEquivCounit (assocCounit X P Q) T` and
`whiskerRightEquivUnit (assocUnit P Q X) T`. So in `(X ⊗ a) ◁ (strandBlockOpenR X P Q T)⁻¹ ≫ braidNat (𝟙 X) (assoc P Q T) ≫
strandBlockOpenL X P Q T ▷ (a ⊗ X)` the closing `(strandBlockOpenR …)⁻¹` meets the faces 10 and 7 of the slide with inverse hexagons, and the faces
5 and 2 meet the hexagons of `strandBlockOpenL …`: the four hexagon pairs cancel after the unit frames around them are re-mated (the slide's two
unit insertions `assocUnit P (Q ⊗ T) X`, `whiskerLeftEquivUnit P (assocUnit Q T X)` are the closing's own unit removals inverted and cancel; the
slide's two counit removals at its end cancel the opening's two counit insertions; the other eight unit and counit cells — the counits
`assocCounit X P (Q ⊗ T)`, `whiskerLeftEquivCounit P (assocCounit X Q T)` of the closing, the slide's two counit insertions in front and its two
unit removals behind, the units `assocUnit (P ⊗ Q) T X`, `whiskerRightEquivUnit (assocUnit P Q X) T` of the opening — stay and re-mate the
pentagonators). What remains is the seven non-hexagon faces —
`pentagonator X P Q T`⁻¹ (face 11), `assocNat (b_{X,P}) (𝟙 Q) (𝟙 T)` with `tensorIdRight` (face 9), `pentagonator P X Q T` (face 8),
`assocNat (𝟙 P) (b_{X,Q}) (𝟙 T)` (face 6), `pentagonator P Q X T`⁻¹ (face 4), `assocNat (𝟙 P) (𝟙 Q) (b_{X,T})` with `tensorIdLeft` (face 3),
`pentagonator P Q T X` (face 1), each inverted (the slide is read from `X ⊗ a` to `a ⊗ X`) — between the surviving unit/counit cells; with the
definitions of the pentagon variations (`pentRev` = the full mate of `pentagonator`, `pentVar₁`, `pentVar₂` = its variations along
`a ⊗ T ⊣ a• ⊗ T`, `P ⊗ a ⊣ P ⊗ a•`, `a ⊣ a•`; the mates `pentagonator_inv_unit_eq`, `pentagonator_whiskerRightUnit_eq` of Region6f4b5k,
`pentagonator_inv_whiskerRightUnitInv_eq` of BrickSlideBoundaryRAiK) these are the fourteen cells of `strandSlideAssoc`: the head
`(assocCounit (X ⊗ P) Q T)⁻¹`, `(pentRev X P Q T)⁻¹`, `(whiskerLeftEquivUnit X (assocUnit P Q T))⁻¹` (face 11 re-mated: RB's boundary E|A of 6f5a is
this head half), the `a`-square of `b_{X,P}`, `pentVar₂ P X Q T` with `(assocUnit (P ⊗ X) Q T)⁻¹` (face 8), the `a`-square of `b_{X,Q}`,
`(assocCounit P Q (X ⊗ T))⁻¹` with `(pentVar₁ P Q X T)⁻¹` (face 4), the `a`-square of `b_{X,T}`, `pentVar₂ P Q T X` with
`(assocUnit P (Q ⊗ T) X)⁻¹` (face 1). If the reduction leaves another unit/counit placement than the one written in `strandSlideAssoc`, the cell
list is corrected (re-land of BrickStrandSlideCells with BrickTetrahedronWordF/G) — say so to the lead; do not prove a different statement.
Binder `[BraidedMonoidalBicategoryWeak B]` (that of BRK-A and of the openings). Mirror (BB): the mirror identity.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- The right side of `strandSlideAssoc_eq` is the composite of the two boundary bricks: the closing `(strandBlockOpenR X P Q T)⁻¹` and the head
of the BRK-A slide `slideAssocNF X P Q T` (its unit insertions and faces 11–6) are the cells of `slideBoundaryEA X P Q T`, the tail of the slide
(faces 5–1 and the unit removals) and the opening `strandBlockOpenL X P Q T` those of `slideBoundaryAO X P Q T`, cell for cell
(`braidNat_assoc_eq_NF`, then coherence). -/
theorem strandSlideAssoc_boundaries (X P Q T : B) :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 X ⊗ₘ assoc P Q T) (strandBlockOpenR X P Q T).symm ≪⊗≫ braidNat (𝟙 X) (assoc P Q T) ≪⊗≫
        whiskerRightIso (strandBlockOpenL X P Q T) (assoc P Q T ⊗ₘ 𝟙 X) ≪⊗≫ Iso.refl _ :
      (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X ≅
        assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) =
      slideBoundaryEA X P Q T ≪≫ slideBoundaryAO X P Q T := by
  rw [braidNat_assoc_eq_NF]
  unfold slideAssocNF slideAssocBlocks strandBlockOpenR strandBlockOpenL slideBoundaryEA slideBoundaryAO
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

/-- **Type A.** The slide cell across `a_{P,Q,T}` is the letter slide `braidNat (𝟙 X) (assoc P Q T)` between the openings of `b_{X,P⊗(Q⊗T)}` and
`b_{X,(P⊗Q)⊗T}`. Proof in the module docstring. -/
theorem strandSlideAssoc_eq (X P Q T : B) :
    strandSlideAssoc X P Q T =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 X ⊗ₘ assoc P Q T) (strandBlockOpenR X P Q T).symm ≪⊗≫ braidNat (𝟙 X) (assoc P Q T) ≪⊗≫
        whiskerRightIso (strandBlockOpenL X P Q T) (assoc P Q T ⊗ₘ 𝟙 X) ≪⊗≫ Iso.refl _ := by
  refine Eq.trans ?_ (strandSlideAssoc_boundaries X P Q T).symm
  rw [slideBoundaryEA_eq_NF, slideBoundaryAO_eq_NF]
  unfold strandSlideAssoc slideBoundaryEANF slideBoundaryAONF
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv,
    Category.assoc]
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T)) ◁ ((assocCounit (X ⊗ P) Q T).inv ▷ ((braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T)) ◁ ((pentRev X P Q T).inv ▷ (assoc (X ⊗ P) Q T ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (whiskerLeftEquivUnit X (assocUnit P Q T)).inv ▷ (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((tensorIdRight (braid X P) Q T).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid X P) (𝟙 Q) (𝟙 T)).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ X) Q T) ◁ ((pentVar₂ P X Q T).hom ▷ ((𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T)) ◁ ((assocUnit (P ⊗ X) Q T).inv ▷ ((assoc P X Q ⊗ₘ 𝟙 T) ≫ assoc P (X ⊗ Q) T ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T)) ◁ ((assocCounit P Q (X ⊗ T)).inv ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T)) ◁ ((pentVar₁ P Q X T).inv ▷ (assoc P Q (X ⊗ T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid X T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((tensorIdLeft P Q (braid X T)).hom ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((pentVar₂ P Q T X).hom ▷ (assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ◁ ((assocUnit P (Q ⊗ T) X).inv) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocCounit X (P ⊗ Q) T).inv ▷ ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ (assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((varSrcLast (assocUnit X P (Q ⊗ T)) (pentagonator X P Q T).symm).inv ▷ ((braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((tensorIdRight (braid X P) Q T).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid X P) (𝟙 Q) (𝟙 T)).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T)) ◁ ((varSrcLast (whiskerLeftEquivUnit P (assocUnit X Q T)) ((α_ (assoc P X Q ⊗ₘ 𝟙 T) (assoc P (X ⊗ Q) T) (𝟙 P ⊗ₘ assoc X Q T)) ≪≫ pentagonator P X Q T)).inv ▷ ((𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T)) ◁ ((varSrcFirst (whiskerRightEquivCounit (assocCounit P Q X) T) (pentagonator P Q X T)).hom ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid X T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((tensorIdLeft P Q (braid X T)).hom ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ (((varSrcFirst (assocCounit (P ⊗ Q) T X) (pentagonator P Q T X).symm)).hom ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X) ◁ ((whiskerLeftEquivUnit P (assocUnit Q T X)).inv ▷ (assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ◁ ((assocUnit P (Q ⊗ T) X).inv) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) := (strandSlideAssoc_moves₁ X P Q T).trans ((strandSlideAssoc_moves₂ X P Q T).trans ((strandSlideAssoc_moves₃ X P Q T).trans ((strandSlideAssoc_moves₄ X P Q T))))
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
