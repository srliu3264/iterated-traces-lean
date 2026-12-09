import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5a

/-!
# Region 6e, brick (B4): the Θ-side opening of `g'` is node F's first stage in the left-block-first order

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.4.1 (B4)). In `Θ₃` (Region6d) the
block braiding `g' = b_{W,V}` (`W = R' ⊗ R`, `V = S' ⊗ S`) is opened by R4' = `cyclicShiftHexR4 S S' R R'` (the hexagon `S_{R',R,V}` varied by (V1)
along `a•_{R',R,V}` and (V3) along `a•_{V,R',R}`: `g' ≅ a_{R',R,V} ⊙ hexSTgt R' R V ⊙ a_{V,R',R}`), while node F
(`Cattrace.Bicategory.Monoidal.Weak.BlockBraidingTwoOpenings`) opens the FRAMED `g'` by `blockBraidFramedToHalfL R' R S' S` (the same hexagon
`S_{R',R,S'⊗S}` on `blockBraidFramed R' R S' S`), reached from `g'` by `blockBraidFramedIso R' R S' S` (six unit insertions, Region5a). The two
agree once the four unit pairs of the frame that `cyclicShiftHexR4` does not carry are inserted after it:

* `cyclicShiftHexR4_eq_blockBraidFramedToHalfL`: `cyclicShiftHexR4 S S' R R'`, then the insertions `(R' ⊗ ε_{R,S',S})⁻¹`, `ε⁻¹_{R',R⊗S',S}` after
  `a_{R',R,V}` and `(η_{S',S,R'} ⊗ R)`, `η_{S',S⊗R',R}` before `a_{V,R',R}`, equals `blockBraidFramedIso R' R S' S ≪≫ Front ◁ blockBraidFramedToHalfL R' R S' S ▷ Back`
  as isomorphisms `g' ≅ Front ⊙ blockBraidHalfL R' R S' S ⊙ Back`. Units only (no pentagonator: `framedToHalfL` is the hexagon alone); the proof is
  three pinned interchanges (the unit `η_{R',R,V}` past the counit `ε_{V,R',R}`; the hexagon past the two inner pairs on each side) and `bicategory`.

Mirror dictionary for BB: as in Region6d; `hexS ↔ hexR`, `assocUnit ↔ assocCounit`, left ↔ right whiskering, `blockBraidFramedToHalfL ↔ …ToHalfR` is NOT
part of the mirror (F's two openings are exchanged by the mirror, see Region5a's docstring).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- **(B4)** The Θ-side opening of `g' = b_{W,V}` by `cyclicShiftHexR4 S S' R R'`, completed by the four unit pairs of node F's frame, is
`blockBraidFramedIso R' R S' S ≪≫ Front ◁ blockBraidFramedToHalfL R' R S' S ▷ Back`. -/
theorem cyclicShiftHexR4_eq_blockBraidFramedToHalfL (R R' S S' : B) :
    cyclicShiftHexR4 S S' R R' ≪⊗≫
      whiskerLeftIso (assoc R' R (S' ⊗ S))
        (whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit R S' S)).symm
          (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
      whiskerLeftIso (assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S))
        (whiskerRightIso (assocCounit R' (R ⊗ S') S).symm
          ((𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
      whiskerLeftIso (blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S))
        (whiskerRightIso (whiskerRightEquivCounit (assocUnit S' S R').symm R).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
      whiskerLeftIso (blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫
          (assoc S' S R' ⊗ₘ 𝟙 R))
        (whiskerRightIso (assocUnit S' (S ⊗ R') R) ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
      Iso.refl (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S) =
    blockBraidFramedIso R' R S' S ≪≫
      whiskerLeftIso (blockBraidFront R' R S' S)
        (whiskerRightIso (blockBraidFramedToHalfL R' R S' S) (blockBraidBack R' R S' S)) := by
  ext
  simp only [cyclicShiftHexR4, varSrcLast, varSrcFirst, blockBraidFramedIso, blockBraidFramedToHalfL, bicategoricalIsoComp,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv]
  calc _ = 𝟙 (braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
          ((𝟙 ((R' ⊗ R) ⊗ (S' ⊗ S)) ≫ braid (R' ⊗ R) (S' ⊗ S)) ◁ (assocCounit (S' ⊗ S) R' R).inv ≫
            ((assocUnit R' R (S' ⊗ S)).hom ▷ braid (R' ⊗ R) (S' ⊗ S)) ▷
              (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ⊗≫
          assoc R' R (S' ⊗ S) ◁ ((hexS R' R (S' ⊗ S)).hom ▷ assoc (S' ⊗ S) R' R) ⊗≫
          assoc R' R (S' ⊗ S) ◁
            (((whiskerLeftEquivCounit R' (assocCounit R S' S)).inv ⊗≫
              (𝟙 R' ⊗ₘ assocInv R S' S) ◁ ((assocCounit R' (R ⊗ S') S).inv ▷ (𝟙 R' ⊗ₘ assoc R S' S))) ▷
              (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
          (assoc R' R (S' ⊗ S) ≫
              ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ (assocInv R' (R ⊗ S') S ≫ assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S)) ≫
              hexSTgt R' R (S' ⊗ S)) ◁
            (((whiskerRightEquivCounit (assocUnit S' S R').symm R).inv ⊗≫
              (assoc S' S R' ⊗ₘ 𝟙 R) ◁ ((assocUnit S' (S ⊗ R') R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R))) ▷
              assoc (S' ⊗ S) R' R) ⊗≫
          𝟙 (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S) := by
        bicategory
    -- the unit of `a_{R',R,V}` passes the counit of `a_{V,R',R}`
    _ = 𝟙 (braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
          (((assocUnit R' R (S' ⊗ S)).hom ▷ braid (R' ⊗ R) (S' ⊗ S)) ▷ 𝟙 ((S' ⊗ S) ⊗ (R' ⊗ R)) ≫
            ((assoc R' R (S' ⊗ S) ≫ assocInv R' R (S' ⊗ S)) ≫ braid (R' ⊗ R) (S' ⊗ S)) ◁
              (assocCounit (S' ⊗ S) R' R).inv) ⊗≫
          assoc R' R (S' ⊗ S) ◁ ((hexS R' R (S' ⊗ S)).hom ▷ assoc (S' ⊗ S) R' R) ⊗≫
          assoc R' R (S' ⊗ S) ◁
            (((whiskerLeftEquivCounit R' (assocCounit R S' S)).inv ⊗≫
              (𝟙 R' ⊗ₘ assocInv R S' S) ◁ ((assocCounit R' (R ⊗ S') S).inv ▷ (𝟙 R' ⊗ₘ assoc R S' S))) ▷
              (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
          (assoc R' R (S' ⊗ S) ≫
              ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ (assocInv R' (R ⊗ S') S ≫ assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S)) ≫
              hexSTgt R' R (S' ⊗ S)) ◁
            (((whiskerRightEquivCounit (assocUnit S' S R').symm R).inv ⊗≫
              (assoc S' S R' ⊗ₘ 𝟙 R) ◁ ((assocUnit S' (S ⊗ R') R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R))) ▷
              assoc (S' ⊗ S) R' R) ⊗≫
          𝟙 (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S) := by
        rw [whisker_exchange ((assocUnit R' R (S' ⊗ S)).hom ▷ braid (R' ⊗ R) (S' ⊗ S)) (assocCounit (S' ⊗ S) R' R).inv]
    -- the hexagon passes the two inner pairs on the left
    _ = 𝟙 (braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
          (assocUnit R' R (S' ⊗ S)).hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫
          ((assoc R' R (S' ⊗ S) ≫ assocInv R' R (S' ⊗ S)) ≫ braid (R' ⊗ R) (S' ⊗ S)) ◁ (assocCounit (S' ⊗ S) R' R).inv ⊗≫
          assoc R' R (S' ⊗ S) ◁
            (𝟙 (R' ⊗ (R ⊗ (S' ⊗ S))) ◁ ((hexS R' R (S' ⊗ S)).hom ▷ assoc (S' ⊗ S) R' R) ≫
              ((whiskerLeftEquivCounit R' (assocCounit R S' S)).inv ⊗≫
                (𝟙 R' ⊗ₘ assocInv R S' S) ◁ ((assocCounit R' (R ⊗ S') S).inv ▷ (𝟙 R' ⊗ₘ assoc R S' S))) ▷
                (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
          (assoc R' R (S' ⊗ S) ≫
              ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ (assocInv R' (R ⊗ S') S ≫ assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S)) ≫
              hexSTgt R' R (S' ⊗ S)) ◁
            (((whiskerRightEquivCounit (assocUnit S' S R').symm R).inv ⊗≫
              (assoc S' S R' ⊗ₘ 𝟙 R) ◁ ((assocUnit S' (S ⊗ R') R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R))) ▷
              assoc (S' ⊗ S) R' R) ⊗≫
          𝟙 (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S) := by
        bicategory
    _ = 𝟙 (braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
          (assocUnit R' R (S' ⊗ S)).hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫
          ((assoc R' R (S' ⊗ S) ≫ assocInv R' R (S' ⊗ S)) ≫ braid (R' ⊗ R) (S' ⊗ S)) ◁ (assocCounit (S' ⊗ S) R' R).inv ⊗≫
          assoc R' R (S' ⊗ S) ◁
            (((whiskerLeftEquivCounit R' (assocCounit R S' S)).inv ⊗≫
                (𝟙 R' ⊗ₘ assocInv R S' S) ◁ ((assocCounit R' (R ⊗ S') S).inv ▷ (𝟙 R' ⊗ₘ assoc R S' S))) ▷
                ((assocInv R' R (S' ⊗ S) ≫ braid (R' ⊗ R) (S' ⊗ S) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ≫
              ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ (assocInv R' (R ⊗ S') S ≫ assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S)) ◁
                ((hexS R' R (S' ⊗ S)).hom ▷ assoc (S' ⊗ S) R' R)) ⊗≫
          (assoc R' R (S' ⊗ S) ≫
              ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ (assocInv R' (R ⊗ S') S ≫ assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S)) ≫
              hexSTgt R' R (S' ⊗ S)) ◁
            (((whiskerRightEquivCounit (assocUnit S' S R').symm R).inv ⊗≫
              (assoc S' S R' ⊗ₘ 𝟙 R) ◁ ((assocUnit S' (S ⊗ R') R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R))) ▷
              assoc (S' ⊗ S) R' R) ⊗≫
          𝟙 (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S) := by
        rw [whisker_exchange
          ((whiskerLeftEquivCounit R' (assocCounit R S' S)).inv ⊗≫
            (𝟙 R' ⊗ₘ assocInv R S' S) ◁ ((assocCounit R' (R ⊗ S') S).inv ▷ (𝟙 R' ⊗ₘ assoc R S' S)))
          ((hexS R' R (S' ⊗ S)).hom ▷ assoc (S' ⊗ S) R' R)]
    -- the counit of `a_{V,R',R}` passes the two inner pairs on the left
    _ = 𝟙 (braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
          (assocUnit R' R (S' ⊗ S)).hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫
          ((assoc R' R (S' ⊗ S) ≫ (𝟙 (R' ⊗ (R ⊗ (S' ⊗ S))) ≫ (assocInv R' R (S' ⊗ S) ≫ braid (R' ⊗ R) (S' ⊗ S)))) ◁
              (assocCounit (S' ⊗ S) R' R).inv ≫
            (assoc R' R (S' ⊗ S) ◁ (((whiskerLeftEquivCounit R' (assocCounit R S' S)).inv ⊗≫
                (𝟙 R' ⊗ₘ assocInv R S' S) ◁ ((assocCounit R' (R ⊗ S') S).inv ▷ (𝟙 R' ⊗ₘ assoc R S' S))) ▷ (assocInv R' R (S' ⊗ S) ≫ braid (R' ⊗ R) (S' ⊗ S)))) ▷
              (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ⊗≫
          (assoc R' R (S' ⊗ S) ≫
              ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ (assocInv R' (R ⊗ S') S ≫ assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S))) ◁
            ((hexS R' R (S' ⊗ S)).hom ▷ assoc (S' ⊗ S) R' R) ⊗≫
          (assoc R' R (S' ⊗ S) ≫
              ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ (assocInv R' (R ⊗ S') S ≫ assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S)) ≫
              hexSTgt R' R (S' ⊗ S)) ◁
            (((whiskerRightEquivCounit (assocUnit S' S R').symm R).inv ⊗≫
              (assoc S' S R' ⊗ₘ 𝟙 R) ◁ ((assocUnit S' (S ⊗ R') R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R))) ▷
              assoc (S' ⊗ S) R' R) ⊗≫
          𝟙 (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S) := by
        bicategory
    _ = 𝟙 (braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
          (assocUnit R' R (S' ⊗ S)).hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫
          ((assoc R' R (S' ⊗ S) ◁ (((whiskerLeftEquivCounit R' (assocCounit R S' S)).inv ⊗≫
                (𝟙 R' ⊗ₘ assocInv R S' S) ◁ ((assocCounit R' (R ⊗ S') S).inv ▷ (𝟙 R' ⊗ₘ assoc R S' S))) ▷ (assocInv R' R (S' ⊗ S) ≫ braid (R' ⊗ R) (S' ⊗ S)))) ▷
              𝟙 ((S' ⊗ S) ⊗ (R' ⊗ R)) ≫
            (assoc R' R (S' ⊗ S) ≫
                (((𝟙 R' ⊗ₘ assocInv R S' S) ≫ (assocInv R' (R ⊗ S') S ≫ assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S)) ≫
                  (assocInv R' R (S' ⊗ S) ≫ braid (R' ⊗ R) (S' ⊗ S)))) ◁ (assocCounit (S' ⊗ S) R' R).inv) ⊗≫
          (assoc R' R (S' ⊗ S) ≫
              ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ (assocInv R' (R ⊗ S') S ≫ assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S))) ◁
            ((hexS R' R (S' ⊗ S)).hom ▷ assoc (S' ⊗ S) R' R) ⊗≫
          (assoc R' R (S' ⊗ S) ≫
              ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ (assocInv R' (R ⊗ S') S ≫ assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S)) ≫
              hexSTgt R' R (S' ⊗ S)) ◁
            (((whiskerRightEquivCounit (assocUnit S' S R').symm R).inv ⊗≫
              (assoc S' S R' ⊗ₘ 𝟙 R) ◁ ((assocUnit S' (S ⊗ R') R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R))) ▷
              assoc (S' ⊗ S) R' R) ⊗≫
          𝟙 (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S) := by
        rw [whisker_exchange
          (assoc R' R (S' ⊗ S) ◁ (((whiskerLeftEquivCounit R' (assocCounit R S' S)).inv ⊗≫
                (𝟙 R' ⊗ₘ assocInv R S' S) ◁ ((assocCounit R' (R ⊗ S') S).inv ▷ (𝟙 R' ⊗ₘ assoc R S' S))) ▷ (assocInv R' R (S' ⊗ S) ≫ braid (R' ⊗ R) (S' ⊗ S))))
          (assocCounit (S' ⊗ S) R' R).inv]
    -- the hexagon passes the two inner pairs on the right
    _ = 𝟙 (braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
          (assocUnit R' R (S' ⊗ S)).hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫
          assoc R' R (S' ⊗ S) ◁
            (((whiskerLeftEquivCounit R' (assocCounit R S' S)).inv ⊗≫
              (𝟙 R' ⊗ₘ assocInv R S' S) ◁ ((assocCounit R' (R ⊗ S') S).inv ▷ (𝟙 R' ⊗ₘ assoc R S' S))) ▷
              (assocInv R' R (S' ⊗ S) ≫ braid (R' ⊗ R) (S' ⊗ S))) ⊗≫
          ((assoc R' R (S' ⊗ S) ≫
              ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ (assocInv R' (R ⊗ S') S ≫ assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S))) ≫
              assocInv R' R (S' ⊗ S) ≫ braid (R' ⊗ R) (S' ⊗ S)) ◁ (assocCounit (S' ⊗ S) R' R).inv ⊗≫
          (assoc R' R (S' ⊗ S) ≫
              ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ (assocInv R' (R ⊗ S') S ≫ assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S))) ◁
            ((hexS R' R (S' ⊗ S)).hom ▷ (𝟙 (((S' ⊗ S) ⊗ R') ⊗ R) ≫ assoc (S' ⊗ S) R' R) ≫
              hexSTgt R' R (S' ⊗ S) ◁
                (((whiskerRightEquivCounit (assocUnit S' S R').symm R).inv ⊗≫
                  (assoc S' S R' ⊗ₘ 𝟙 R) ◁ ((assocUnit S' (S ⊗ R') R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R))) ▷
                  assoc (S' ⊗ S) R' R)) ⊗≫
          𝟙 (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S) := by
        bicategory
    _ = 𝟙 (braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
          (assocUnit R' R (S' ⊗ S)).hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫
          assoc R' R (S' ⊗ S) ◁
            (((whiskerLeftEquivCounit R' (assocCounit R S' S)).inv ⊗≫
              (𝟙 R' ⊗ₘ assocInv R S' S) ◁ ((assocCounit R' (R ⊗ S') S).inv ▷ (𝟙 R' ⊗ₘ assoc R S' S))) ▷
              (assocInv R' R (S' ⊗ S) ≫ braid (R' ⊗ R) (S' ⊗ S))) ⊗≫
          ((assoc R' R (S' ⊗ S) ≫
              ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ (assocInv R' (R ⊗ S') S ≫ assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S))) ≫
              assocInv R' R (S' ⊗ S) ≫ braid (R' ⊗ R) (S' ⊗ S)) ◁ (assocCounit (S' ⊗ S) R' R).inv ⊗≫
          (assoc R' R (S' ⊗ S) ≫
              ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ (assocInv R' (R ⊗ S') S ≫ assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S))) ◁
            ((assocInv R' R (S' ⊗ S) ≫ braid (R' ⊗ R) (S' ⊗ S) ≫ assocInv (S' ⊗ S) R' R) ◁
                (((whiskerRightEquivCounit (assocUnit S' S R').symm R).inv ⊗≫
                  (assoc S' S R' ⊗ₘ 𝟙 R) ◁ ((assocUnit S' (S ⊗ R') R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R))) ▷
                  assoc (S' ⊗ S) R' R) ≫
              (hexS R' R (S' ⊗ S)).hom ▷
                (((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assoc S' (S ⊗ R') R ≫ assocInv S' (S ⊗ R') R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫
                  assoc (S' ⊗ S) R' R)) ⊗≫
          𝟙 (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S) := by
        rw [← whisker_exchange (hexS R' R (S' ⊗ S)).hom
          (((whiskerRightEquivCounit (assocUnit S' S R').symm R).inv ⊗≫
            (assoc S' S R' ⊗ₘ 𝟙 R) ◁ ((assocUnit S' (S ⊗ R') R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R))) ▷
            assoc (S' ⊗ S) R' R)]
    _ = _ := by
        bicategory

end BraidedMonoidalBicategory

end Cattrace
