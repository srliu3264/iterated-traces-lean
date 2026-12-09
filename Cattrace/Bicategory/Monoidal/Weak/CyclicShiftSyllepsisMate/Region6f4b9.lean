import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b9M5

/-!
# Region 6f₄b₉: the boundary c7 | Y₄ of `Λ_R`, in normal form

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-12-02; Stage 3 M-half (A), Region6f4b, normal form of `Λ_R`).
After the slide block of `Λ_R`, the last associator slide (`slideAssocNF S R S' R'`) closes with `(tensorRightIso₃₃ (hexR S R S') R')⁻¹` and
`(hexR S (R ⊗ S') R')⁻¹`; `Y₄` opens with `Φ₂`'s `hexR S (R ⊗ S') R'` and the kill's `tensorRightIso₃₃ (hexR S R S') R'`. The two hexagon pairs
and the counit pair of `a_{S,R⊗S',R'}` cancel after three mate rewrites of the unit frames (W-M2 as the landed window lemma `pentInv_unit_window` of Region6f4b₅b
at `S S' R' R`, W-M3 of Region6f4b₅k, the zigzag of Region6f4b₉k).
`cyclicShiftBnd7Y` is the boundary on the letters it acts on (sixteen cells: BRK-A's faces 5⁻¹…1⁻¹ and four unit removals, the four cells
of `cyclicShiftLambdaLCoreΦ₂L`, the first two cells of `cyclicShiftKillLRest` — its unit and its opening hexagon; the kill
`syllepsisHexSStrandsWR R S' S R'` and the closing unit follow the boundary); `cyclicShiftBnd7YNF` is its normal form (eight cells, in the
cell names of the move modules: `G0y c7f3b⁻¹ c7f3a⁻¹ F0y c7u4⁻¹ c7u3⁻¹ etaK4⁻¹ etaK3⁻¹`).
`cyclicShiftBnd7Y_hom_eq_NF` is the equation of 2-cells (19 moves, Region6f4b₉M1–M5), `cyclicShiftBnd7Y_eq_NF` the
equation of isomorphisms.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The boundary c7 | Y₄ on the letters it acts on: the tail of the last associator slide, `Φ₂`'s four cells, the unit and the opening hexagon of the kill's rest. -/
def cyclicShiftBnd7Y (R R' S S' : B) :
    (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≅
    ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R')) (whiskerRightIso ((tensorRightIso₃₃ (hexR S R S') R').symm) (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) (whiskerRightIso (((pentagonator R S' S R').symm).symm) ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') (whiskerRightIso ((assocNat (𝟙 R) (𝟙 S') (braid S R')).symm) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') (whiskerRightIso (((tensorIdLeft R S' (braid S R')).symm).symm) (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) (whiskerRightIso ((hexR S (R ⊗ S') R').symm) (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) (whiskerRightIso ((pentagonator R S' R' S).symm) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit S' R' S)).symm) (assocInv R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ((assocUnit R (S' ⊗ R') S).symm) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') (whiskerRightIso (((whiskerRightEquivCounit (assocCounit S R S') R').symm).symm) (assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') (whiskerRightIso (((assocCounit S (R ⊗ S') R').symm).symm) (braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) (whiskerRightIso (assocUnit (R ⊗ S') R' S) ((assoc R S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') (whiskerRightIso ((assocCounit S (R ⊗ S') R').symm) (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') (whiskerRightIso (hexR S (R ⊗ S') R') (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R')) (whiskerRightIso ((assocUnit S (R ⊗ S') R').symm) ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) (whiskerRightIso ((whiskerRightEquivCounit (assocUnit R S' S).symm R').symm) (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (tensorRightIso₃₃ (hexR S R S') R') ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

/-- The normal form of the boundary c7 | Y₄: eight cells, the two hexagon pairs and the counit pair cancelled. -/
def cyclicShiftBnd7YNF (R R' S S' : B) :
    (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≅
    ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R')) (whiskerRightIso (varSrcFirst (whiskerRightEquivCounit (assocCounit R S' S) R') (pentagonator R S' S R')) ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') (whiskerRightIso ((assocNat (𝟙 R) (𝟙 S') (braid S R')).symm) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') (whiskerRightIso (((tensorIdLeft R S' (braid S R')).symm).symm) (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R')) (whiskerRightIso (varSrcFirst (assocCounit (R ⊗ S') R' S) ((pentagonator R S' R' S).symm)) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit S' R' S)).symm) (assocInv R (S' ⊗ R') S)) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ((assocUnit R (S' ⊗ R') S).symm) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R')) (whiskerRightIso ((assocUnit S (R ⊗ S') R').symm) ((assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso ((whiskerRightEquivUnit (assocUnit S R S') R').symm) (((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

/-- **Boundary c7 | Y₄.** The tail of the last associator slide followed by `Φ₂` and the kill's rest equals its normal form. At the level of 2-cells, both sides as `⊗≫` blocks on the bare window: the form a word cites by a literal `rw` after
one coherence step that frames the window by the word's remaining letters. -/
theorem cyclicShiftBnd7Y_hom_eq_NF (R R' S S' : B) :
    𝟙 ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R')) ◁ ((tensorRightIso₃₃ (hexR S R S') R').inv ▷ (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((pentagonator R S' S R').hom ▷ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((assocNat (𝟙 R) (𝟙 S') (braid S R')).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((tensorIdLeft R S' (braid S R')).hom ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((hexR S (R ⊗ S') R').inv ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) ◁ ((pentagonator R S' R' S).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ◁ ((whiskerLeftEquivUnit R (assocUnit S' R' S)).inv ▷ (assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((assocUnit R (S' ⊗ R') S).inv) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ ((whiskerRightEquivCounit (assocCounit S R S') R').hom ▷ (assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ◁ ((assocCounit S (R ⊗ S') R').hom ▷ (braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) ◁ ((assocUnit (R ⊗ S') R' S).hom ▷ ((assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ◁ ((assocCounit S (R ⊗ S') R').inv ▷ (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ ((hexR S (R ⊗ S') R').hom ▷ (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((assocUnit S (R ⊗ S') R').inv ▷ ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((whiskerRightEquivCounit (assocUnit R S' S).symm R').inv ▷ (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        (tensorRightIso₃₃ (hexR S R S') R').hom ▷ ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) =
    𝟙 ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R')) ◁ ((varSrcFirst (whiskerRightEquivCounit (assocCounit R S' S) R') (pentagonator R S' S R')).hom ▷ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((assocNat (𝟙 R) (𝟙 S') (braid S R')).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((tensorIdLeft R S' (braid S R')).hom ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R')) ◁ ((varSrcFirst (assocCounit (R ⊗ S') R' S) ((pentagonator R S' R' S).symm)).hom ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ◁ ((whiskerLeftEquivUnit R (assocUnit S' R' S)).inv ▷ (assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((assocUnit R (S' ⊗ R') S).inv) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((assocUnit S (R ⊗ S') R').inv ▷ ((assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        (whiskerRightEquivUnit (assocUnit S R S') R').inv ▷ (((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) :=
  (cyclicShiftBnd7Y_moves₁ R R' S S').trans ((cyclicShiftBnd7Y_moves₂ R R' S S').trans ((cyclicShiftBnd7Y_moves₃ R R' S S').trans ((cyclicShiftBnd7Y_moves₄ R R' S S').trans ((cyclicShiftBnd7Y_moves₅ R R' S S').trans ((cyclicShiftBnd7Y_moves₆ R R' S S').trans ((cyclicShiftBnd7Y_moves₇ R R' S S').trans ((cyclicShiftBnd7Y_moves₈ R R' S S').trans ((cyclicShiftBnd7Y_moves₉ R R' S S').trans ((cyclicShiftBnd7Y_moves_10 R R' S S'))))))))))

set_option maxHeartbeats 1000000 in
/-- **Boundary c7 | Y₄.** The tail of the last associator slide followed by `Φ₂` and the kill's rest equals its normal form. -/
theorem cyclicShiftBnd7Y_eq_NF (R R' S S' : B) : cyclicShiftBnd7Y R R' S S' = cyclicShiftBnd7YNF R R' S S' := by
  unfold cyclicShiftBnd7Y cyclicShiftBnd7YNF
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  calc _ = 𝟙 ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R')) ◁ ((tensorRightIso₃₃ (hexR S R S') R').inv ▷ (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((pentagonator R S' S R').hom ▷ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((assocNat (𝟙 R) (𝟙 S') (braid S R')).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((tensorIdLeft R S' (braid S R')).hom ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((hexR S (R ⊗ S') R').inv ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) ◁ ((pentagonator R S' R' S).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ◁ ((whiskerLeftEquivUnit R (assocUnit S' R' S)).inv ▷ (assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((assocUnit R (S' ⊗ R') S).inv) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ ((whiskerRightEquivCounit (assocCounit S R S') R').hom ▷ (assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ◁ ((assocCounit S (R ⊗ S') R').hom ▷ (braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) ◁ ((assocUnit (R ⊗ S') R' S).hom ▷ ((assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ◁ ((assocCounit S (R ⊗ S') R').inv ▷ (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ ((hexR S (R ⊗ S') R').hom ▷ (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((assocUnit S (R ⊗ S') R').inv ▷ ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((whiskerRightEquivCounit (assocUnit R S' S).symm R').inv ▷ (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        (tensorRightIso₃₃ (hexR S R S') R').hom ▷ ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) := by bicategory
    _ = 𝟙 ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R')) ◁ ((varSrcFirst (whiskerRightEquivCounit (assocCounit R S' S) R') (pentagonator R S' S R')).hom ▷ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((assocNat (𝟙 R) (𝟙 S') (braid S R')).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((tensorIdLeft R S' (braid S R')).hom ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R')) ◁ ((varSrcFirst (assocCounit (R ⊗ S') R' S) ((pentagonator R S' R' S).symm)).hom ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ◁ ((whiskerLeftEquivUnit R (assocUnit S' R' S)).inv ▷ (assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((assocUnit R (S' ⊗ R') S).inv) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((assocUnit S (R ⊗ S') R').inv ▷ ((assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        (whiskerRightEquivUnit (assocUnit S R S') R').inv ▷ (((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) := cyclicShiftBnd7Y_hom_eq_NF R R' S S'
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
