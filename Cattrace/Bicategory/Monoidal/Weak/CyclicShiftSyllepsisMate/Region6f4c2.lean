import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4c1

/-!
# Region 6f₄c₂: the boundary c1 | c4, the first Yang–Baxter and the boundary c4 | c5 on their own letters

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU3, 2026-12-02; Stage 3 M-half (A), rewrite A3 (SQ)). No cell moves: the library
segments `slideBnd14NF S R S' R'`, `slideC4Yb S R S' R'`, `slideBnd45NF S R S' R'`, which are stated on the whole slide-block word, are re-cut into
segments on the letters their cells act on, so that the segment `cyclicShiftA1Far` (the frames of `F@1` and `F@1`) can be exchanged with them by
`whisker_exchange` at the level of segments (Region6f4d). Coherence only.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The boundary c1 | c4 in normal form up to the first unfusion cell `c2` (cells `G0`, `f3b⁻¹`, `f3a⁻¹`, `F0`, two unit inverses, `c2`), on its own letters. -/
def cyclicShiftA2Open (R R' S S' : B) :
    (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S S')) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≅
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ (assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S'))) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S S') ≫ assocInv (R' ⊗ R) S' S ≫ (assoc R' R S' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R S' R') ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) (whiskerRightIso (varSrcFirst (whiskerRightEquivCounit (assocCounit R' R S) S') (pentagonator R' R S S')) ((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S S')) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R S' R') ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S') (whiskerRightIso ((assocNat (𝟙 R') (𝟙 R) (braid S S')).symm) ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R S' R') ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S') (whiskerRightIso (((tensorIdLeft R' R (braid S S')).symm).symm) (assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R S' R') ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S S')) (whiskerRightIso (varSrcFirst (assocCounit (R' ⊗ R) S' S) ((pentagonator R' R S' S).symm)) ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R S' R') ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S S') ≫ assocInv (R' ⊗ R) S' S ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S) (whiskerRightIso ((whiskerLeftEquivUnit R' (assocUnit R S' S)).symm) (assocInv R' (R ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R S' R') ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S S') ≫ assocInv (R' ⊗ R) S' S ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) ((assocUnit R' (R ⊗ S') S).symm) ≪⊗≫
    whiskerRightIso ((tensorLeftComp S ((𝟙 R ⊗ₘ braid S' R')) (assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S'))).symm) (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S S') ≫ assocInv (R' ⊗ R) S' S ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

/-- The second unfusion cell `c3` and the `a•`-naturality `N0` of `b_{R,R'}` in front of the first Yang–Baxter, on their own letters. -/
def cyclicShiftA2Unfuse (R R' S S' : B) :
    (𝟙 S ⊗ₘ (assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S'))) ≫ assocInv S (R' ⊗ R) S' ≅
    (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((tensorLeftComp S (assocInv R R' S') ((braid R R' ⊗ₘ 𝟙 S'))).symm) (assocInv S (R' ⊗ R) S') ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R R' S')) (assocInvNat (𝟙 S) (braid R R') (𝟙 S')) ≪⊗≫
    Iso.refl _

/-- The boundary c4 | c5 in normal form (`slideBnd45NF S R S' R'`: the far move FM-L and its frames), on its own letters. -/
def cyclicShiftA2Frame (R R' S S' : B) :
    (assocInv R R' S ⊗ₘ 𝟙 S') ≫ ((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S S') ≫ assocInv (R' ⊗ R) S' S ≅
    assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R R') (𝟙 S) (𝟙 S')) ((𝟙 (R' ⊗ R) ⊗ₘ braid S S') ≫ assocInv (R' ⊗ R) S' S)) ≪⊗≫
    whiskerLeftIso ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') (whiskerRightIso (whiskerNatLeft (braid R R') (braidNat (𝟙 S) (𝟙 S'))) (assocInv (R' ⊗ R) S' S)) ≪⊗≫
    whiskerLeftIso ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (assocInvNat (braid R R') (𝟙 S') (𝟙 S)) ≪⊗≫
    whiskerLeftIso ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assocInv (R ⊗ R') S' S) (whiskerRightIso (whiskerRightEquivUnit (assocUnit R R' S') S) (((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (assocUnit R (R' ⊗ S') S) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (whiskerLeftEquivUnit R (assocUnit R' S' S)) (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (whiskerRightIso ((varSrcFirst (assocCounit (R ⊗ R') S' S) ((pentagonator R R' S' S).symm)).symm) ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') (whiskerRightIso ((tensorIdLeft R R' (braid S S')).symm) (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') (whiskerRightIso (assocNat (𝟙 R) (𝟙 R') (braid S S')) ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso ((varSrcFirst (whiskerRightEquivCounit (assocCounit R R' S) S') (pentagonator R R' S S')).symm) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- Region A2 at the level of the named segments: `Bnd14NF ybS Bnd45NF` = `B14a B14b yb Bnd45t`. -/
theorem cyclicShiftA2_top (R R' S S' : B) :
    𝟙 ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S S')) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S) ⊗≫
            (slideBnd14NF S R S' R').hom ⊗≫
            (slideC4Yb S R S' R').hom ⊗≫
            (slideBnd45NF S R S' R').hom ⊗≫
            𝟙 ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) =
    𝟙 ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S S')) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S) ⊗≫
            ((𝟙 S ⊗ₘ assoc R S' R')) ◁ ((cyclicShiftA2Open R R' S S').hom) ⊗≫
            ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ◁ ((cyclicShiftA2Unfuse R R' S S').hom ▷ ((assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S S') ≫ assocInv (R' ⊗ R) S' S ≫ (assoc R' R S' ⊗ₘ 𝟙 S))) ⊗≫
            ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S') ◁ ((tensorRightIso₆₆ (breenFramedIsoMirror S R R').symm S').hom ▷ (assoc (R' ⊗ R) S S' ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S S') ≫ assocInv (R' ⊗ R) S' S ≫ (assoc R' R S' ⊗ₘ 𝟙 S))) ⊗≫
            ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S')) ◁ ((cyclicShiftA2Frame R R' S S').hom ▷ ((assoc R' R S' ⊗ₘ 𝟙 S))) ⊗≫
            𝟙 ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) := by
  simp only [slideBnd14NF, slideC4Yb, slideBnd45NF, cyclicShiftA2Open, cyclicShiftA2Unfuse, cyclicShiftA2Frame, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
