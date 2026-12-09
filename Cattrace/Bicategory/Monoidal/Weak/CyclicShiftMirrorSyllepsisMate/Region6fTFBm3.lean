import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fTFBm2

/-!
# Region 6fTFBm3 of the MIRROR mate identity: brick FBΘᵐ, moves B₂, B

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18; generator `cs/fbt/fbtgen.py`). The moves are pinned `whisker_exchange`s of adjacent cells on disjoint letter segments, the two frame groups (SU2's FB-A at `(R', R, S', S)`; the FBΘ-0 generic on `(pentVar₃ S' R' S R)⁻¹`) and one cancellation; coherence between the steps by `bicategory`. Every term is rendered from a symbolic word/cell model.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]


/-- After move B₂: unit (1) carried left past frame cell (A). -/
def cyclicShiftMirrorThetaFBMid₅ (R R' S S' : B) :
    ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assoc S' R (R' ⊗ S)) ⟶
      (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) :=
  𝟙 ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assoc S' R (R' ⊗ S)) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R)) ◁ ((tensorLeftIso₃₃ S' (hexS R' S R)).inv ▷ (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R) ◁ ((tensorRightIso₃₃ (hexS R' S S') R).inv ▷ (assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ◁ ((pentVar₃ S' R' S R).inv ▷ ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        ((blockBraidFront R' S S' R) ◁ (((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ◁ (whiskerRightEquivUnit (assocCounit S' R' S).symm R).hom) ≫ (cyclicShiftFrontFrame R' R S' S).hom ▷ (((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ≫ ((assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)))) ▷ (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S)) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) ◁ (blockBraidHalfRBackTail R' R S' S).hom ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ◁ ((tensorRightIso₃₃ (hexS R' S S') R).hom ▷ ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R))) ⊗≫
        𝟙 (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R))

/-- Move 5 of brick FBΘᵐ — B₂: unit (1) carried left past frame cell (A). -/
theorem fbtMirror_mid₅ (R R' S S' : B) : cyclicShiftMirrorThetaFBMid₄ R R' S S' = cyclicShiftMirrorThetaFBMid₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaFBMid₄ cyclicShiftMirrorThetaFBMid₅
  calc _ = 𝟙 ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assoc S' R (R' ⊗ S)) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R)) ◁ ((tensorLeftIso₃₃ S' (hexS R' S R)).inv ▷ (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R) ◁ ((tensorRightIso₃₃ (hexS R' S S') R).inv ▷ (assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ◁ ((pentVar₃ S' R' S R).inv ▷ ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        ((cyclicShiftFrontFrame R' R S' S).hom ▷ (((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ≫ (𝟙 ((S' ⊗ (R' ⊗ S)) ⊗ R))) ≫ (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ◁ (((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ◁ (whiskerRightEquivUnit (assocCounit S' R' S).symm R).hom)) ▷ (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S)) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) ◁ (blockBraidHalfRBackTail R' R S' S).hom ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ◁ ((tensorRightIso₃₃ (hexS R' S S') R).hom ▷ ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R))) ⊗≫
        𝟙 (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) := by
        bicategory
    _ = _ := by
        rw [← whisker_exchange (cyclicShiftFrontFrame R' R S' S).hom (((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ◁ (whiskerRightEquivUnit (assocCounit S' R' S).symm R).hom)]

/-- After move B: `(pentVar₃ S' R' S R)⁻¹` followed by unit (1) is the middle frame cell `cyclicShiftMirrorThetaMidFrame` under the untouched `a•_{S',R',S} ⊗ R` (the FBΘ-0 generic). -/
def cyclicShiftMirrorThetaFBMid₆ (R R' S S' : B) :
    ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assoc S' R (R' ⊗ S)) ⟶
      (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) :=
  𝟙 ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assoc S' R (R' ⊗ S)) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R)) ◁ ((tensorLeftIso₃₃ S' (hexS R' S R)).inv ▷ (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R) ◁ ((tensorRightIso₃₃ (hexS R' S S') R).inv ▷ (assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ◁ (((assocInv S' R' S ⊗ₘ 𝟙 R) ◁ (cyclicShiftMirrorThetaMidFrame R R' S S').hom ≫ (α_ (assocInv S' R' S ⊗ₘ 𝟙 R) (assoc S' R' S ⊗ₘ 𝟙 R) (assoc S' (R' ⊗ S) R)).inv) ▷ ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        (cyclicShiftFrontFrame R' R S' S).hom ▷ ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S)) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) ◁ (blockBraidHalfRBackTail R' R S' S).hom ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ◁ ((tensorRightIso₃₃ (hexS R' S S') R).hom ▷ ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R))) ⊗≫
        𝟙 (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R))

/-- Move 6 of brick FBΘᵐ — B: `(pentVar₃ S' R' S R)⁻¹` followed by unit (1) is the middle frame cell `cyclicShiftMirrorThetaMidFrame` under the untouched `a•_{S',R',S} ⊗ R` (the FBΘ-0 generic). -/
theorem fbtMirror_mid₆ (R R' S S' : B) : cyclicShiftMirrorThetaFBMid₅ R R' S S' = cyclicShiftMirrorThetaFBMid₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaFBMid₅ cyclicShiftMirrorThetaFBMid₆
  calc _ = 𝟙 ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assoc S' R (R' ⊗ S)) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R)) ◁ ((tensorLeftIso₃₃ S' (hexS R' S R)).inv ▷ (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R) ◁ ((tensorRightIso₃₃ (hexS R' S S') R).inv ▷ (assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ◁ (((pentVar₃ S' R' S R).inv ≫ (λ_ (assoc S' (R' ⊗ S) R)).inv ≫ (whiskerRightEquivUnit (assocCounit S' R' S).symm R).hom ▷ assoc S' (R' ⊗ S) R) ▷ ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        (cyclicShiftFrontFrame R' R S' S).hom ▷ ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S)) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) ◁ (blockBraidHalfRBackTail R' R S' S).hom ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ◁ ((tensorRightIso₃₃ (hexS R' S S') R).hom ▷ ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R))) ⊗≫
        𝟙 (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) := by
        bicategory
    _ = _ := by
        rw [pentVar₃_unit_eq_thetaMidFrameMirror]

end BraidedMonoidalBicategory
end Cattrace
