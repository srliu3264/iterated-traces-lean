import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fTFBm1

/-!
# Region 6fTFBm2 of the MIRROR mate identity: brick FBΘᵐ, moves A, B₁

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18; generator `cs/fbt/fbtgen.py`). The moves are pinned `whisker_exchange`s of adjacent cells on disjoint letter segments, the two frame groups (SU2's FB-A at `(R', R, S', S)`; the FBΘ-0 generic on `(pentVar₃ S' R' S R)⁻¹`) and one cancellation; coherence between the steps by `bicategory`. Every term is rendered from a symbolic word/cell model.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]


/-- After move A: B3ᵐ's head mate followed by unit (3) is SU2's frame cell (A) `cyclicShiftFrontFrame R' R S' S` whiskered by the untouched `a•_{R',S,S'} ⊗ R` (FB-A at the letters `(R', R, S', S)`). -/
def cyclicShiftMirrorThetaFBMid₃ (R R' S S' : B) :
    ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assoc S' R (R' ⊗ S)) ⟶
      (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) :=
  𝟙 ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assoc S' R (R' ⊗ S)) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R)) ◁ ((tensorLeftIso₃₃ S' (hexS R' S R)).inv ▷ (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R) ◁ ((tensorRightIso₃₃ (hexS R' S S') R).inv ▷ (assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ◁ ((pentVar₃ S' R' S R).inv ▷ ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        ((cyclicShiftFrontFrame R' R S' S).hom ▷ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (α_ (assocInv (R' ⊗ S) S' R) (assoc R' S S' ⊗ₘ 𝟙 R) (assocInv R' S S' ⊗ₘ 𝟙 R)).hom) ▷ ((braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S)) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) ◁ (blockBraidHalfRBackTail R' R S' S).hom ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ◁ ((whiskerRightEquivUnit (assocCounit S' R' S).symm R).hom ▷ (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R))) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ◁ ((tensorRightIso₃₃ (hexS R' S S') R).hom ▷ ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R))) ⊗≫
        𝟙 (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R))

/-- Move 3 of brick FBΘᵐ — A: B3ᵐ's head mate followed by unit (3) is SU2's frame cell (A) `cyclicShiftFrontFrame R' R S' S` whiskered by the untouched `a•_{R',S,S'} ⊗ R` (FB-A at the letters `(R', R, S', S)`). -/
theorem fbtMirror_mid₃ (R R' S S' : B) : cyclicShiftMirrorThetaFBMid₂ R R' S S' = cyclicShiftMirrorThetaFBMid₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaFBMid₂ cyclicShiftMirrorThetaFBMid₃
  calc _ = 𝟙 ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assoc S' R (R' ⊗ S)) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R)) ◁ ((tensorLeftIso₃₃ S' (hexS R' S R)).inv ▷ (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R) ◁ ((tensorRightIso₃₃ (hexS R' S S') R).inv ▷ (assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ◁ ((pentVar₃ S' R' S R).inv ▷ ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        ((blockBraidFrontHalfRHead R' R S' S).hom ≫ (ρ_ (assocInv (R' ⊗ S) S' R)).inv ≫ assocInv (R' ⊗ S) S' R ◁ (whiskerRightEquivUnit (assocUnit R' S S') R).hom) ▷ ((braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S)) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) ◁ (blockBraidHalfRBackTail R' R S' S).hom ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ◁ ((whiskerRightEquivUnit (assocCounit S' R' S).symm R).hom ▷ (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R))) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ◁ ((tensorRightIso₃₃ (hexS R' S S') R).hom ▷ ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R))) ⊗≫
        𝟙 (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) := by
        bicategory
    _ = _ := by
        rw [frontHalfRHead_unit_eq_frontFrame]

/-- After move B₁: unit (1) `(a•_{S',R',S} ⊙ a_{S',R',S}) ⊗ R` carried left past the tail mate. -/
def cyclicShiftMirrorThetaFBMid₄ (R R' S S' : B) :
    ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assoc S' R (R' ⊗ S)) ⟶
      (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) :=
  𝟙 ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assoc S' R (R' ⊗ S)) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R)) ◁ ((tensorLeftIso₃₃ S' (hexS R' S R)).inv ▷ (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R) ◁ ((tensorRightIso₃₃ (hexS R' S S') R).inv ▷ (assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ◁ ((pentVar₃ S' R' S R).inv ▷ ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        (cyclicShiftFrontFrame R' R S' S).hom ▷ ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S)) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ◁ ((whiskerRightEquivUnit (assocCounit S' R' S).symm R).hom ▷ ((assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) ≫ ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S))) ≫ ((assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ◁ ((assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) ◁ (blockBraidHalfRBackTail R' R S' S).hom)) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ◁ ((tensorRightIso₃₃ (hexS R' S S') R).hom ▷ ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R))) ⊗≫
        𝟙 (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R))

/-- Move 4 of brick FBΘᵐ — B₁: unit (1) `(a•_{S',R',S} ⊙ a_{S',R',S}) ⊗ R` carried left past the tail mate. -/
theorem fbtMirror_mid₄ (R R' S S' : B) : cyclicShiftMirrorThetaFBMid₃ R R' S S' = cyclicShiftMirrorThetaFBMid₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaFBMid₃ cyclicShiftMirrorThetaFBMid₄
  calc _ = 𝟙 ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assoc S' R (R' ⊗ S)) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R)) ◁ ((tensorLeftIso₃₃ S' (hexS R' S R)).inv ▷ (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R) ◁ ((tensorRightIso₃₃ (hexS R' S S') R).inv ▷ (assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ◁ ((pentVar₃ S' R' S R).inv ▷ ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S))) ⊗≫
        (cyclicShiftFrontFrame R' R S' S).hom ▷ ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S)) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ◁ ((𝟙 ((S' ⊗ (R' ⊗ S)) ⊗ R)) ◁ ((assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) ◁ (blockBraidHalfRBackTail R' R S' S).hom) ≫ (whiskerRightEquivUnit (assocCounit S' R' S).symm R).hom ▷ ((assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) ≫ (𝟙 (S' ⊗ (R ⊗ (R' ⊗ S)))))) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ◁ ((tensorRightIso₃₃ (hexS R' S S') R).hom ▷ ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R))) ⊗≫
        𝟙 (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) := by
        bicategory
    _ = _ := by
        rw [whisker_exchange (whiskerRightEquivUnit (assocCounit S' R' S).symm R).hom ((assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R)) ◁ (blockBraidHalfRBackTail R' R S' S).hom)]

end BraidedMonoidalBicategory
end Cattrace
