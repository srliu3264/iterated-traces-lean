import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3g

/-!
# Region 6f₃h of the MIRROR mate identity: the inventory of `Mᵐ₁₅` — Stage 3's input, as named blocks

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3h` (md5 34f1a9f2; generator `gen_region6f3ghg2_mirror.py`). Bookkeeping only:
`cyclicShiftMirrorMiddleM₁₅` (Region6f3gᵐ) regrouped into eight named blocks — the frames `Fᵐ₀` (PBᵐ), `Fᵐ_f'` (FBᵐ), `Fᵐ₅` (PB'ᵐ) and the brick GBᵐ (its LHS), and
the four strand-level blocks `Yᵐ₁`–`Yᵐ₄`, whose cells the mirror's Stage 3 compares with the canonical reductions. The crossing words at the vertices are CS's
mirrored (`X×Y ↦ Yᵐ×Xᵐ`, the slots exchanged); the frame letters are omitted. A plain transcription through the Stage-2 atoms.

The blocks and `pPartMirror₄_blocks` here; `middleFPMirror₂_blocks` in Region6f3h₂ᵐ and the regrouping `middleMMirror₁₅_blocks` in Region6f3h₃ᵐ (one `bicategory`
coherence per module, for compile time).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Fᵐ₀`: brick PBᵐ's frame on the P'ᵐ-block, in `Yᵐ_M`'s context (the mirror of CS's `cyclicShiftStage3F₀`). -/
def cyclicShiftMirrorStage3F₀ (R R' S S' : B) :=
  whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (cyclicShiftMirrorPBFrame R R' S S') (assocInv R R' (S ⊗ S'))))

/-- `Yᵐ₁`: `Aᵐ` (Region6f3f₂ᵐ) — the un-kill under `− ⊗ S'`, the closing `(tensorRightIso₃₃ (hexS R R' S) S')⁻¹`, the units (the mirror of CS's `cyclicShiftStage3Y₁`). -/
def cyclicShiftMirrorStage3Y₁ (R R' S S' : B) :=
  whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (whiskerLeftIso ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (cyclicShiftMirrorRCoreSuffixA R R' S S'))

/-- `Yᵐ₂`: `cyclicShiftMirrorPPartLeft` (Region6f3f₃ᵐ) — the merge and its units, then the letter slides of `S` across `hexRTgt S' R R' ⊗ S`'s letters and `a• ⊗ S` (the mirror of CS's `cyclicShiftStage3Y₂`). -/
def cyclicShiftMirrorStage3Y₂ (R R' S S' : B) :=
  whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (whiskerRightIso (cyclicShiftMirrorPPartLeft R R' S S') (((assocInv S R R' ⊗ₘ 𝟙 S') ≫ (((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S')) ≫ (assocInv R R' S ⊗ₘ 𝟙 S')) ≫ assoc (R ⊗ R') S S'))

/-- `GBᵐ`: brick GBᵐ's LHS (Region6f3f₄ᵐ) in `Yᵐ_M`'s context (the mirror of CS's `cyclicShiftStage3GB`; the frame `cyclicShiftMirrorGBFrame` replaces it in Region6f3g₂ᵐ). -/
def cyclicShiftMirrorStage3GB (R R' S S' : B) :=
  whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ braid ((S' ⊗ R) ⊗ R') S) (cyclicShiftMirrorGBLHS R R' S S')

/-- `Fᵐ_f'`: brick FBᵐ's frame on the f'ᵐ-block, in `Yᵐ_M`'s context (the mirror of CS's `cyclicShiftStage3Ff`). -/
def cyclicShiftMirrorStage3Ff (R R' S S' : B) :=
  whiskerRightIso (whiskerRightIso (cyclicShiftMirrorFPartFrame R R' S S') ((braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R')) ≫ assocInv S S' (R ⊗ R'))) (blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R')

/-- `Yᵐ₃`: slide_Zᵐ's letter slides (`cyclicShiftMirrorSlideZMid`, Region6f3d₁ᵐ) (the mirror of CS's `cyclicShiftStage3Y₃`). -/
def cyclicShiftMirrorStage3Y₃ (R R' S S' : B) :=
  whiskerRightIso (whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (cyclicShiftMirrorSlideZMid R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) (blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R')

/-- `Yᵐ₄`: `cyclicShiftMirrorPSideLeft` (Region6f3d₂ᵐ) — `Φᵐ₂`, `KillLRestᵐ`, `u2ᵐ`, `u1ᵐ`, L5ᵐ–L6ᵐ (the mirror of CS's `cyclicShiftStage3Y₄`). -/
def cyclicShiftMirrorStage3Y₄ (R R' S S' : B) :=
  whiskerRightIso (whiskerRightIso (cyclicShiftMirrorPSideLeft R R' S S') (((𝟙 S ⊗ₘ assocInv R' S' R) ≫ ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≫ (𝟙 S ⊗ₘ assocInv S' R R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) (blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R')

/-- `Fᵐ₅`: brick PB'ᵐ's frame (`cyclicShiftMirrorPBrickPFrame`) in `Yᵐ_M`'s context (the mirror of CS's `cyclicShiftStage3F₅`). -/
def cyclicShiftMirrorStage3F₅ (R R' S S' : B) :=
  whiskerRightIso (whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorPBrickPFrame R R' S S') (assocInv S S' (R ⊗ R')))) (blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R')

set_option maxHeartbeats 1000000 in
/-- The `P'ᵐ`-cells after `Fᵐ₀` are the blocks `Yᵐ₁`, `Yᵐ₂` (the whisker pulled inside; coherence). -/
theorem pPartMirror₄_blocks (R R' S S' : B) :
    whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (cyclicShiftMirrorPPart₄ R R' S S') = Iso.refl _ ≪⊗≫ cyclicShiftMirrorStage3Y₁ R R' S S' ≪⊗≫ cyclicShiftMirrorStage3Y₂ R R' S S' ≪⊗≫ Iso.refl _ := by
  unfold cyclicShiftMirrorPPart₄ cyclicShiftMirrorStage3Y₁ cyclicShiftMirrorStage3Y₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
