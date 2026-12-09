import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3g2

/-!
# Region 6f₄a of the MIRROR mate identity: the g'ᵐ-half `Λᵐ_R` of `Mᵐ₁₆` — `vᵐ3`, `cyclicShiftMirrorLambdaR`, the split `middleMMirror₁₆_split`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of SU2's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4a` (md5 c953e33b; CS's `P0_M_A_REGIONS.md`, DESIGN57.md §7.6.P0 M-(A)). Stage 3 of the
mirror's M-half compares `Mᵐ₁₆` (Region6f3g₂ᵐ, the end form of Stage 2) with the mirror canonical reduction. Brick GBᵐ's frame acts on the P'ᵐ-letters
only, so `Mᵐ₁₆` is cut after it: `vᵐ3` is the target of `cyclicShiftMirrorStage3GBF`, and the blocks after it — `Fᵐ_f`, `Yᵐ₃`, `Yᵐ₄`, `Fᵐ₅` — form
`Λᵐ_R : vᵐ3 ≅ Wordᵐ₅`. A letterwise transcription (generator `BB/cs/s3/gen_6f4a.py` on the generic mirror `gm.py`: objects reversed, `assoc ↔ assocInv`,
`blockBraidWordR X Y Z W ↦ blockBraidWordL W Z Y X`, fronts and backs at reversed letters, `cyclicShiftX ↦ cyclicShiftMirrorX` at the same `R R' S S'`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `vᵐ3`: the vertex of `Mᵐ₁₆` after brick GBᵐ's frame — the target 1-cell of `cyclicShiftMirrorStage3GBF` (the f'ᵐ-word, `a•_{S'⊗R,R',S}`, the block
crossing `b_{(S'⊗R)⊗R',S}`, the frames `S ⊗ a_{S',R,R'}`, `a•_{S,S',R⊗R'}`, then `g'ᵐ`). The mirror of SU2's `cyclicShiftV3`. -/
abbrev cyclicShiftMirrorV3 (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  ((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ braid ((S' ⊗ R) ⊗ R') S) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R'

/-- `Λᵐ_R`: the g'ᵐ-half of `Mᵐ₁₆` — the blocks after `GBFᵐ`: `Fᵐ_f`, `Yᵐ₃`, `Yᵐ₄`, `Fᵐ₅` (the mirror of `cyclicShiftLambdaR`). -/
def cyclicShiftMirrorLambdaR (R R' S S' : B) :
    cyclicShiftMirrorV3 R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ cyclicShiftMirrorStage3Ff R R' S S' ≪⊗≫
    cyclicShiftMirrorStage3Y₃ R R' S S' ≪⊗≫ cyclicShiftMirrorStage3Y₄ R R' S S' ≪⊗≫
    cyclicShiftMirrorStage3F₅ R R' S S' ≪⊗≫ Iso.refl _

/-- `Mᵐ₁₆` split at `vᵐ3`: the four blocks before `GBFᵐ` with `GBFᵐ`, then `Λᵐ_R` (coherence from `middleMMirror₁₆_blocks`; the mirror of
`middleM₁₆_split`). -/
theorem middleMMirror₁₆_split (R R' S S' : B) :
    cyclicShiftMirrorMiddleM₁₆ R R' S S' = (Iso.refl _ ≪⊗≫
      cyclicShiftMirrorStage3F₀ R R' S S' ≪⊗≫ cyclicShiftMirrorStage3Y₁ R R' S S' ≪⊗≫
      cyclicShiftMirrorStage3Y₂ R R' S S' ≪⊗≫ cyclicShiftMirrorStage3GBF R R' S S') ≪≫ cyclicShiftMirrorLambdaR R R' S S' := by
  rw [middleMMirror₁₆_blocks]
  ext
  simp only [cyclicShiftMirrorLambdaR, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

