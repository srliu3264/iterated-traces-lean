import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3g

/-!
# Region 6f₃h: the inventory of `M₁₅` — Stage 3's input, as named blocks with the crossing words at every vertex

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.6.R1). Bookkeeping only: `cyclicShiftMiddleM₁₅`
(Region6f3g) regrouped into eight named blocks — the frames `F₀` (PB, RB), `F_f'` (FB, SU2), `F₅` (PB', CR) and the brick GB (its LHS, RB's frame pending),
and the four strand-level blocks `Y₁`–`Y₄` whose cells Stage 3 compares with the canonical reductions `cyclicShiftReduce₀`, `cyclicShiftReduce₅`
(Region6f1b/c). Crossings `X×Y` = `braid X Y`; `W = R' ⊗ R`, `Z = R ⊗ S'`, `V = S' ⊗ S`; the frame letters are omitted. The path of crossing words:

* v0 = Word₀ = `S'×S · R×S · S'×R' · R×R' | R×S' · R'×S' · S×S'` (f'-block `blockBraidWordR R S' S R'` | P'-block `blockStrandWord S R' R S'`);
* `F₀` (frame, on the P'-letters) ; `Y₁` : v0 → v1 = `… | R×S' · R'×S' · S×S' · S×W · R×S · R'×S` (the un-kill ν⁻¹_{S,R'}, ν⁻¹_{S,R} under `S' ⊗ −`, the
  closing `hexR S R' R`: `(S×R')(S×R) ↦ S×W`, units);
* `Y₂` : v1 → v3 = `S'×S · R×S · S'×R' · R×R' | S×(R'⊗Z) · R×S' · R'×S' · R×S · R'×S` (the merge `hexR⁻¹_{S,S',W}`: `(S×S')(S×W) ↦ S×(S'⊗W)`, units;
  then `S` slides across `R×S'`, `R'×S'`: `braidNat (𝟙 S) (letter)` for the letters `S' ⊗ a`, `R' ⊗ b_{R,S'}`, `a•`, `b_{R',S'} ⊗ R`);
* `GB` (brick GB's LHS on `R×S' · R'×S' · R×S · R'×S`: the same crossings before and after) ; `F_f'` (frame, on the f'-letters);
* `Y₃` : v3 → v4 = `S'×S · R×S · S×(Z⊗R') · S'×R' · R×R' | …` (`S` slides across `S'×R'`, `R×R'`: the letters `a`, `R ⊗ b_{S',R'}`, `a•`, `b_{R,R'} ⊗ S'`, `a`);
* `Y₄` : v4 → v6-prefix (`S×(Z⊗R') ↦ (S×Z)(S×R')` by `hexR S Z R'`; `S×Z ↦ (S×R)(S×S')` by `hexR S R S'`; the kills ν_{R,S}, ν_{S',S} against the f'-letters
  `S'×S · R×S`; the units of `Φ₂`, `KillLRest`, `u1`, `u2`; L5–L6) ; `F₅` (frame PB', on `S'×R' · R×R'`);
* v6 = Word₅ = `S×R' · S'×R' · R×R' | R×S' · R'×S' · R×S · R'×S`.

`middleM₁₅_blocks : cyclicShiftMiddleM₁₅ = F₀ ≪⊗≫ Y₁ ≪⊗≫ Y₂ ≪⊗≫ GB ≪⊗≫ F_f' ≪⊗≫ Y₃ ≪⊗≫ Y₄ ≪⊗≫ F₅` (coherence, in three steps: `pPart₄_blocks`, `middleFP₂_blocks`, the regrouping). Mirror (BB) / Θ-half (CR): the same inventory on their `M₁₅`/`Y_Θ`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `F₀`: brick PB's frame (RB) on the P'-block, in `Y_M`'s context — crossings `R×S' · R'×S' · S×S'` before and after. -/
def cyclicShiftStage3F₀ (R R' S S' : B) :=
  whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (cyclicShiftPBFrame R R' S S') (assoc (S' ⊗ S) R' R)))

/-- `Y₁`: `A` (Region6f3f₂) — v0 → v1: the un-kill ν⁻¹_{S,R'}, ν⁻¹_{S,R} under `S' ⊗ −` (`syllepsisHexRStrandsW S' S R' R`⁻¹), the closing
`(tensorLeftIso₃₃ S' (hexR S R' R))⁻¹`, the units; `R×S' · R'×S' · S×S'` ↦ `R×S' · R'×S' · S×S' · S×W · R×S · R'×S`. -/
def cyclicShiftStage3Y₁ (R R' S S' : B) :=
  whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) (cyclicShiftRCoreSuffixA R R' S S'))

/-- `Y₂`: `cyclicShiftPPartLeft` (Region6f3f₃) — v1 → v3: `hexR⁻¹_{S,S',W}` and its units (`B_L`), then the four letter slides of `S` across
`S ⊗ hexSTgt R' R S'`'s letters and `S' ⊗ a` (`cyclicShiftSlideWHexMid`); `R×S' · R'×S' · S×S' · S×W` ↦ `S×(R'⊗Z) · R×S' · R'×S'`. -/
def cyclicShiftStage3Y₂ (R R' S S' : B) :=
  whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (whiskerRightIso (cyclicShiftPPartLeft R R' S S') (((𝟙 S' ⊗ₘ assoc R' R S) ≫ ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R))) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≫ assocInv S' S (R' ⊗ R)))

/-- `GB`: brick GB's LHS (Region6f3f₄; RB's frame pending) on `R×S' · R'×S' · R×S · R'×S`, in `Y_M`'s context. -/
def cyclicShiftStage3GB (R R' S S' : B) :=
  whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ braid S (R' ⊗ (R ⊗ S'))) (cyclicShiftGBLHS R R' S S')

/-- `F_f'`: brick FB's frame (SU2) on the f'-block, in `Y_M`'s context — crossings `S'×S · R×S · S'×R' · R×R'` before and after. -/
def cyclicShiftStage3Ff (R R' S S' : B) :=
  whiskerRightIso (whiskerRightIso (cyclicShiftFPartFrame R R' S S') ((braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ assoc (R' ⊗ R) S' S)) (blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S)

/-- `Y₃`: slide_Z's letter slides (`cyclicShiftSlideZMid`, Region6f3d₁) — v3 → v4: `S` slides across `S'×R'`, `R×R'` (the letters `a`, `R ⊗ b_{S',R'}`, `a•`,
`b_{R,R'} ⊗ S'`, `a`); `S'×R' · R×R' · S×(R'⊗Z)` ↦ `S×(Z⊗R') · S'×R' · R×R'`. -/
def cyclicShiftStage3Y₃ (R R' S S' : B) :=
  whiskerRightIso (whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≫ assoc S (R ⊗ S') R') (whiskerRightIso (cyclicShiftSlideZMid R R' S S') ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) (blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S)

/-- `Y₄`: `cyclicShiftPSideLeft` (Region6f3d₂) — v4 → v6: `Φ₂` (`hexR S Z R'`: `S×(Z⊗R') ↦ (S×Z)(S×R')`, units), `KillLRest` (`hexR S R S'`: `S×Z ↦ (S×R)(S×S')`,
the kills ν_{R,S}, ν_{S',S} = `syllepsisHexSStrandsWR R S' S R'`, units), `u2`, `u1`, L5–L6; `S'×S · R×S · S×(Z⊗R')` ↦ `S×R'`. -/
def cyclicShiftStage3Y₄ (R R' S S' : B) :=
  whiskerRightIso (whiskerRightIso (cyclicShiftPSideLeft R R' S S') (((assoc R S' R' ⊗ₘ 𝟙 S) ≫ (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) (blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S)

/-- `F₅`: brick PB''s frame (CR, `cyclicShiftPBrickPFrame`) on `S'×R' · R×R'`, in `Y_M`'s context. -/
def cyclicShiftStage3F₅ (R R' S S' : B) :=
  whiskerRightIso (whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftPBrickPFrame R R' S S') (assoc (R' ⊗ R) S' S))) (blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S)

set_option maxHeartbeats 1000000 in
/-- The `P'`-cells after `F₀` are the blocks `Y₁`, `Y₂` (the whisker pulled inside; coherence). -/
theorem pPart₄_blocks (R R' S S' : B) :
    whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (cyclicShiftPPart₄ R R' S S') = Iso.refl _ ≪⊗≫ cyclicShiftStage3Y₁ R R' S S' ≪⊗≫ cyclicShiftStage3Y₂ R R' S S' ≪⊗≫ Iso.refl _ := by
  unfold cyclicShiftPPart₄ cyclicShiftStage3Y₁ cyclicShiftStage3Y₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

set_option maxHeartbeats 1000000 in
/-- The f'- and P-cells are the blocks `F_f'`, `Y₃`, `Y₄`, `F₅` (the whisker pulled inside; coherence). -/
theorem middleFP₂_blocks (R R' S S' : B) :
    whiskerRightIso (cyclicShiftMiddleFP₂ R R' S S') (blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S) =
      Iso.refl _ ≪⊗≫ cyclicShiftStage3Ff R R' S S' ≪⊗≫ cyclicShiftStage3Y₃ R R' S S' ≪⊗≫ cyclicShiftStage3Y₄ R R' S S' ≪⊗≫ cyclicShiftStage3F₅ R R' S S' ≪⊗≫ Iso.refl _ := by
  unfold cyclicShiftMiddleFP₂ cyclicShiftMiddlePSide₅ cyclicShiftStage3Ff cyclicShiftStage3Y₃ cyclicShiftStage3Y₄ cyclicShiftStage3F₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

set_option maxHeartbeats 1000000 in
/-- The inventory: `M₁₅` is the eight blocks in order (`pPart₄_blocks`, `middleFP₂_blocks`; regrouping). -/
theorem middleM₁₅_blocks (R R' S S' : B) :
    cyclicShiftMiddleM₁₅ R R' S S' =
      Iso.refl _ ≪⊗≫ cyclicShiftStage3F₀ R R' S S' ≪⊗≫ cyclicShiftStage3Y₁ R R' S S' ≪⊗≫ cyclicShiftStage3Y₂ R R' S S' ≪⊗≫
        cyclicShiftStage3GB R R' S S' ≪⊗≫ cyclicShiftStage3Ff R R' S S' ≪⊗≫ cyclicShiftStage3Y₃ R R' S S' ≪⊗≫ cyclicShiftStage3Y₄ R R' S S' ≪⊗≫
        cyclicShiftStage3F₅ R R' S S' ≪⊗≫ Iso.refl _ := by
  unfold cyclicShiftMiddleM₁₅ cyclicShiftStage3F₀ cyclicShiftStage3GB
  rw [pPart₄_blocks, middleFP₂_blocks]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
