import Cattrace.Bicategory.Monoidal.NecklaceMoves

/-!
# `srcTopPast`: a source inserted at the top of the stacking passes the top-pair sink before it

The necklace normalizer `N_full` (dag/generators/three_fold_twisting/gen_core_mn.py; the swap cells come from the engine's
`necklace.swap_iso`) meets one swap configuration that `NecklaceMoves` has no cell for: a sink `F : y₁ ⊗ y₂ → I` whose pair
is the two TOP strands of the stacking, above the strand `x` (the event `(U_x ⊗ F) ⊙ R_x`, the engine's kind `sinktop`),
followed by a source `S : I → z₁ ⊗ z₂` inserted at the TOP of the stacking, above `x` where the pair was (`R•_x ⊙ (U_x ⊗ S)`,
kind `srctop`). Swapped, the source is inserted first, above the pair (`U_x ⊗ (U_{y₁} ⊗ (R•_{y₂} ⊙ (U_{y₂} ⊗ S)))`, a top
insertion two strands deeper), and the sink then consumes its pair under the new one as its rest
(`U_x ⊗ (a•_{y₁,y₂,z₁⊗z₂} ⊙ (F ⊗ U_{z₁⊗z₂}) ⊙ L_{z₁⊗z₂})`). The configuration arises on the slot-free start word `lcrS0` of
the left closed core and on the words of the source phase of `pentLnA⁰` (`E*_b` passing `E_6` at the top of the stacking;
DESIGN_303839_ANSWER Addendum 10), where `N_full` could not be run before. It is the mirror at the top of the stacking of
`srcBottomPast` (a source at the bottom past an event above it).

Both sides are `U_x ⊗ (F ⊙ S)` up to the unit constraints: `R_x ⊙ R•_x` cancels (the unit of the right-unitor equivalence),
the tensorator `tensorLeftComp` gathers `U_x ⊗ −`; on the strands `y₁ ⊗ y₂`: `topInsertUnnest` un-nests the top insertion,
`a ⊙ a•` cancels, `blockInterchange F S` passes the source block under the sink block, the naturality of `R•` at `F`,
`L•_I = R•_I` (`Swallowtail.lunitInvIsoRunitInv`), the naturality of `L•` at `S`, and `L•_Z ⊙ L_Z` cancels (the counit of the
left-unitor equivalence). No equation about the cell is needed by the engine: the tiler's squares through it are the generic
exchange squares (`dtExch`), as for every other swap cell.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The core of `srcTopPast` on the pair's strands: a source `S` inserted above the pair `(y₁, y₂)`, then the sink `F` on the
pair with the new strands as its rest, is `F ⊙ S`:
`(U_{y₁} ⊗ (R•_{y₂} ⊙ (U_{y₂} ⊗ S))) ⊙ (a• ⊙ (F ⊗ U_{z₁⊗z₂}) ⊙ L_{z₁⊗z₂}) ≅ F ⊙ S`. -/
def srcTopPastCore {y₁ y₂ z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S))) ≫
        (assocInv y₁ y₂ (z₁ ⊗ z₂) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ lunit (z₁ ⊗ z₂)) ≅
      F ≫ S :=
  whiskerRightIso (topInsertUnnest y₁ y₂ S)
      (assocInv y₁ y₂ (z₁ ⊗ z₂) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ lunit (z₁ ⊗ z₂)) ≪⊗≫
    whiskerLeftIso (runitInv (y₁ ⊗ y₂) ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ S))
      (whiskerRightIso
        (show assoc y₁ y₂ (z₁ ⊗ z₂) ≫ assocInv y₁ y₂ (z₁ ⊗ z₂) ≅ 𝟙 ((y₁ ⊗ y₂) ⊗ (z₁ ⊗ z₂)) from
          (Pseudofunctor.AdjEquiv.unitApp (assocEquiv B) (y₁, y₂, z₁ ⊗ z₂)).symm)
        ((F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ lunit (z₁ ⊗ z₂))) ≪⊗≫
    whiskerLeftIso (runitInv (y₁ ⊗ y₂)) (whiskerRightIso (blockInterchange F S) (lunit (z₁ ⊗ z₂))) ≪⊗≫
    whiskerRightIso (runitInvNaturality F).symm ((𝟙 (unitObj B) ⊗ₘ S) ≫ lunit (z₁ ⊗ z₂)) ≪⊗≫
    whiskerLeftIso F
      (whiskerRightIso Swallowtail.lunitInvIsoRunitInv.symm ((𝟙 (unitObj B) ⊗ₘ S) ≫ lunit (z₁ ⊗ z₂))) ≪⊗≫
    whiskerLeftIso F (whiskerRightIso (lunitInvNaturality S).symm (lunit (z₁ ⊗ z₂))) ≪⊗≫
    whiskerLeftIso F (whiskerLeftIso S
      (show lunitInv (z₁ ⊗ z₂) ≫ lunit (z₁ ⊗ z₂) ≅ 𝟙 (z₁ ⊗ z₂) from
        Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (z₁ ⊗ z₂))) ≪⊗≫
    Iso.refl _

/-- A top-pair sink `F : y₁ ⊗ y₂ → I` (its pair the two top strands, above `x`) followed by a source `S : I → z₁ ⊗ z₂`
inserted at the top of the stacking commutes to the source inserted first, above the pair, then the sink with the new
pair as its rest: `((U_x ⊗ F) ⊙ R_x) ⊙ (R•_x ⊙ (U_x ⊗ S)) ≅ (U_x ⊗ (U_{y₁} ⊗ (R•_{y₂} ⊙ (U_{y₂} ⊗ S)))) ⊙
(U_x ⊗ (a• ⊙ (F ⊗ U_{z₁⊗z₂}) ⊙ L_{z₁⊗z₂}))`. The engine's `swap_iso` emits it for a `sinktop` event followed by a `srctop`
event at the same depth, whiskered to that depth by `tlComp₂₂`. -/
def srcTopPast {x y₁ y₂ z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    ((𝟙 x ⊗ₘ F) ≫ runit x) ≫ (runitInv x ≫ (𝟙 x ⊗ₘ S)) ≅
      (𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S)))) ≫
        (𝟙 x ⊗ₘ (assocInv y₁ y₂ (z₁ ⊗ z₂) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ lunit (z₁ ⊗ z₂))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 x ⊗ₘ F)
      (whiskerRightIso
        (show runit x ≫ runitInv x ≅ 𝟙 (x ⊗ unitObj B) from (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) x).symm)
        (𝟙 x ⊗ₘ S)) ≪⊗≫
    tensorLeftComp x F S ≪⊗≫
    tlWhisk x (srcTopPastCore F S).symm ≪⊗≫
    (tensorLeftComp x (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S)))
      (assocInv y₁ y₂ (z₁ ⊗ z₂) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ lunit (z₁ ⊗ z₂))).symm ≪⊗≫
    Iso.refl _

end MonoidalBicategory

end Cattrace
