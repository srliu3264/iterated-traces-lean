import Cattrace.Bicategory.Monoidal.NecklaceSlotOpenCells
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.CoherentDualPair

/-!
# Two Σ swaps of a sink and a source at the empty stacking (helpers of the pentagon residues, G3; PIECES.md)

The opened slot contents put a sink and then a source at the empty stacking (`E_x ≫ E*_8`, `C*_2 ≫ C_5`); the slot-move-kind lemmas
`slotTopInsert_*` and `slotTopSinkPast_*` need the swap of such a pair with a source inserted below the sink's pair, resp. with a top-pair
sink under the source's pair. Both are ONE `blockInterchange` of the sink with the source (a genuine Σ cell: two generating events on
disjoint bundles) conjugated by unit bookkeeping (`topInsertUnnest`/`topPairUnnest`, the naturality of `L•`, `R•`, `L`, `R`, the unit of
`a`, `λ_I ≅ ρ_I`), casts under the quasistrict fields. They are the missing two of the engine's swap bricks (`srcEmptyPast`,
`sinkTopEmptyPast` are the source–source and sink–sink cases).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- `R•_I ⊙ L_I ≅ U_I` (`λ_I ≅ ρ_I` at the inverses, the counit of `L`). -/
def runitInvLunitCounit : runitInv (unitObj B) ≫ lunit (unitObj B) ≅ 𝟙 (unitObj B) :=
  whiskerRightIso Swallowtail.lunitInvIsoRunitInv.symm (lunit (unitObj B)) ≪≫
    Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B)

/-- `L•_I ⊙ R_I ≅ U_I` (`λ_I ≅ ρ_I` at the inverses, the counit of `R`). -/
def lunitInvRunitCounit : lunitInv (unitObj B) ≫ runit (unitObj B) ≅ 𝟙 (unitObj B) :=
  whiskerRightIso Swallowtail.lunitInvIsoRunitInv (runit (unitObj B)) ≪≫
    Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B)

/-- A sink `F` on the pair (the whole stacking) and then a source `S'` into the empty stacking, against the source inserted BELOW
the pair and then the sink with the rest `z`: `topInsertUnnest`, the unit of `a`, `blockInterchange F S'`, the naturality of `R•` at `F`
and of `L` at `S'`, `R•_I ⊙ L_I ≅ U_I`. -/
def sinkSrcSwapBelow {y₁ y₂ z : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S' : unitObj B ⟶ z) :
    F ≫ S' ≅ srcTopEv y₁ y₂ S' ≫ sinkEv F z :=
  (whiskerRightIso (topInsertUnnest y₁ y₂ S') (sinkEv F z) ≪⊗≫
    whiskerLeftIso (runitInv (y₁ ⊗ y₂)) (whiskerLeftIso (𝟙 (y₁ ⊗ y₂) ⊗ₘ S')
      (whiskerRightIso (assocUnit y₁ y₂ z).symm ((F ⊗ₘ 𝟙 z) ≫ lunit z))) ≪⊗≫
    whiskerLeftIso (runitInv (y₁ ⊗ y₂)) (whiskerRightIso (blockInterchange F S') (lunit z)) ≪⊗≫
    whiskerRightIso (runitInvNaturality F).symm ((𝟙 (unitObj B) ⊗ₘ S') ≫ lunit z) ≪⊗≫
    whiskerLeftIso F (whiskerLeftIso (runitInv (unitObj B)) (lunitNat S')) ≪⊗≫
    whiskerLeftIso F (whiskerRightIso runitInvLunitCounit S') ≪⊗≫ Iso.refl _).symm

/-- A top-pair sink `F'` consuming `W` (the whole stacking) and then a source `S` into the empty stacking, against the source inserted
ABOVE `W` and then the sink under the pair: `topPairUnnest`, the unit of `a`, `blockInterchange S F'`, the naturality of `L•` at `F'`
and of `R` at `S`, `L•_I ⊙ R_I ≅ U_I`. -/
def sinkSrcSwapAbove {W z₁ z₂ : B} (F' : W ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    F' ≫ S ≅ srcEv S W ≫ sinkTopEv z₁ z₂ F' :=
  (whiskerLeftIso (srcEv S W) (topPairUnnest z₁ z₂ F') ≪⊗≫
    whiskerLeftIso (lunitInv W) (whiskerLeftIso (S ⊗ₘ 𝟙 W)
      (whiskerRightIso (assocUnit z₁ z₂ W).symm ((𝟙 (z₁ ⊗ z₂) ⊗ₘ F') ≫ runit (z₁ ⊗ z₂)))) ≪⊗≫
    whiskerLeftIso (lunitInv W) (whiskerRightIso (blockInterchange S F').symm (runit (z₁ ⊗ z₂))) ≪⊗≫
    whiskerRightIso (lunitInvNaturality F').symm ((S ⊗ₘ 𝟙 (unitObj B)) ≫ runit (z₁ ⊗ z₂)) ≪⊗≫
    whiskerLeftIso F' (whiskerLeftIso (lunitInv (unitObj B)) (runitNat S)) ≪⊗≫
    whiskerLeftIso F' (whiskerRightIso lunitInvRunitCounit S) ≪⊗≫ Iso.refl _).symm

end MonoidalBicategory

end Cattrace
