import Cattrace.Bicategory.Monoidal.NecklaceSlotOpenUnits
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoveSinkSrc.TopSinkPastRows

/-!
# `slotTopSinkPast` at the sink–source content `F ≫ S` (G3, pentagon residues; PIECES.md)

The slot-move-kind lemma of the kind `slotTopSinkPast` (a top-pair sink `F'` consuming the rest `W` under the pair, then the bare slot)
for the pentagon frames' content `Z₀ = C*_7 ≫ C_1`, used by the conjugation of the fixed route `pentRnA` (1 step; the right worker's
instance). Route E form: the slot move composed with the opening on the right (`slotSinkSrc`, casts), against `sinkTopEmptyPast F F'`
(Σ: the two sinks) and `sinkSrcSwapAbove F' S` (Σ: the sink `F'` and the source `S`), the `α_` glue by `≪⊗≫`.
-/
universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **`slotTopSinkPast` at `F ≫ S`** (one named sorry, AGENTS.md §5). SOURCE: WIDENING_REQUEST.md §5.3; the analogue of the landed
`slotPast_sinkSrc`. CLAIM: the top-pair sink `F'` under the pair followed by the bare slot `F ≫ S`, with the slot carried before the sink
(`slotTopSinkPast (F ≫ S) F'`) and opened with the rest `W` (`slotSinkSrc F S W`), equals carrying `F'` past the sink `F`
(`sinkTopEmptyPast F F'`) and then past the source `S` (`sinkSrcSwapAbove F' S`). PROOF: as `slotPast_sinkSrc` — `slotTopSinkPast` is
`topPairUnnest`, `R`'s naturality, one interchanger and the unit of `a`; the interchanger of the composite `F ≫ S` with `F'` is the
pasting of the two factors' interchangers (GM2), the opening is `tensorRightComp⁻¹` and `lunitUnitIso'` at the seam, and the split
pasting is the two bricks (`compNat_split`), each of which is one interchanger with the unit bookkeeping of its seam. -/
theorem slotTopSinkPast_sinkSrc {y₁ y₂ W : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ y₁ ⊗ y₂) (F' : W ⟶ unitObj B) :
    slotTopSinkPast (F ≫ S) F' ≪≫ whiskerRightIso (slotSinkSrc F S W) (sinkTopEv y₁ y₂ F') =
      Iso.refl (sinkTopEv y₁ y₂ F' ≫ (F ≫ S)) ≪⊗≫
        whiskerRightIso (sinkTopEmptyPast F F') S ≪⊗≫
        whiskerLeftIso (sinkEv F W) (sinkSrcSwapAbove F' S) ≪⊗≫
        Iso.refl ((sinkEv F W ≫ srcEv S W) ≫ sinkTopEv y₁ y₂ F') := by
  rw [slotTopSinkPast_eq, sinkTopEmptyPast_eq, sinkSrcSwapAbove_eq, Iso.trans_assoc, Iso.trans_assoc,
    whiskerLeftIso_whiskerRightIso_exchange, ← Iso.trans_assoc (squarePaste _ _), squarePaste_conj_left,
    slotPast_sinkSrc, squarePaste_shift_mid, slotUnitPast_sinkSrc, topSinkPast_assembly]
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp,
    Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end MonoidalBicategory

end Cattrace
