import Cattrace.Bicategory.Monoidal.SlotUnitForms.SlotBoxLowerNest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UpperOpenRegroup
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpenY
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpSquares
import Cattrace.Bicategory.Monoidal.SlotUnitForms.LunitTensorAssoc

/-! # The upper open-unnest halves: definitions (`srcUnderUnnest`, `sinkTopUnnest`)

The definitions module of `UpperOpenUnnest` (G3, 2026-10-26): the two halves of the left unnesting that the statements of the
cores `srcUnder_core`, `sinkTop_core` need, split off so that the cores' proofs (G1, G2) can live in modules of their own
importing this one, with `UpperOpenUnnest` (the cores and the assembly) after them. The original header follows.

# The two openings of the nested closed slot agree, upper triangle (`upperTriangleOpen_boxLower_unnestY`)

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (G3, a1c63, 2026-10-26); the upper twin of `LowerOpenUnnest`
(item 4'), for the pair `(A, Y)` with an arbitrary second strand `Y` (ZsOpenY's `slotEventsUnnestY`; `Y = A*` is the side-B
stage square `g1eBStg16`'s right opening `g1eBOp16A`, `Y = A* ⊗ (A ⊗ A*)` the enclosed slide of step 28). G4's opening of the
nested slot `a• ⊙ ((T*_A ⊗ U_Y) ⊗ U_R) ⊙ a` at the full rest, `slotBoxLower d.TStar R ≪≫ upperTriangleOpen (Y ⊗ R)`, equals the
pair-level opening followed by the left unnesting, `slotIso (upperTriangleOpen Y) R ≪≫ slotEventsUnnestY d Y R`.

**Route** (G2's upper dictionary `upperTriangleOpen_eq_regroup` at the rests `R` and `Y ⊗ R`). Writing `Q* = R• ⊙ (U_A ⊗ E*)`,
`P* = a• ⊙ (C* ⊗ U_A) ⊙ L` (`T*_A ≅ Q* ⊙ P*`), `Φ_X = srcNest A A* A X`:

* `SlotBoxLowerNest` (the generic sorry-free layer): `slotBoxLower'` with `slotBoxLower'_comp`, `slotBoxLower'_natural`, the nest
  coherence `nestAssoc`/`nestAssocInv`, the nest glue `nestGlue` (shared with the lower triangle: the dictionary inserts the same
  `srcNestCounit A A* A X` between the two blocks);
* the two block laws as GENERIC cores (`sorry`, with their routes), each the mirror of a lower-triangle core: `srcUnder_core`
  (a source `S` under the top strand `W`: `srcRegroupR S W` at the rests `Y`, `Y ⊗ T` against the source half of the unnesting —
  the mirror of `lowerOpen_sinkBlock`'s core for `sinkRegroupR`) and `sinkTop_core` (a sink `F` on the pair at the top:
  `sinkRegroup F r` at the rests `Y`, `Y ⊗ T` against the sink half of the unnesting — the mirror of a65b's `sh_core` for
  `srcRegroup`); `upperOpen_srcBlock`, `upperOpen_sinkBlock` are their instances at `(A*, A, evDual, A)` and `(A, A*, coevDual, A)`;
* `upperTriangleOpen_boxLower_unnestY`: the assembly (the dictionary at both rests, `slotBoxLower'_natural`, `slotBoxLower'_comp`,
  the tensorator toolkit `map₂_prod_id_*`, the two block laws and the nest glue after interchanges, `bicategory`) — the proof of
  `lowerTriangleOpen_boxLower_unnest` with the two blocks exchanged; `upperTriangleOpen_boxLower_unnest` is `Y = A*`.

The statements of the two cores are frozen (hand-off to the workers proving them); their proofs and the assembly are filled
in place. -/


universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]


section UnnestHalves

/-- The source half of the left unnesting, generic in the objects (`slotSrcEventUnnestY d Y R` is the instance
`(A, A*, A, d.evDual, Y, R)`): the source `S` under the strand `W` opened at the pair rest `Y`, tensored with `U_T` after `a•`
and followed by the chain `Ψ`, is the source under `W` at the rest `Y ⊗ T` (`a•` at `(U_W, E_Y, U_T)`, the counit of `a`,
`tensorLeftComp₃`, `srcRegroup S Y T`). -/
def srcUnderUnnest (W z₁ z₂ : B) (S : unitObj B ⟶ z₁ ⊗ z₂) (Y T : B) :
    assocInv W Y T ≫
        ((𝟙 W ⊗ₘ (lunitInv Y ≫ (S ⊗ₘ 𝟙 Y) ≫ assoc z₁ z₂ Y)) ⊗ₘ 𝟙 T) ≫
        (assoc W (z₁ ⊗ (z₂ ⊗ Y)) T ≫ (𝟙 W ⊗ₘ assoc z₁ (z₂ ⊗ Y) T) ≫
          (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ assoc z₂ Y T))) ≅
      𝟙 W ⊗ₘ (lunitInv (Y ⊗ T) ≫ (S ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc z₁ z₂ (Y ⊗ T)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 W) (lunitInv Y ≫ (S ⊗ₘ 𝟙 Y) ≫ assoc z₁ z₂ Y) (𝟙 T)).symm
      (assoc W (z₁ ⊗ (z₂ ⊗ Y)) T ≫ (𝟙 W ⊗ₘ assoc z₁ (z₂ ⊗ Y) T) ≫
        (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ assoc z₂ Y T))) ≪⊗≫
    whiskerLeftIso (𝟙 W ⊗ₘ ((lunitInv Y ≫ (S ⊗ₘ 𝟙 Y) ≫ assoc z₁ z₂ Y) ⊗ₘ 𝟙 T))
      (whiskerRightIso (assocCounit W (z₁ ⊗ (z₂ ⊗ Y)) T)
        ((𝟙 W ⊗ₘ assoc z₁ (z₂ ⊗ Y) T) ≫ (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ assoc z₂ Y T)))) ≪⊗≫
    (tensorLeftComp₃ W ((lunitInv Y ≫ (S ⊗ₘ 𝟙 Y) ≫ assoc z₁ z₂ Y) ⊗ₘ 𝟙 T)
      (assoc z₁ (z₂ ⊗ Y) T) (𝟙 z₁ ⊗ₘ assoc z₂ Y T) ≪≫
      tlWhisk W (srcRegroup S Y T).symm)

/-- The sink half of the left unnesting, generic in the objects (`slotSinkEventUnnestY d Y R` is the instance
`(A, A*, d.coevDual, A, Y, R)`): the sink `F` on the pair at the top with the rest `r ⊗ Y`, tensored with `U_T` and followed by
`a`, is the chain `Ψ` followed by the sink with the rest `r ⊗ (Y ⊗ T)` (the units of `a`, `sinkRegroup F (r ⊗ Y) T`
backwards, `sinkBottomPast` at `a`). -/
def sinkTopUnnest (y₁ y₂ : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) (r Y T : B) :
    ((assocInv y₁ y₂ (r ⊗ Y) ≫ (F ⊗ₘ 𝟙 (r ⊗ Y)) ≫ lunit (r ⊗ Y)) ⊗ₘ 𝟙 T) ≫
        assoc r Y T ≅
      (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫
          (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫
        (assocInv y₁ y₂ (r ⊗ (Y ⊗ T)) ≫ (F ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ≫ lunit (r ⊗ (Y ⊗ T))) :=
  (λ_ _).symm ≪≫
    whiskerRightIso (assocUnit y₁ (y₂ ⊗ (r ⊗ Y)) T)
      (((assocInv y₁ y₂ (r ⊗ Y) ≫ (F ⊗ₘ 𝟙 (r ⊗ Y)) ≫ lunit (r ⊗ Y)) ⊗ₘ 𝟙 T) ≫
        assoc r Y T) ≪⊗≫
    whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T)
      (whiskerRightIso (whiskerLeftEquivUnit y₁ (assocUnit y₂ (r ⊗ Y) T))
        (assocInv y₁ (y₂ ⊗ (r ⊗ Y)) T ≫
          ((assocInv y₁ y₂ (r ⊗ Y) ≫ (F ⊗ₘ 𝟙 (r ⊗ Y)) ≫ lunit (r ⊗ Y)) ⊗ₘ 𝟙 T) ≫
          assoc r Y T)) ≪⊗≫
    whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T))
      (whiskerRightIso (sinkRegroup F (r ⊗ Y) T).symm (assoc r Y T)) ≪⊗≫
    whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T))
      (sinkBottomPast F (assoc r Y T)).symm ≪⊗≫ Iso.refl _

end UnnestHalves

end MonoidalBicategory

end Cattrace
