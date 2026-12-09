import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.GenLanded
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.Gen
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.GenEqHead
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.GenEqEndCasts

/-!
# (GEN_eq) The right generated program as engine steps equals the landed generated program (node `lem_rcg_gen_eq_landed`)

`GEN d M N P : GENWord0 ≅ GENWord120` (`…Closed.RES.Gen`: the 120 engine steps `rcgStep1 … rcgStep120`, `GENWord0 := rcrS0`,
`GENWord120 := gamma2SlotRS2Word0 d.TStar`) against `rcGenLanded d M N P : rcrS0 ≅ gamma2SlotRS2Word0 d.TStar` (`…Closed.GenLanded`:
`rcrUnitRemove⁻¹ ≪≫ pentRnA (𝟙 X) ≪≫ pentRNA_eq_NB (𝟙 X) ≪≫ (pentRNormB (𝟙 X))⁻¹ ≪≫ pentREB ≪≫ pentRB4ToC4Slot ≪≫ gamma2SlotR d.TStar ≪≫
gamma2SlotROpen d.TStar`). With (R-ES) `rcPHplus.hom = rcrS0_bridge.hom ≫ GEN.hom` (the core `rcrRES_bridges_core` through the landed
`rcrRES_bridges_of` and `RES/ES/Fold`) it closes `rcRES` of `…Closed.Assembly` (node `lem_right_erase_sort`) by two rewrites.
Statement module (G1 hand RS, 2026-11-17, under the human's option (A), SETUP.md 2026-11-17); the proof is the second instance of
`lem_necklace_sigma_coherence` (RES re-plan (II), approved by the maintainer 2026-11-17 18:5xZ).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **(GEN_eq)** `GEN.hom = rcGenLanded.hom` as 2-cells `rcrS0 ⟶ gamma2SlotRS2Word0 d.TStar` (node `lem_rcg_gen_eq_landed`; the
abbrevs `GENWord0`, `GENWord120` unfold to the two words).

Proof (the node's steps (A)–(D), G4's cut of 2026-11-17 19:1xZ, the maintainer's ruling on named IsCast side lemmas). (A) Used with
`rcrRES_ES_GEN : rcPHplus.hom = rcrS0_bridge.hom ≫ GEN.hom` (RES/ES/Fold, from `rcrRES_hL`, `rcrRES_bridges`, `rcrRES_hR` by cancelling
`kL46C`) this theorem closes `rcRES` of `…Closed.Assembly` by two rewrites. (B) Parts 3–6, NO gallery: GEN's steps 65–120 against
`pentRB4ToC4Slot ≫ gamma2SlotR d.TStar ≫ gamma2SlotROpen d.TStar` by `simp only [GEN, rcGenLanded, pentRB4ToC4Slot, gamma2SlotR, Iso.trans_hom,
Iso.symm_hom, Iso.trans_inv, Category.assoc]` with the 17 aux cells (`esRAux*`, `rcgJAux*`, `rcgNBAux*`, byte-identical to the landed aux cells)
unfolded: 11 steps are the landed cells' texts (75, 79, 80, 83, 84, 87–92), 5 verbatim `(landed).symm`, 8 differ only by aux-cell names, 31 are
the same kit cell with the `.symm` placement/parenthesisation changed, rcgStep93 = `(rcgBetaXi).symm` = `(gamma2SlotRXi d.TStar).symm`
(WholeCells); junction words GENWord64/74/92/93/106 text-equal to the landed words, GENWord120 and pentRB4OpenWord0 aliases; the two
landed-only casts GEN lacks are named side lemmas: `pentRB4OpenClose_hom` (`Iso.refl _ ≪⊗≫ Iso.refl _`, an eqToHom) and the cancellation
`(gamma2SlotROpen d.TStar).inv ≫ (gamma2SlotROpen d.TStar).hom = 𝟙 _` (gamma2SlotR's last factor is `Open⁻¹`); named region theorems
`rcgB4C4_eq_landed`, `rcgStage1_eq_landed`, `rcgStage3_eq_landed`, `rcgStage2_eq_landed`. (C) Parts 1–2, the ONE instance piece: GEN's steps 1–64
(35 Σ cells, 29 casts with landed `_isCast` facts; from rcrS0 to GENWord64 = pentRB4) against the 77 landed cells `rcrUnitRemove⁻¹ ≫
pentRnA (𝟙 X) ≫ pentRNA_eq_NB (𝟙 X) ≫ pentRnB (𝟙 X)⁻¹ ≫ pentRFrameBOpen⁻¹ ≫ pentREB : rcrS0 ⟶ pentRB4` (35 Σ cells, 42 casts in 15 maximal
cast segments: 22 moving the unit slot `Z = 𝟙 (A ⊗ d.dual)`, 10 crossing moves, 6 jumps/slides, 4 whole cells). The slot letter is NOT an event:
each slotted word equals its slot-free word as a 1-cell (`unitSlotId_src_eq_tgt_assoc`, `Category.id_comp`, as `rcgBetaAWordA_eq`/`B_eq` do),
so both sides are `Route`s of the core-instance encoding kit (G3, `NecklaceSigma.Paper`) between the spellings of rcrS0 and pentRB4 on the
eleven events Ey E8 Eb Ca N Cc Ed P C2 M E6 (routing, orders: `…RES/ES/Hx/RcrRESGalleryData`); one `Route.sigma` per Σ cell through the kit's
dictionary (kinds srcBottomPast, sinkBottomPast, blockInterchange, srcEmptyPast, sinkTopEmptyPast), one `Route.cast` per cast SEGMENT with
the explicit equation from its NAMED `IsCastIso` side lemma (15 lemmas, each `kit_closure` cell by cell on the landed unit-slot rows of
NecklaceCasts/Core2 and the jump/slide rows; sub-nodes of the node); `core_eq_of_routes` (= `sigma_gallery_coherence`, A2: the two galleries
need not be aligned). (D) Assembly: unfold `GEN` and `rcGenLanded`, rewrite the 65–120 tail by (B) and the 1–64 head by (C), cancel
`gamma2SlotROpen⁻¹ ≫ gamma2SlotROpen`. `#print axioms`: standard + `sorryAx` through the carrier's named sorries (via (C)) only; (B) is
sorry-free. -/
theorem GEN_eq_rcGenLanded (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (RcrRES.GEN d M N P).hom = (rcGenLanded d M N P).hom :=
  GEN_eq_rcGenLanded_of_end d M N P (rcgWhole_end d M N P)

end TwoDualizableData

end Cattrace
