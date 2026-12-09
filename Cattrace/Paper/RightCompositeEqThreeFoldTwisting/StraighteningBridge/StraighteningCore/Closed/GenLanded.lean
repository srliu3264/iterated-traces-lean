import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Boundaries

/-!
# `lem_right_erase_sort`, the generated side read on the landed cells: `rcrUnitRemove` and `rcGenLanded`

The two definitions moved here BYTE-IDENTICALLY from `…StraighteningCore.Closed.Assembly` (G1 hand RS, 2026-11-17, the maintainer's
wiring (α) of the RES re-plan, `coord/changes/res_genlanded_move.md`): the removal of the unit slot `rcrUnitRemove : pentRnAWord0 (𝟙 X) ≅ rcrS0`
and the landed generated program `rcGenLanded : rcrS0 ≅ gamma2SlotRS2Word0 d.TStar` (RES/STATEMENT.md §3.3, the right-hand side of (GEN_eq)).
They live in their own module so that the statement module of (GEN_eq) `GEN.hom = rcGenLanded.hom` (node `lem_rcg_gen_eq_landed`), which
imports `…Closed.RES.Gen` for `GEN`, can import them without importing `Assembly` — whose `rcRES` (node `lem_right_erase_sort`) is proved from
(R-ES) `rcPHplus.hom = rcrS0_bridge.hom ≫ GEN.hom` (the core `rcrRES_bridges_core` through `rcrRES_bridges_of` and `RES/ES/Fold`) and (GEN_eq).
`Assembly` imports this module; every other declaration of `Assembly` is unchanged. Everything the two definitions use is in the import
closure of `Closed.Boundaries` (`rcrS0`, `pentRnAWord0`, `pentRnA`, `pentRNA_eq_NB`, `pentRNormB`, `pentREB`, `pentRB4ToC4Slot`,
`gamma2SlotR`, `gamma2SlotROpen`, `gamma2SlotRS2Word0`).
-/
universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The removal of the unit slot `Zs = 𝟙 X` from the generated side's start word, as an isomorphism `pentRnAWord0 (𝟙 X) ≅ rcrS0`
(the `λ_` of `rcr_start_boundary`, whiskered ten factors deep); its `hom` is the left factor of `rcr_start_boundary`'s equation. -/
noncomputable def rcrUnitRemove : pentRnAWord0 d M N P (𝟙 (A ⊗ d.dual)) ≅ rcrS0 d M N P :=
  whiskerLeftIso d.evDual (whiskerLeftIso (braid d.dual A) (whiskerLeftIso
    (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (whiskerLeftIso
    (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) (whiskerLeftIso (N ⊗ₘ 𝟙 d.dual)
    (whiskerLeftIso (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (whiskerLeftIso
    (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) (whiskerLeftIso
    (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (whiskerLeftIso
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) (whiskerLeftIso (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual))
    (λ_ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)))))))))))

/-- `GEN` read on the landed cells: the right generated program from the slot-free start word `rcrS0` to the end word
`gamma2SlotRS2Word0 d.TStar` — the unit slot re-inserted (`rcrUnitRemove⁻¹`), `pentRPsi (𝟙 X)` without its first factor
`pentRFrameAOpen (𝟙 X)` (`pentRnA`, the braid comparison `pentRNA_eq_NB`, `pentRNormB⁻¹`), `pentREB`, `pentRB4ToC4Slot`, `gamma2SlotR`
and `gamma2SlotROpen` at `T*_A` (RES/STATEMENT.md §3.3, the right-hand side of (GEN_eq)). -/
noncomputable def rcGenLanded : rcrS0 d M N P ≅ gamma2SlotRS2Word0 d M N P d.TStar :=
  (rcrUnitRemove d M N P).symm ≪≫ pentRnA d M N P (𝟙 (A ⊗ d.dual)) ≪≫ pentRNA_eq_NB d M N P (𝟙 (A ⊗ d.dual)) ≪≫
    (pentRNormB d M N P (𝟙 (A ⊗ d.dual))).symm ≪≫ pentREB d M N P ≪≫ pentRB4ToC4Slot d M N P ≪≫
    gamma2SlotR d M N P d.TStar ≪≫ gamma2SlotROpen d M N P d.TStar

end TwoDualizableData

end Cattrace
