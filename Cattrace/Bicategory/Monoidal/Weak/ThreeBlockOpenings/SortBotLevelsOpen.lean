import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsHead
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoev

/-!
# Sorting the bottom opening, part 4 (open): `innerOpen` and `kappaBot`'s (k2)–(k8) read through `coevExtract`; `omegaBotOpen` flat

DAG node `lem_three_block_openings_sort_bot_levels` (G2 hand bc; PLAN.md §3 item 4). ONE NOTION: the coevaluation extraction (k2)–(k8) of
`kappaLower` and of `innerOpen` is lv's generic `coevExtract` (`SortBotLevelsCoevGen`); the rfl bridges `k2_eq_k2Gen`, `k3_eq_k3Gen`,
`k5_eq_lunitInvNaturalityWeak`, `k6_eq_k6Gen`, `k8_eq_k8Gen` identify the cells, the gluings differ by associators.
* `innerOpen_eq` (generic in `dX dY M N`): `innerOpen = (w1) ≪⊗≫ coevExtract dX.coev dY.coev M ▷ (the closing factors and N) ≪⊗≫ (w9)–(w12),
  the join, the merge of the closing word` — the shape lv's G1 reads inside the slot `(−) ⊗ C'_R`.
* `coevSAtM_eq_extract`: part 1's `coevSAtM` (kappaBot's (k2)–(k8) at `M`) is `coevExtract dR.coev dS.coev M` whiskered by the untouched suffix
  (the Flat re-cut: `coevSPrefix` is retired in the Renest part in favour of this).
* `omegaBotOpen_hom`: `omegaBotOpen` flat at the outer level — `blockUnitMerge⁻¹`, `compTensorRightId`, the slot cell `map₂Iso (innerOpen ×ₘ refl)`
  with `innerOpen` in the grouped shape, the distribution (`tensorIdCompRight⁻¹`, `compTensorRightId⁻¹`, `tensorRightComp⁻¹` ×2), `omegaBotOpenRest`'s
  three cells (`blockInterchange⁻¹` ×2, `blockUnitMerge`), as one `⊗≫` chain (B5 → B6, PLAN.md §1a).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {X Y Z : B}
  (dX : ShadowDatum .lower X) (dY : ShadowDatum .lower Y) (M : X ⟶ Y) (N : Y ⟶ Z)

/-- `innerOpen` in groups: the split (w1), the coevaluation extraction `coevExtract dX.coev dY.coev M` ((k2)–(k8), whiskered by the closing
factors of `Y` and `N`), then (w9)–(w12), the join and the merge, every cell verbatim. -/
theorem innerOpen_eq :
    innerOpen dX dY M N =
      Iso.refl _ ≪⊗≫
      whiskerLeftIso dX.coev (w1 dX dY M N) ≪⊗≫
      whiskerRightIso (coevExtract dX.coev dY.coev M) ((assoc Y dY.dual Y ⊗ₘ 𝟙 dX.dual) ≫ ((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 dX.dual) ≫ (runit Y ⊗ₘ 𝟙 dX.dual) ≫ (N ⊗ₘ 𝟙 dX.dual)) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dY.coev ⊗ₘ dX.coev) (whiskerLeftIso (𝟙 (Y ⊗ dY.dual) ⊗ₘ (M ⊗ₘ 𝟙 dX.dual)) (whiskerLeftIso (assocInv (Y ⊗ dY.dual) Y dX.dual) (whiskerLeftIso (assoc Y dY.dual Y ⊗ₘ 𝟙 dX.dual) (whiskerLeftIso ((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 dX.dual) (w9 dX N)))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dY.coev ⊗ₘ dX.coev) (whiskerLeftIso (𝟙 (Y ⊗ dY.dual) ⊗ₘ (M ⊗ₘ 𝟙 dX.dual)) (whiskerLeftIso (assocInv (Y ⊗ dY.dual) Y dX.dual) (whiskerLeftIso (assoc Y dY.dual Y ⊗ₘ 𝟙 dX.dual) (whiskerRightIso (w10 dX dY N) (runit Z ⊗ₘ 𝟙 dX.dual)))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dY.coev ⊗ₘ dX.coev) (whiskerLeftIso (𝟙 (Y ⊗ dY.dual) ⊗ₘ (M ⊗ₘ 𝟙 dX.dual)) (whiskerLeftIso (assocInv (Y ⊗ dY.dual) Y dX.dual) (whiskerRightIso (w11 dX dY N) (((𝟙 Z ⊗ₘ dY.ev) ⊗ₘ 𝟙 dX.dual) ≫ (runit Z ⊗ₘ 𝟙 dX.dual)))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dY.coev ⊗ₘ dX.coev) (whiskerLeftIso (𝟙 (Y ⊗ dY.dual) ⊗ₘ (M ⊗ₘ 𝟙 dX.dual)) (whiskerRightIso (w12 dX dY N) ((assoc Z dY.dual Y ⊗ₘ 𝟙 dX.dual) ≫ ((𝟙 Z ⊗ₘ dY.ev) ⊗ₘ 𝟙 dX.dual) ≫ (runit Z ⊗ₘ 𝟙 dX.dual))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dY.coev ⊗ₘ dX.coev) (whiskerRightIso (unitBlockMerge (N ⊗ₘ 𝟙 dY.dual) (M ⊗ₘ 𝟙 dX.dual)) (assocInv (Z ⊗ dY.dual) Y dX.dual ≫ (assoc Z dY.dual Y ⊗ₘ 𝟙 dX.dual) ≫ ((𝟙 Z ⊗ₘ dY.ev) ⊗ₘ 𝟙 dX.dual) ≫ (runit Z ⊗ₘ 𝟙 dX.dual)))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dY.coev ⊗ₘ dX.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dY.dual) ⊗ₘ (M ⊗ₘ 𝟙 dX.dual)) (whiskerLeftIso (assocInv (Z ⊗ dY.dual) Y dX.dual) (tensorRightComp₃ (assoc Z dY.dual Y) (𝟙 Z ⊗ₘ dY.ev) (runit Z) dX.dual)))) ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [innerOpen, coevExtract, k2_eq_k2Gen, k3_eq_k3Gen, k5_eq_lunitInvNaturalityWeak, k6_eq_k6Gen, k8_eq_k8Gen,
    bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  bicategory

end Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- Part 1's `coevSAtM` ((k2)–(k8) of `kappaBot` at `M`) is `coevExtract dR.coev dS.coev M` whiskered by the untouched suffix
`(a_S ⊗ 1) ⊙ ((U ⊗ E'_S) ⊗ 1) ⊙ (R_S ⊗ 1) ⊙ (G ⊗ 1) ⊙ b ⊙ E'_R`. -/
theorem coevSAtM_eq_extract :
    coevSAtM dR dS dP M N Q =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (coevExtract dR.coev dS.coev M)
          ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫
            ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [coevSAtM, coevExtract, k2_eq_k2Gen, k3_eq_k3Gen, k5_eq_lunitInvNaturalityWeak, k6_eq_k6Gen, k8_eq_k8Gen,
    bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  bicategory

/-- `omegaBotOpen` flat, with `innerOpen` in its grouped shape inside the slot `(−) ⊗ C'_R` (B5 → B6). -/
theorem omegaBotOpen_hom :
    (omegaBotOpen dR dS dP M N Q).hom =
      𝟙 _ ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerRightIso (blockUnitMerge ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).symm (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))).hom ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (compTensorRightId dR.coev dS.coev ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual)) ((𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))).hom ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((Iso.refl (dS.coev ≫ ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual)) ≪⊗≫
      whiskerLeftIso dS.coev (w1 dS dP N Q) ≪⊗≫
      whiskerRightIso (coevExtract dS.coev dP.coev N) ((assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit P ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dS.coev) (whiskerLeftIso (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (whiskerLeftIso (assocInv (P ⊗ dP.dual) P dS.dual) (whiskerLeftIso (assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) (whiskerLeftIso ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) (w9 dS Q)))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dS.coev) (whiskerLeftIso (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (whiskerLeftIso (assocInv (P ⊗ dP.dual) P dS.dual) (whiskerLeftIso (assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) (whiskerRightIso (w10 dS dP Q) (runit R ⊗ₘ 𝟙 dS.dual)))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dS.coev) (whiskerLeftIso (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (whiskerLeftIso (assocInv (P ⊗ dP.dual) P dS.dual) (whiskerRightIso (w11 dS dP Q) (((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit R ⊗ₘ 𝟙 dS.dual)))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dS.coev) (whiskerLeftIso (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (whiskerRightIso (w12 dS dP Q) ((assoc R dP.dual P ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit R ⊗ₘ 𝟙 dS.dual))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dS.coev) (whiskerRightIso (unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual)) (assocInv (R ⊗ dP.dual) P dS.dual ≫ (assoc R dP.dual P ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit R ⊗ₘ 𝟙 dS.dual)))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dS.coev) (whiskerLeftIso ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dS.dual) (tensorRightComp₃ (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R) dS.dual)))) ≪⊗≫
      Iso.refl (lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ dS.coev) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ assocInv (R ⊗ dP.dual) P dS.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dS.dual)))) (Iso.refl dR.coev))) ((𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))).hom ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (tensorIdCompRight dR.coev (lunitInv (unitObj B)) ((dP.coev ⊗ₘ dS.coev) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ assocInv (R ⊗ dP.dual) P dS.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dS.dual))).symm ((𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))).hom ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (compTensorRightId dR.coev (dP.coev ⊗ₘ dS.coev) (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ assocInv (R ⊗ dP.dual) P dS.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dS.dual))).symm ((𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))).hom ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) (whiskerRightIso ((tensorRightComp ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (assocInv (R ⊗ dP.dual) P dS.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dS.dual)) (R ⊗ dR.dual)).symm ≪≫ whiskerLeftIso (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (R ⊗ dR.dual)) (tensorRightComp (assocInv (R ⊗ dP.dual) P dS.dual) (blockClose dP R ⊗ₘ 𝟙 dS.dual) (R ⊗ dR.dual)).symm) ((𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))))).hom ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) (whiskerLeftIso (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (R ⊗ dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) (whiskerRightIso (blockInterchange (blockClose dP R ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).symm (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))))))).hom ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) (whiskerLeftIso (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (R ⊗ dR.dual)) (whiskerRightIso (blockInterchange (assocInv (R ⊗ dP.dual) P dS.dual) (M ⊗ₘ 𝟙 dR.dual)).symm (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))))).hom ⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) (whiskerRightIso (blockUnitMerge ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (M ⊗ₘ 𝟙 dR.dual)) ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))))).hom ⊗≫
      𝟙 _ := by
  simp only [omegaBotOpen, omegaBotOpenRest, innerOpen_eq, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id]
  bicategory

end Cattrace.ShadowDatum
