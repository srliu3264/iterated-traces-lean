import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevGen
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsComp

/-!
# The coevaluation extraction at a composite box, flattened at the factors (G1, step (B1); generic twins of hand MS's Part A)

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv), step (B) of its proof. `coevExtract cR cP w.eval` — `kappaLower`'s
(k2)-(k8) at the composite box `w.eval` of a bracketed word `w : Word R P` — equals the split of `w.eval ⊗ 1` (`splitRight`), the cells
`k2Gen`/`k3Gen` at the factors (`k2Flat`, `k3Flat`), the group (k4)-(k7) over the SPLIT box, the cells `k8Gen` at the factors (`k8Flat⁻¹`)
and the merge `splitRightLeft⁻¹` of the slot factors. Every statement and proof is the LETTER-FOR-LETTER generic twin of hand MS's
`ThreeBlockOpeningsSortTopPrefix` (namespace `Cattrace.ShadowDatum`, instance `dR dP Q`): `dR.coev ↦ cR`, `dR.dual ↦ R'`, `dP.coev ↦ cP`,
`dP.ev ↦ eP`, `dP.dual ↦ P'`, the tail `(Q ⊗ 1) ⊙ b ⊙ E'_R ↦ tail`, `k2 dR ↦ k2Gen R'`, `k3 dR dP ↦ k3Gen cP · R'`, `k5 dR ↦ lunitInvNaturalityWeak cR`,
`k6 dR dP ↦ k6Gen cP R R'`, `k8 dR dP ↦ k8Gen (P ⊗ P') · R'`; the proofs are MS's (pure coherence: `bicategory` after the flattening
lemmas `k*Gen_eval_hom`, one `whisker_exchange` for `extractUnitsGen`, `Iso.symm_self_id` for the interface pairs).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {R R' P P' V : B}
  (cR : unitObj B ⟶ R ⊗ R') (cP : unitObj B ⟶ P ⊗ P') (eP : P' ⊗ P ⟶ unitObj B) (tail : P ⊗ R' ⟶ V) (w : Word R P)

/-- (k2) of `coevExtract cR cP w.eval` under `C'_R`, flattened: the tensorators splitting `w.eval ⊗ 1` (under `C'_R`, suffix
`(L•_P ⊗ 1) ⊙ …`), the cells `k2Gen 1 fᵢ` at the factors (`k2Flat`), and the tensorators merging `((U_I ⊗ fᵢ) ⊗ 1)` back, written
as the inverse of (k3)'s leading split `J₂₃` (under `C'_R ⊙ (L•_R ⊗ 1)`, suffix (k2)'s) so that the two cancel in `kappaLower`. -/
theorem extractK2Gen :
    whiskerLeftIso cR (whiskerRightIso (k2Gen R' w.eval) (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso cR (whiskerRightIso (splitRight R' w) ((lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerLeftIso cR (whiskerRightIso (k2Flat R' w) (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ (whiskerLeftIso cR (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 R') (whiskerRightIso (splitLeftRight (unitObj B) R' w) (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))).symm ≪⊗≫ Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv,
    k2Gen_eval_hom, comp_whiskerRight, whiskerLeft_comp, Category.id_comp, Category.comp_id]
  bicategory

/-- (k3) of `coevExtract cR cP w.eval` under `C'_R ⊙ (L•_R ⊗ 1)`, flattened: the split `J₂₃`, the cells `k3Gen C'_P fᵢ 1` at the
factors (`k3Flat`), the merge `M₃` of `((U_{P⊗P'} ⊗ fᵢ) ⊗ 1)` under `C'_R ⊙ (L•_R ⊗ 1) ⊙ ((C'_P ⊗ U_R) ⊗ 1)`. -/
theorem extractK3Gen :
    whiskerLeftIso cR (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 R') (whiskerRightIso (k3Gen cP w.eval R') ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso cR (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 R') (whiskerRightIso (splitLeftRight (unitObj B) R' w) (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫ whiskerLeftIso cR (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 R') (whiskerRightIso (k3Flat cP w R') ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫ whiskerLeftIso cR (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 R') (whiskerLeftIso ((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') (whiskerRightIso (splitLeftRight (P ⊗ P') R' w).symm ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv,
    k3Gen_eval_hom, comp_whiskerRight, whiskerLeft_comp, Category.id_comp, Category.comp_id]
  bicategory

/-- (k8) of `coevExtract cR cP w.eval` under `L•_I ⊙ (C'_P ⊗ C'_R)`, flattened: the split `J₃₈` of `((U_{P⊗P'} ⊗ w.eval) ⊗ 1)`
under `a•`, the cells `k8Gen (P ⊗ P') fᵢ 1` at the factors (`k8Flat⁻¹`), the merge `Mg` of `U_{P⊗P'} ⊗ (fᵢ ⊗ 1)` into
`U ⊗ (w.eval ⊗ 1)`. -/
theorem extractK8Gen :
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ cR) (whiskerRightIso (k8Gen (P ⊗ P') w.eval R') ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ cR) (whiskerLeftIso (assocInv (P ⊗ P') R R') (whiskerRightIso (splitLeftRight (P ⊗ P') R' w) ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ cR) (whiskerRightIso (k8Flat (P ⊗ P') w R').symm ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ cR) (whiskerRightIso (splitRightLeft (P ⊗ P') R' w).symm (assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv,
    k8Gen_eval_hom, comp_whiskerRight, whiskerLeft_comp, Category.id_comp, Category.comp_id]
  bicategory

/-- The group (k4)-(k7) of `kappaLower` (`lunitInvTensor`, `k5`, `k6`, `unitBlockMerge`) as ONE cell on the three leading factors:
`C'_R ⊙ (L•_R ⊗ 1) ⊙ ((C'_P ⊗ U_R) ⊗ 1) ≅ L•_I ⊙ (C'_P ⊗ C'_R) ⊙ a•_{P⊗P',R,R'}` — the coevaluation `C'_P` brought beside `C'_R`. It
acts on no factor of the box, so it commutes with every cell on the box (`extractUnitsGen`); `kappaLower`'s (k4)-(k7) are this cell
whiskered by the rest of the word (`unitsWhiskerGen`). -/
def coevBesideGen : cR ≫ (lunitInv R ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≅ lunitInv (unitObj B) ≫ (cP ⊗ₘ cR) ≫ assocInv (P ⊗ P') R R' :=
  whiskerLeftIso cR (whiskerRightIso (lunitInvTensor R R') ((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerRightIso (lunitInvNaturalityWeak cR) (assocInv (unitObj B) R R' ≫ ((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ cR) (k6Gen cP R R')) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge cP cR) (assocInv (P ⊗ P') R R')) ≪⊗≫ Iso.refl _

variable {x x' : ((P ⊗ P') ⊗ R) ⊗ R' ⟶ ((P ⊗ P') ⊗ P) ⊗ R'}

/-- (k4)-(k7) of `coevExtract cR cP _` with the box factor `y` (merged or split), whiskered as `kappaLower` whiskers them, are
`coevBeside` whiskered by `y ⊙ (closing word of P) ⊙ (Q ⊗ 1) ⊙ b ⊙ E'_R`. -/
theorem unitsWhiskerGen (y : ((P ⊗ P') ⊗ R) ⊗ R' ⟶ ((P ⊗ P') ⊗ P) ⊗ R') :
    whiskerLeftIso cR (whiskerRightIso (lunitInvTensor R R') (((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ y ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerRightIso (lunitInvNaturalityWeak cR) (assocInv (unitObj B) R R' ≫ ((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ y ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ cR) (whiskerRightIso (k6Gen cP R R') (y ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge cP cR) (assocInv (P ⊗ P') R R' ≫ y ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) =
      Iso.refl _ ≪⊗≫ whiskerRightIso (coevBesideGen cR cP) (y ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [coevBesideGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, comp_whiskerRight, whiskerLeft_comp, Category.id_comp, Category.comp_id]
  bicategory

/-- A cell `m : x ≅ x'` on the box factor, placed after (k3) (as the merge `M₃`, inverted) and before (k8) (as the split `J₃₈`),
passes the group (k4)-(k7), which acts on the factors before it, and cancels: (k4)-(k7) over the merged factor `x` equal
(k4)-(k7) over the split factor `x'` (one `whisker_exchange` with `coevBeside`). -/
theorem extractUnitsGen (m : x ≅ x') :
    whiskerLeftIso cR (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 R') (whiskerLeftIso ((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') (whiskerRightIso m.symm ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫ whiskerLeftIso cR (whiskerRightIso (lunitInvTensor R R') (((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ x ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerRightIso (lunitInvNaturalityWeak cR) (assocInv (unitObj B) R R' ≫ ((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ x ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ cR) (whiskerRightIso (k6Gen cP R R') (x ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge cP cR) (assocInv (P ⊗ P') R R' ≫ x ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ cR) (whiskerLeftIso (assocInv (P ⊗ P') R R') (whiskerRightIso m ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso cR (whiskerRightIso (lunitInvTensor R R') (((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ x' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerRightIso (lunitInvNaturalityWeak cR) (assocInv (unitObj B) R R' ≫ ((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ x' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ cR) (whiskerRightIso (k6Gen cP R R') (x' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge cP cR) (assocInv (P ⊗ P') R R' ≫ x' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.id_comp, Category.comp_id]
  calc _ = ⊗𝟙.hom ≫ ((cR ≫ (lunitInv R ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) ◁ (m.inv ▷ ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≫ (coevBesideGen cR cP).hom ▷ (x ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≫
        (lunitInv (unitObj B) ≫ (cP ⊗ₘ cR) ≫ assocInv (P ⊗ P') R R') ◁ (m.hom ▷ ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≫ ⊗𝟙.hom := by
        simp only [coevBesideGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, comp_whiskerRight, whiskerLeft_comp, Category.id_comp, Category.comp_id]
        bicategory
    _ = ⊗𝟙.hom ≫ ((coevBesideGen cR cP).hom ▷ (x' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ≫ (lunitInv (unitObj B) ≫ (cP ⊗ₘ cR) ≫ assocInv (P ⊗ P') R R') ◁ (m.inv ▷ ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≫
        (lunitInv (unitObj B) ≫ (cP ⊗ₘ cR) ≫ assocInv (P ⊗ P') R R') ◁ (m.hom ▷ ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≫ ⊗𝟙.hom := by rw [whisker_exchange]
    _ = ⊗𝟙.hom ≫ (coevBesideGen cR cP).hom ▷ (x' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ≫ ⊗𝟙.hom := by
        simp only [Category.assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
          whiskerLeft_id, Category.id_comp]
    _ = _ := by
        simp only [coevBesideGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, comp_whiskerRight, whiskerLeft_comp, Category.id_comp, Category.comp_id]
        bicategory

/-- The cells (k2)-(k8) of `coevExtract cR cP w.eval`, glued as `kappaLower` glues them, with (k2), (k3), (k8) flattened at the
factors of `w` (`extractK2Gen`, `extractK3Gen`, `extractK8Gen`): the interface pairs are left in place — `J₂₃.symm ≪≫ J₂₃` (the merge after (k2) and
the split before (k3)), and the merge `M₃` after (k3) and the split `J₃₈` before (k8) around the group (k4)-(k7). Pure coherence. -/
theorem extractAssemblyGen :
    whiskerLeftIso cR (whiskerRightIso (k2Gen R' w.eval) (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerLeftIso cR (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 R') (whiskerRightIso (k3Gen cP w.eval R') ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫ whiskerLeftIso cR (whiskerRightIso (lunitInvTensor R R') (((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ w.eval) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerRightIso (lunitInvNaturalityWeak cR) (assocInv (unitObj B) R R' ≫ ((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ w.eval) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ cR) (whiskerRightIso (k6Gen cP R R') (((𝟙 (P ⊗ P') ⊗ₘ w.eval) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge cP cR) (assocInv (P ⊗ P') R R' ≫ ((𝟙 (P ⊗ P') ⊗ₘ w.eval) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ cR) (whiskerRightIso (k8Gen (P ⊗ P') w.eval R') ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso cR (whiskerRightIso (splitRight R' w) ((lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerLeftIso cR (whiskerRightIso (k2Flat R' w) (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ ((whiskerLeftIso cR (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 R') (whiskerRightIso (splitLeftRight (unitObj B) R' w) (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))).symm ≪≫ whiskerLeftIso cR (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 R') (whiskerRightIso (splitLeftRight (unitObj B) R' w) (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫ whiskerLeftIso cR (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 R') (whiskerRightIso (k3Flat cP w R') ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
        (whiskerLeftIso cR (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 R') (whiskerLeftIso ((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') (whiskerRightIso (splitLeftRight (P ⊗ P') R' w).symm ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)))) ≪⊗≫ whiskerLeftIso cR (whiskerRightIso (lunitInvTensor R R') (((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ w.eval) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerRightIso (lunitInvNaturalityWeak cR) (assocInv (unitObj B) R R' ≫ ((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ w.eval) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ cR) (whiskerRightIso (k6Gen cP R R') (((𝟙 (P ⊗ P') ⊗ₘ w.eval) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge cP cR) (assocInv (P ⊗ P') R R' ≫ ((𝟙 (P ⊗ P') ⊗ₘ w.eval) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ cR) (whiskerLeftIso (assocInv (P ⊗ P') R R') (whiskerRightIso (splitLeftRight (P ⊗ P') R' w) ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))))) ≪⊗≫
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ cR) (whiskerRightIso (k8Flat (P ⊗ P') w R').symm ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ cR) (whiskerRightIso (splitRightLeft (P ⊗ P') R' w).symm (assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫ Iso.refl _ := by
  rw [extractK2Gen, extractK3Gen, extractK8Gen]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.id_comp, Category.comp_id]
  bicategory

/-- PART A, the P-pair's coevaluation to the front at the factors of the box `w.eval`: the cells (k2)-(k8) of
`coevExtract cR cP w.eval` equal the split of `w.eval ⊗ 1` (`splitRight`, = (w1) at the word), the flattened (k2) cells
(`k2Flat`), the flattened (k3) cells (`k3Flat`), the group (k4)-(k7) over the SPLIT box (`wordLR`), the flattened (k8) cells
(`k8Flat⁻¹`) and the merge of `U ⊗ (fᵢ ⊗ 1)` into `U ⊗ (w.eval ⊗ 1)` (`splitRightLeft⁻¹`) — CELL_ORDER.md §1a. -/
theorem extractSortedGen :
    whiskerLeftIso cR (whiskerRightIso (k2Gen R' w.eval) (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerLeftIso cR (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 R') (whiskerRightIso (k3Gen cP w.eval R') ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫ whiskerLeftIso cR (whiskerRightIso (lunitInvTensor R R') (((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ w.eval) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerRightIso (lunitInvNaturalityWeak cR) (assocInv (unitObj B) R R' ≫ ((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ ((𝟙 (P ⊗ P') ⊗ₘ w.eval) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ cR) (whiskerRightIso (k6Gen cP R R') (((𝟙 (P ⊗ P') ⊗ₘ w.eval) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge cP cR) (assocInv (P ⊗ P') R R' ≫ ((𝟙 (P ⊗ P') ⊗ₘ w.eval) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ cR) (whiskerRightIso (k8Gen (P ⊗ P') w.eval R') ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso cR (whiskerRightIso (splitRight R' w) ((lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerLeftIso cR (whiskerRightIso (k2Flat R' w) (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerLeftIso cR (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 R') (whiskerRightIso (k3Flat cP w R') ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫
        whiskerLeftIso cR (whiskerRightIso (lunitInvTensor R R') (((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ wordLR (P ⊗ P') R' w ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫ whiskerRightIso (lunitInvNaturalityWeak cR) (assocInv (unitObj B) R R' ≫ ((cP ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ wordLR (P ⊗ P') R' w ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ cR) (whiskerRightIso (k6Gen cP R R') (wordLR (P ⊗ P') R' w ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge cP cR) (assocInv (P ⊗ P') R R' ≫ wordLR (P ⊗ P') R' w ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail)) ≪⊗≫
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ cR) (whiskerRightIso (k8Flat (P ⊗ P') w R').symm ((assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (cP ⊗ₘ cR) (whiskerRightIso (splitRightLeft (P ⊗ P') R' w).symm (assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail))) ≪⊗≫ Iso.refl _ := by
  rw [extractAssemblyGen, Iso.symm_self_id, extractUnitsGen]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.id_comp, Category.comp_id]
  bicategory

end Cattrace.MonoidalBicategory
