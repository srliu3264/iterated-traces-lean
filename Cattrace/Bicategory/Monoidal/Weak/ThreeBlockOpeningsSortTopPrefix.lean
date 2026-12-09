import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.LowerLevels
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitGenericCells

/-!
# Sorting the top opening, Part A: the P-pair's coevaluation to the front at the factors of the box (DRAFT, hand MS)

`lem_three_block_openings_sort_top`, step S2 at the composite box `F = M ⊙ (T_S ⊙ N)` of `kappaTop = kappaLower dR dP F Q`:
the cells (k2), (k3), (k8) of `kappaLower` at `F`, in `kappaLower`'s whiskering, are the flattened families `k2Cells`, `k3Cells`,
`k8Cells` (`KappaGenericCellsComp`) at the bracketed word `w` with `w.eval = F`, i.e. the cells at the seven factors with the
tensorators collected at the two ends (`CompCells.cell_eval_hom`). Stated for ANY word `w : Word R P` (the sorting instantiates
`w` with the tree of `M ⊙ (T_S ⊙ N)`), glued by `≪⊗≫` as `kappaLower` and bc's level isomorphisms glue theirs.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R P : B}
  (dR : ShadowDatum .lower R) (dP : ShadowDatum .lower P) (Q : P ⟶ R) (w : Word R P)

/-- (k2) of `kappaLower dR dP w.eval Q` under `C'_R`, flattened: the tensorators splitting `w.eval ⊗ 1` (under `C'_R`, suffix
`(L•_P ⊗ 1) ⊙ …`), the cells `k2Gen 1 fᵢ` at the factors (`k2Flat`), and the tensorators merging `((U_I ⊗ fᵢ) ⊗ 1)` back, written
as the inverse of (k3)'s leading split `J₂₃` (under `C'_R ⊙ (L•_R ⊗ 1)`, suffix (k2)'s) so that the two cancel in `kappaLower`. -/
theorem prefixK2 :
    whiskerLeftIso dR.coev (whiskerRightIso (k2 dR w.eval) (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (splitRight dR.dual w) ((lunitInv P ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (k2Flat dR.dual w) (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫ (whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (splitLeftRight (unitObj B) dR.dual w) (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))).symm ≪⊗≫ Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv,
    k2_eq_k2Gen, k2Gen_eval_hom, comp_whiskerRight, whiskerLeft_comp, Category.id_comp, Category.comp_id]
  bicategory

/-- (k3) of `kappaLower dR dP w.eval Q` under `C'_R ⊙ (L•_R ⊗ 1)`, flattened: the split `J₂₃`, the cells `k3Gen C'_P fᵢ 1` at the
factors (`k3Flat`), the merge `M₃` of `((U_{P⊗P'} ⊗ fᵢ) ⊗ 1)` under `C'_R ⊙ (L•_R ⊗ 1) ⊙ ((C'_P ⊗ U_R) ⊗ 1)`. -/
theorem prefixK3 :
    whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3 dR dP w.eval) ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (splitLeftRight (unitObj B) dR.dual w) (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫ whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3Flat dP.coev w dR.dual) ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫ whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso ((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (splitLeftRight (P ⊗ dP.dual) dR.dual w).symm ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv,
    k3_eq_k3Gen, k3Gen_eval_hom, comp_whiskerRight, whiskerLeft_comp, Category.id_comp, Category.comp_id]
  bicategory

/-- (k8) of `kappaLower dR dP w.eval Q` under `L•_I ⊙ (C'_P ⊗ C'_R)`, flattened: the split `J₃₈` of `((U_{P⊗P'} ⊗ w.eval) ⊗ 1)`
under `a•`, the cells `k8Gen (P ⊗ P') fᵢ 1` at the factors (`k8Flat⁻¹`), the merge `Mg` of `U_{P⊗P'} ⊗ (fᵢ ⊗ 1)` into
`U ⊗ (w.eval ⊗ 1)`. -/
theorem prefixK8 :
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dR.coev) (whiskerRightIso (k8 dR dP w.eval) ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dR.coev) (whiskerLeftIso (assocInv (P ⊗ dP.dual) R dR.dual) (whiskerRightIso (splitLeftRight (P ⊗ dP.dual) dR.dual w) ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dR.coev) (whiskerRightIso (k8Flat (P ⊗ dP.dual) w dR.dual).symm ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dR.coev) (whiskerRightIso (splitRightLeft (P ⊗ dP.dual) dR.dual w).symm (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv,
    k8_eq_k8Gen, k8Gen_eval_hom, comp_whiskerRight, whiskerLeft_comp, Category.id_comp, Category.comp_id]
  bicategory

/-- The group (k4)-(k7) of `kappaLower` (`lunitInvTensor`, `k5`, `k6`, `unitBlockMerge`) as ONE cell on the three leading factors:
`C'_R ⊙ (L•_R ⊗ 1) ⊙ ((C'_P ⊗ U_R) ⊗ 1) ≅ L•_I ⊙ (C'_P ⊗ C'_R) ⊙ a•_{P⊗P',R,R'}` — the coevaluation `C'_P` brought beside `C'_R`. It
acts on no factor of the box, so it commutes with every cell on the box (`prefixUnits`); `kappaLower`'s (k4)-(k7) are this cell
whiskered by the rest of the word (`units_whisker`). -/
def coevBeside : dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≅ lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev) ≫ assocInv (P ⊗ dP.dual) R dR.dual :=
  whiskerLeftIso dR.coev (whiskerRightIso (lunitInvTensor R dR.dual) ((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≪⊗≫
    whiskerRightIso (k5 dR) (assocInv (unitObj B) R dR.dual ≫ ((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev) (k6 dR dP)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dP.coev dR.coev) (assocInv (P ⊗ dP.dual) R dR.dual)) ≪⊗≫ Iso.refl _

variable {x x' : ((P ⊗ dP.dual) ⊗ R) ⊗ dR.dual ⟶ ((P ⊗ dP.dual) ⊗ P) ⊗ dR.dual}

/-- (k4)-(k7) of `kappaLower dR dP _ Q` with the box factor `y` (merged or split), whiskered as `kappaLower` whiskers them, are
`coevBeside` whiskered by `y ⊙ (closing word of P) ⊙ (Q ⊗ 1) ⊙ b ⊙ E'_R`. -/
theorem units_whisker (y : ((P ⊗ dP.dual) ⊗ R) ⊗ dR.dual ⟶ ((P ⊗ dP.dual) ⊗ P) ⊗ dR.dual) :
    whiskerLeftIso dR.coev (whiskerRightIso (lunitInvTensor R dR.dual) (((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ y ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫ whiskerRightIso (k5 dR) (assocInv (unitObj B) R dR.dual ≫ ((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ y ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev) (whiskerRightIso (k6 dR dP) (y ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dP.coev dR.coev) (assocInv (P ⊗ dP.dual) R dR.dual ≫ y ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
      Iso.refl _ ≪⊗≫ whiskerRightIso (coevBeside dR dP) (y ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [coevBeside, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, comp_whiskerRight, whiskerLeft_comp, Category.id_comp, Category.comp_id]
  bicategory

/-- A cell `m : x ≅ x'` on the box factor, placed after (k3) (as the merge `M₃`, inverted) and before (k8) (as the split `J₃₈`),
passes the group (k4)-(k7), which acts on the factors before it, and cancels: (k4)-(k7) over the merged factor `x` equal
(k4)-(k7) over the split factor `x'` (one `whisker_exchange` with `coevBeside`). -/
theorem prefixUnits (m : x ≅ x') :
    whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso ((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (whiskerRightIso m.symm ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (lunitInvTensor R dR.dual) (((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ x ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫ whiskerRightIso (k5 dR) (assocInv (unitObj B) R dR.dual ≫ ((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ x ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev) (whiskerRightIso (k6 dR dP) (x ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dP.coev dR.coev) (assocInv (P ⊗ dP.dual) R dR.dual ≫ x ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dR.coev) (whiskerLeftIso (assocInv (P ⊗ dP.dual) R dR.dual) (whiskerRightIso m ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (lunitInvTensor R dR.dual) (((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ x' ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫ whiskerRightIso (k5 dR) (assocInv (unitObj B) R dR.dual ≫ ((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ x' ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev) (whiskerRightIso (k6 dR dP) (x' ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dP.coev dR.coev) (assocInv (P ⊗ dP.dual) R dR.dual ≫ x' ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.id_comp, Category.comp_id]
  calc _ = ⊗𝟙.hom ≫ ((dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ◁ (m.inv ▷ ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫ (coevBeside dR dP).hom ▷ (x ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫
        (lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev) ≫ assocInv (P ⊗ dP.dual) R dR.dual) ◁ (m.hom ▷ ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫ ⊗𝟙.hom := by
        simp only [coevBeside, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, comp_whiskerRight, whiskerLeft_comp, Category.id_comp, Category.comp_id]
        bicategory
    _ = ⊗𝟙.hom ≫ ((coevBeside dR dP).hom ▷ (x' ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ (lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev) ≫ assocInv (P ⊗ dP.dual) R dR.dual) ◁ (m.inv ▷ ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≫
        (lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev) ≫ assocInv (P ⊗ dP.dual) R dR.dual) ◁ (m.hom ▷ ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫ ⊗𝟙.hom := by rw [whisker_exchange]
    _ = ⊗𝟙.hom ≫ (coevBeside dR dP).hom ▷ (x' ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ ⊗𝟙.hom := by
        simp only [Category.assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
          whiskerLeft_id, Category.id_comp]
    _ = _ := by
        simp only [coevBeside, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, comp_whiskerRight, whiskerLeft_comp, Category.id_comp, Category.comp_id]
        bicategory

/-- The cells (k2)-(k8) of `kappaLower dR dP w.eval Q`, glued as `kappaLower` glues them, with (k2), (k3), (k8) flattened at the
factors of `w` (`prefixK2`, `prefixK3`, `prefixK8`): the interface pairs are left in place — `J₂₃.symm ≪≫ J₂₃` (the merge after (k2) and
the split before (k3)), and the merge `M₃` after (k3) and the split `J₃₈` before (k8) around the group (k4)-(k7). Pure coherence. -/
theorem prefixAssembly :
    whiskerLeftIso dR.coev (whiskerRightIso (k2 dR w.eval) (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫ whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3 dR dP w.eval) ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (lunitInvTensor R dR.dual) (((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ w.eval) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫ whiskerRightIso (k5 dR) (assocInv (unitObj B) R dR.dual ≫ ((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ w.eval) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev) (whiskerRightIso (k6 dR dP) (((𝟙 (P ⊗ dP.dual) ⊗ₘ w.eval) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dP.coev dR.coev) (assocInv (P ⊗ dP.dual) R dR.dual ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ w.eval) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dR.coev) (whiskerRightIso (k8 dR dP w.eval) ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (splitRight dR.dual w) ((lunitInv P ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (k2Flat dR.dual w) (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫ ((whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (splitLeftRight (unitObj B) dR.dual w) (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))).symm ≪≫ whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (splitLeftRight (unitObj B) dR.dual w) (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≪⊗≫ whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3Flat dP.coev w dR.dual) ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
        (whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso ((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (splitLeftRight (P ⊗ dP.dual) dR.dual w).symm ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (lunitInvTensor R dR.dual) (((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ w.eval) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫ whiskerRightIso (k5 dR) (assocInv (unitObj B) R dR.dual ≫ ((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ w.eval) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev) (whiskerRightIso (k6 dR dP) (((𝟙 (P ⊗ dP.dual) ⊗ₘ w.eval) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dP.coev dR.coev) (assocInv (P ⊗ dP.dual) R dR.dual ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ w.eval) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dR.coev) (whiskerLeftIso (assocInv (P ⊗ dP.dual) R dR.dual) (whiskerRightIso (splitLeftRight (P ⊗ dP.dual) dR.dual w) ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))) ≪⊗≫
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dR.coev) (whiskerRightIso (k8Flat (P ⊗ dP.dual) w dR.dual).symm ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dR.coev) (whiskerRightIso (splitRightLeft (P ⊗ dP.dual) dR.dual w).symm (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫ Iso.refl _ := by
  rw [prefixK2, prefixK3, prefixK8]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.id_comp, Category.comp_id]
  bicategory

/-- PART A, the P-pair's coevaluation to the front at the factors of the box `w.eval`: the cells (k2)-(k8) of
`kappaLower dR dP w.eval Q` equal the split of `w.eval ⊗ 1` (`splitRight`, = (w1) at the word), the flattened (k2) cells
(`k2Flat`), the flattened (k3) cells (`k3Flat`), the group (k4)-(k7) over the SPLIT box (`wordLR`), the flattened (k8) cells
(`k8Flat⁻¹`) and the merge of `U ⊗ (fᵢ ⊗ 1)` into `U ⊗ (w.eval ⊗ 1)` (`splitRightLeft⁻¹`) — CELL_ORDER.md §1a. -/
theorem prefixSorted :
    whiskerLeftIso dR.coev (whiskerRightIso (k2 dR w.eval) (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫ whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3 dR dP w.eval) ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (lunitInvTensor R dR.dual) (((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ w.eval) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫ whiskerRightIso (k5 dR) (assocInv (unitObj B) R dR.dual ≫ ((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ w.eval) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev) (whiskerRightIso (k6 dR dP) (((𝟙 (P ⊗ dP.dual) ⊗ₘ w.eval) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dP.coev dR.coev) (assocInv (P ⊗ dP.dual) R dR.dual ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ w.eval) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dR.coev) (whiskerRightIso (k8 dR dP w.eval) ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (splitRight dR.dual w) ((lunitInv P ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (k2Flat dR.dual w) (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫ whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3Flat dP.coev w dR.dual) ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
        whiskerLeftIso dR.coev (whiskerRightIso (lunitInvTensor R dR.dual) (((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ wordLR (P ⊗ dP.dual) dR.dual w ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫ whiskerRightIso (k5 dR) (assocInv (unitObj B) R dR.dual ≫ ((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ wordLR (P ⊗ dP.dual) dR.dual w ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev) (whiskerRightIso (k6 dR dP) (wordLR (P ⊗ dP.dual) dR.dual w ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dP.coev dR.coev) (assocInv (P ⊗ dP.dual) R dR.dual ≫ wordLR (P ⊗ dP.dual) dR.dual w ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dR.coev) (whiskerRightIso (k8Flat (P ⊗ dP.dual) w dR.dual).symm ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dR.coev) (whiskerRightIso (splitRightLeft (P ⊗ dP.dual) dR.dual w).symm (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫ Iso.refl _ := by
  rw [prefixAssembly, Iso.symm_self_id, prefixUnits]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.id_comp, Category.comp_id]
  bicategory

end Cattrace.ShadowDatum
