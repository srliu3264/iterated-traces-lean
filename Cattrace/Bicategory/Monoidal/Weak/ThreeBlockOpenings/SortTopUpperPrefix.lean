import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.UpperLevels
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsFlat

/-!
# Sorting the upper top opening, Part A°: the P-pair's coevaluation to the front at the factors of the box (DRAFT, G3 hand MF for G2's claim)

The MIRROR of MS's `ThreeBlockOpeningsSortTopPrefix` (landed 95d973eb) under the dictionary of `def_shadow_functor_either_side` (the box in the slot
`U_{R'} ⊗ (−)`, `L• ↔ R•`, `a• ↔ a`, `tensorRightComp ↔ tensorLeftComp`, `unitBlockMerge ↔ blockUnitMerge`, `k_i ↔ k_iMirror`, the generic cells
`k2MirrorGen/k3MirrorGen/k8MirrorGen ↔ k2MirrorGen/k3MirrorGen/k8MirrorGen` and their flattenings of `KappaMirrorGenericCellsFlat`, `splitRight ↔ splitLeft`); part of
`lem_three_block_openings_sort_top_upper_levels`. MS's text follows (read for the upper side):

`lem_three_block_openings_sort_top_upper`, step S2° at the composite box `F = M ⊙ (T_S ⊙ N)` of `kappaTop = kappaMirror dR dP F Q`:
the cells (k2), (k3), (k8) of `kappaMirror` at `F`, in `kappaMirror`'s whiskering, are the flattened families `k2MirrorCells`, `k3MirrorCells`,
`k8MirrorCells` (`KappaMirrorGenericCellsFlat`) at the bracketed word `w` with `w.eval = F`, i.e. the cells at the seven factors with the
tensorators collected at the two ends (`CompCells.cell_eval_hom`). Stated for ANY word `w : Word R P` (the sorting instantiates
`w` with the tree of `M ⊙ (T_S ⊙ N)`), glued by `≪⊗≫` as `kappaMirror` and bc's level isomorphisms glue theirs.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R P : B}
  (dR : ShadowDatum .upper R) (dP : ShadowDatum .upper P) (Q : P ⟶ R) (w : Word R P)

/-- (k2) of `kappaMirror dR dP w.eval Q` under `C'_R`, flattened: the tensorators splitting `w.eval ⊗ 1` (under `C'_R`, suffix
`(L•_P ⊗ 1) ⊙ …`), the cells `k2MirrorGen 1 fᵢ` at the factors (`k2MirrorFlat`), and the tensorators merging `((U_I ⊗ fᵢ) ⊗ 1)` back, written
as the inverse of (k3)'s leading split `J₂₃` (under `C'_R ⊙ (L•_R ⊗ 1)`, suffix (k2)'s) so that the two cancel in `kappaMirror`. -/
theorem prefixK2Mirror :
    whiskerLeftIso dR.coev (whiskerRightIso (k2Mirror dR w.eval) ((𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (splitLeft dR.dual w) ((𝟙 dR.dual ⊗ₘ runitInv P) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (k2MirrorFlat dR.dual w) ((𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ (whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerRightIso (splitRightLeft dR.dual (unitObj B) w) ((𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))).symm ≪⊗≫ Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom,
    k2Mirror_eq_k2MirrorGen, k2MirrorGen_eval_hom, comp_whiskerRight, whiskerLeft_comp, Category.id_comp, Category.comp_id]
  bicategory

/-- (k3) of `kappaMirror dR dP w.eval Q` under `C'_R ⊙ (L•_R ⊗ 1)`, flattened: the split `J₂₃`, the cells `k3MirrorGen 1 C'_P fᵢ` at the
factors (`k3MirrorFlat`), the merge `M₃` of `((U_{P⊗P'} ⊗ fᵢ) ⊗ 1)` under `C'_R ⊙ (L•_R ⊗ 1) ⊙ ((C'_P ⊗ U_R) ⊗ 1)`. -/
theorem prefixK3Mirror :
    whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerRightIso (k3Mirror dR dP w.eval) ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerRightIso (splitRightLeft dR.dual (unitObj B) w) ((𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫ whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerRightIso (k3MirrorFlat dR.dual dP.coev w) ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫ whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) (whiskerRightIso (splitRightLeft dR.dual (dP.dual ⊗ P) w).symm ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom,
    k3Mirror_eq_k3MirrorGen, k3MirrorGen_eval_hom, comp_whiskerRight, whiskerLeft_comp, Category.id_comp, Category.comp_id]
  bicategory

/-- (k8) of `kappaMirror dR dP w.eval Q` under `L•_I ⊙ (C'_P ⊗ C'_R)`, flattened: the split `J₃₈` of `((U_{P⊗P'} ⊗ w.eval) ⊗ 1)`
under `a•`, the cells `k8MirrorGen (P ⊗ P') fᵢ 1` at the factors (`k8MirrorFlat⁻¹`), the merge `Mg` of `U_{P⊗P'} ⊗ (fᵢ ⊗ 1)` into
`U ⊗ (w.eval ⊗ 1)`. -/
theorem prefixK8Mirror :
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dP.coev) (whiskerRightIso (k8Mirror dR dP w.eval) ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dP.coev) (whiskerLeftIso (assoc dR.dual R (dP.dual ⊗ P)) (whiskerRightIso (splitRightLeft dR.dual (dP.dual ⊗ P) w) ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dP.coev) (whiskerRightIso (k8MirrorFlat dR.dual w (dP.dual ⊗ P)).symm ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dP.coev) (whiskerRightIso (splitLeftRight dR.dual (dP.dual ⊗ P) w).symm (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom,
    k8Mirror_eq_k8MirrorGen, k8MirrorGen_eval_hom, comp_whiskerRight, whiskerLeft_comp, Category.id_comp, Category.comp_id]
  bicategory

/-- The group (k4)-(k7) of `kappaMirror` (`runitInvTensor`, `k5`, `k6`, `unitBlockMerge`) as ONE cell on the three leading factors:
`C'_R ⊙ (L•_R ⊗ 1) ⊙ ((C'_P ⊗ U_R) ⊗ 1) ≅ L•_I ⊙ (C'_P ⊗ C'_R) ⊙ a•_{P⊗P',R,R'}` — the coevaluation `C'_P` brought beside `C'_R`. It
acts on no factor of the box, so it commutes with every cell on the box (`prefixUnitsMirror`); `kappaMirror`'s (k4)-(k7) are this cell
whiskered by the rest of the word (`units_whiskerMirror`). -/
def coevBesideMirror : dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≅ runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dP.coev) ≫ assoc dR.dual R (dP.dual ⊗ P) :=
  whiskerLeftIso dR.coev (whiskerRightIso (runitInvTensor dR.dual R) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev))) ≪⊗≫
    whiskerRightIso (k5Mirror dR) (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ 𝟙 (unitObj B)) (k6Mirror dR dP)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dR.coev dP.coev) (assoc dR.dual R (dP.dual ⊗ P))) ≪⊗≫ Iso.refl _

variable {x x' : dR.dual ⊗ (R ⊗ (dP.dual ⊗ P)) ⟶ dR.dual ⊗ (P ⊗ (dP.dual ⊗ P))}

/-- (k4)-(k7) of `kappaMirror dR dP _ Q` with the box factor `y` (merged or split), whiskered as `kappaMirror` whiskers them, are
`coevBesideMirror` whiskered by `y ⊙ (closing word of P) ⊙ (Q ⊗ 1) ⊙ b ⊙ E'_R`. -/
theorem units_whiskerMirror (y : dR.dual ⊗ (R ⊗ (dP.dual ⊗ P)) ⟶ dR.dual ⊗ (P ⊗ (dP.dual ⊗ P))) :
    whiskerLeftIso dR.coev (whiskerRightIso (runitInvTensor dR.dual R) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫ y ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ whiskerRightIso (k5Mirror dR) (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫ y ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (k6Mirror dR dP) (y ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dR.coev dP.coev) (assoc dR.dual R (dP.dual ⊗ P) ≫ y ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) =
      Iso.refl _ ≪⊗≫ whiskerRightIso (coevBesideMirror dR dP) (y ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [coevBesideMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    comp_whiskerRight, Category.id_comp, Category.comp_id]
  bicategory

/-- A cell `m : x ≅ x'` on the box factor, placed after (k3) (as the merge `M₃`, inverted) and before (k8) (as the split `J₃₈`),
passes the group (k4)-(k7), which acts on the factors before it, and cancels: (k4)-(k7) over the merged factor `x` equal
(k4)-(k7) over the split factor `x'` (one `whisker_exchange` with `coevBesideMirror`). -/
theorem prefixUnitsMirror (m : x ≅ x') :
    whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) (whiskerRightIso m.symm ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (runitInvTensor dR.dual R) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫ x ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ whiskerRightIso (k5Mirror dR) (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫ x ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (k6Mirror dR dP) (x ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dR.coev dP.coev) (assoc dR.dual R (dP.dual ⊗ P) ≫ x ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dP.coev) (whiskerLeftIso (assoc dR.dual R (dP.dual ⊗ P)) (whiskerRightIso m ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (runitInvTensor dR.dual R) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫ x' ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ whiskerRightIso (k5Mirror dR) (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫ x' ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (k6Mirror dR dP) (x' ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dR.coev dP.coev) (assoc dR.dual R (dP.dual ⊗ P) ≫ x' ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Category.id_comp, Category.comp_id]
  calc _ = ⊗𝟙.hom ≫ ((dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev))) ◁ (m.inv ▷ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≫ (coevBesideMirror dR dP).hom ▷ (x ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≫
        (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dP.coev) ≫ assoc dR.dual R (dP.dual ⊗ P)) ◁ (m.hom ▷ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≫ ⊗𝟙.hom := by
        simp only [coevBesideMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    comp_whiskerRight, Category.comp_id]
        bicategory
    _ = ⊗𝟙.hom ≫ ((coevBesideMirror dR dP).hom ▷ (x' ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev) ≫ (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dP.coev) ≫ assoc dR.dual R (dP.dual ⊗ P)) ◁ (m.inv ▷ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≫
        (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dP.coev) ≫ assoc dR.dual R (dP.dual ⊗ P)) ◁ (m.hom ▷ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≫ ⊗𝟙.hom := by rw [whisker_exchange]
    _ = ⊗𝟙.hom ≫ (coevBesideMirror dR dP).hom ▷ (x' ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev) ≫ ⊗𝟙.hom := by
        simp only [Category.assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
          whiskerLeft_id, Category.id_comp]
    _ = _ := by
        simp only [coevBesideMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    comp_whiskerRight, Category.comp_id]
        bicategory

/-- The cells (k2)-(k8) of `kappaMirror dR dP w.eval Q`, glued as `kappaMirror` glues them, with (k2), (k3), (k8) flattened at the
factors of `w` (`prefixK2Mirror`, `prefixK3Mirror`, `prefixK8Mirror`): the interface pairs are left in place — `J₂₃.symm ≪≫ J₂₃` (the merge after (k2) and
the split before (k3)), and the merge `M₃` after (k3) and the split `J₃₈` before (k8) around the group (k4)-(k7). Pure coherence. -/
theorem prefixAssemblyMirror :
    whiskerLeftIso dR.coev (whiskerRightIso (k2Mirror dR w.eval) ((𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerRightIso (k3Mirror dR dP w.eval) ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (runitInvTensor dR.dual R) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ (w.eval ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ whiskerRightIso (k5Mirror dR) (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ (w.eval ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (k6Mirror dR dP) ((𝟙 dR.dual ⊗ₘ (w.eval ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dR.coev dP.coev) (assoc dR.dual R (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ (w.eval ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dP.coev) (whiskerRightIso (k8Mirror dR dP w.eval) ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (splitLeft dR.dual w) ((𝟙 dR.dual ⊗ₘ runitInv P) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (k2MirrorFlat dR.dual w) ((𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ ((whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerRightIso (splitRightLeft dR.dual (unitObj B) w) ((𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))).symm ≪≫ whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerRightIso (splitRightLeft dR.dual (unitObj B) w) ((𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫ whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerRightIso (k3MirrorFlat dR.dual dP.coev w) ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
        (whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) (whiskerRightIso (splitRightLeft dR.dual (dP.dual ⊗ P) w).symm ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (runitInvTensor dR.dual R) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ (w.eval ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ whiskerRightIso (k5Mirror dR) (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ (w.eval ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (k6Mirror dR dP) ((𝟙 dR.dual ⊗ₘ (w.eval ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dR.coev dP.coev) (assoc dR.dual R (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ (w.eval ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dP.coev) (whiskerLeftIso (assoc dR.dual R (dP.dual ⊗ P)) (whiskerRightIso (splitRightLeft dR.dual (dP.dual ⊗ P) w) ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))) ≪⊗≫
        whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dP.coev) (whiskerRightIso (k8MirrorFlat dR.dual w (dP.dual ⊗ P)).symm ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dP.coev) (whiskerRightIso (splitLeftRight dR.dual (dP.dual ⊗ P) w).symm (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫ Iso.refl _ := by
  rw [prefixK2Mirror, prefixK3Mirror, prefixK8Mirror]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Category.id_comp, Category.comp_id]
  bicategory

/-- PART A, the P-pair's coevaluation to the front at the factors of the box `w.eval`: the cells (k2)-(k8) of
`kappaMirror dR dP w.eval Q` equal the split of `w.eval ⊗ 1` (`splitRight`, = (w1) at the word), the flattened (k2) cells
(`k2MirrorFlat`), the flattened (k3) cells (`k3MirrorFlat`), the group (k4)-(k7) over the SPLIT box (`wordLR`), the flattened (k8) cells
(`k8MirrorFlat⁻¹`) and the merge of `U ⊗ (fᵢ ⊗ 1)` into `U ⊗ (w.eval ⊗ 1)` (`splitRightLeft⁻¹`) — CELL_ORDER.md §1a. -/
theorem prefixSortedMirror :
    whiskerLeftIso dR.coev (whiskerRightIso (k2Mirror dR w.eval) ((𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerRightIso (k3Mirror dR dP w.eval) ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (runitInvTensor dR.dual R) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ (w.eval ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ whiskerRightIso (k5Mirror dR) (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ (w.eval ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (k6Mirror dR dP) ((𝟙 dR.dual ⊗ₘ (w.eval ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dR.coev dP.coev) (assoc dR.dual R (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ (w.eval ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dP.coev) (whiskerRightIso (k8Mirror dR dP w.eval) ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (splitLeft dR.dual w) ((𝟙 dR.dual ⊗ₘ runitInv P) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (k2MirrorFlat dR.dual w) ((𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerRightIso (k3MirrorFlat dR.dual dP.coev w) ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
        whiskerLeftIso dR.coev (whiskerRightIso (runitInvTensor dR.dual R) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫ wordRL dR.dual (dP.dual ⊗ P) w ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ whiskerRightIso (k5Mirror dR) (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫ wordRL dR.dual (dP.dual ⊗ P) w ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (k6Mirror dR dP) (wordRL dR.dual (dP.dual ⊗ P) w ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dR.coev dP.coev) (assoc dR.dual R (dP.dual ⊗ P) ≫ wordRL dR.dual (dP.dual ⊗ P) w ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
        whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dP.coev) (whiskerRightIso (k8MirrorFlat dR.dual w (dP.dual ⊗ P)).symm ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dP.coev) (whiskerRightIso (splitLeftRight dR.dual (dP.dual ⊗ P) w).symm (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫ Iso.refl _ := by
  rw [prefixAssemblyMirror, Iso.symm_self_id, prefixUnitsMirror]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Category.id_comp, Category.comp_id]
  bicategory

end Cattrace.ShadowDatum
