import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevGenMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsFlat

/-!
# The coevaluation extraction at a composite box, flattened at the factors (G1°, step (B1°); generic twins of hand MF's `SortTopUpperPrefix`)

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su), step (B°) of its proof: the mirror, under the design's dictionary
(CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's `SortBotLevelsCoevPrefix` (8345611b), generated from the
landed text by `gen/gen_b1.py` (statements, the Iso body and the proofs by the token mirror: `k2Gen R' ↦ k2MirrorGen R'`, `k3Gen cP · R' ↦
k3MirrorGen R' cP ·`, `k6Gen cP R R' ↦ k16Gen R' R cP`, `k8Gen (P ⊗ P') · R' ↦ k8MirrorGen R' · (P' ⊗ P)`, `lunitInvTensor R R' ↦ runitInvTensor R' R`,
`unitBlockMerge cP cR ↦ blockUnitMerge cR cP`, `lunitInvNaturalityWeak ↦ runitInvNaturalityWeak`; the kit's words and splits `wordR/splitRight ↦
wordL/splitLeft`, `wordLR Z W ↦ wordRL W Z`, `splitLeftRight Z W ↦ splitRightLeft W Z` (and conversely); the flattened families `k2Flat W ↦
k2MirrorFlat W`, `k3Flat C w W ↦ k3MirrorFlat W C w`, `k8Flat Z w W ↦ k8MirrorFlat W w Z` and their evaluation lemmas `k*Gen_eval_hom ↦
k*MirrorGen_eval_hom`; tensor factors reversed throughout). `coevExtractMirror cR cP w.eval` — `kappaMirror`'s (k2°)-(k8°) at the composite box
`w.eval` of a bracketed word `w : Word R P` — equals the split of `1 ⊗ w.eval` (`splitLeft`), the cells `k2MirrorGen`/`k3MirrorGen` at the
factors (`k2MirrorFlat`, `k3MirrorFlat`), the group (k4°)-(k7°) over the SPLIT box, the cells `k8MirrorGen` at the factors (`k8MirrorFlat⁻¹`) and
the merge `splitLeftRight⁻¹` of the slot factors. Hand MF's landed `SortTopUpperPrefix` (`prefixK2Mirror` … `prefixSortedMirror`) is the
INSTANCE of these statements at the data `dR dP` (`cR ↦ dR.coev`, `R' ↦ dR.dual`, `cP ↦ dP.coev`, `eP ↦ dP.ev`, `P' ↦ dP.dual`, the tail
`(1 ⊗ Q) ⊙ b ⊙ E'_R`), as MS's `SortTopPrefix` is of lv's module; it is the reference for the proof shapes (the same `k*MirrorGen_eval_hom`,
one `whisker_exchange`, `Iso.symm_self_id`), but being datum-bound it covers none of the generic twins, so nothing is cited from it.
The prose of the declaration docstrings is lv's read through the name dictionary.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {R R' P P' V : B}
  (cR : unitObj B ⟶ R' ⊗ R) (cP : unitObj B ⟶ P' ⊗ P) (eP : P ⊗ P' ⟶ unitObj B) (tail : R' ⊗ P ⟶ V) (w : Word R P)

/-- Mirror of `extractK2Gen` (`SortBotLevelsCoevPrefix`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (k2°) of `coevExtractMirror cR cP w.eval` under `C'_R`, flattened: the tensorators splitting `w.eval ⊗ 1` (under `C'_R`, suffix
`(R•_P ⊗ 1) ⊙ …`), the cells `k2MirrorGen 1 fᵢ` at the factors (`k2MirrorFlat`), and the tensorators merging `((U_I ⊗ fᵢ) ⊗ 1)` back, written
as the inverse of (k3°)'s leading split `J₂₃` (under `C'_R ⊙ (L•_R ⊗ 1)`, suffix (k2°)'s) so that the two cancel in `kappaMirror`. -/
theorem extractK2GenMirror :
    whiskerLeftIso cR (whiskerRightIso (k2MirrorGen R' w.eval) ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) =
      Iso.refl _ ≪⊗≫
      whiskerLeftIso cR (whiskerRightIso (splitLeft R' w) ((𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫
      whiskerLeftIso cR (whiskerRightIso (k2MirrorFlat R' w) ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫
      (whiskerLeftIso cR (whiskerLeftIso (𝟙 R' ⊗ₘ runitInv R) (whiskerRightIso (splitRightLeft R' (unitObj B) w) ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))).symm ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_hom, k2MirrorGen_eval_hom, comp_whiskerRight, whiskerLeft_comp, Category.id_comp, Category.comp_id]
  bicategory

/-- Mirror of `extractK3Gen` (`SortBotLevelsCoevPrefix`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (k3°) of `coevExtractMirror cR cP w.eval` under `C'_R ⊙ (L•_R ⊗ 1)`, flattened: the split `J₂₃`, the cells `k3MirrorGen C'_P fᵢ 1` at the
factors (`k3MirrorFlat`), the merge `M₃` of `((U_{P⊗P'} ⊗ fᵢ) ⊗ 1)` under `C'_R ⊙ (L•_R ⊗ 1) ⊙ ((C'_P ⊗ U_R) ⊗ 1)`. -/
theorem extractK3GenMirror :
    whiskerLeftIso cR (whiskerLeftIso (𝟙 R' ⊗ₘ runitInv R) (whiskerRightIso (k3MirrorGen R' cP w.eval) ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) =
      Iso.refl _ ≪⊗≫
      whiskerLeftIso cR (whiskerLeftIso (𝟙 R' ⊗ₘ runitInv R) (whiskerRightIso (splitRightLeft R' (unitObj B) w) ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
      whiskerLeftIso cR (whiskerLeftIso (𝟙 R' ⊗ₘ runitInv R) (whiskerRightIso (k3MirrorFlat R' cP w) ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
      whiskerLeftIso cR (whiskerLeftIso (𝟙 R' ⊗ₘ runitInv R) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP)) (whiskerRightIso (splitRightLeft R' (P' ⊗ P) w).symm ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))) ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, k3MirrorGen_eval_hom, comp_whiskerRight, whiskerLeft_comp, Category.id_comp, Category.comp_id]
  bicategory

/-- Mirror of `extractK8Gen` (`SortBotLevelsCoevPrefix`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (k8°) of `coevExtractMirror cR cP w.eval` under `R•_I ⊙ (C'_P ⊗ C'_R)`, flattened: the split `J₃₈` of `((U_{P⊗P'} ⊗ w.eval) ⊗ 1)`
under `a`, the cells `k8MirrorGen (P ⊗ P') fᵢ 1` at the factors (`k8MirrorFlat⁻¹`), the merge `Mg` of `U_{P⊗P'} ⊗ (fᵢ ⊗ 1)` into
`U ⊗ (w.eval ⊗ 1)`. -/
theorem extractK8GenMirror :
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cP) (whiskerRightIso (k8MirrorGen R' w.eval (P' ⊗ P)) ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) =
      Iso.refl _ ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cP) (whiskerLeftIso (assoc R' R (P' ⊗ P)) (whiskerRightIso (splitRightLeft R' (P' ⊗ P) w) ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cP) (whiskerRightIso (k8MirrorFlat R' w (P' ⊗ P)).symm ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cP) (whiskerRightIso (splitLeftRight R' (P' ⊗ P) w).symm (assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, k8MirrorGen_eval_hom, comp_whiskerRight, whiskerLeft_comp, Category.id_comp, Category.comp_id]
  bicategory

/-- Mirror of `coevBesideGen` (`SortBotLevelsCoevPrefix`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The group (k4°)-(k7°) of `kappaMirror` (`runitInvTensor`, `k5Mirror`, `k6Mirror`, `unitBlockMerge`) as ONE cell on the three leading factors:
`C'_R ⊙ (L•_R ⊗ 1) ⊙ ((C'_P ⊗ U_R) ⊗ 1) ≅ R•_I ⊙ (C'_P ⊗ C'_R) ⊙ a_{P⊗P',R,R'}` — the coevaluation `C'_P` brought beside `C'_R`. It
acts on no factor of the box, so it commutes with every cell on the box (`extractUnitsGenMirror`); `kappaMirror`'s (k4°)-(k7°) are this cell
whiskered by the rest of the word (`unitsWhiskerGenMirror`). -/
def coevBesideGenMirror :
    cR ≫ (𝟙 R' ⊗ₘ runitInv R) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP)) ≅
      runitInv (unitObj B) ≫ (cR ⊗ₘ cP) ≫ assoc R' R (P' ⊗ P) :=
  whiskerLeftIso cR (whiskerRightIso (runitInvTensor R' R) (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP))) ≪⊗≫
    whiskerRightIso (runitInvNaturalityWeak cR) (assoc R' R (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ 𝟙 (unitObj B)) (k16Gen R' R cP)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge cR cP) (assoc R' R (P' ⊗ P))) ≪⊗≫
    Iso.refl _

variable {x x' : R' ⊗ (R ⊗ (P' ⊗ P)) ⟶ R' ⊗ (P ⊗ (P' ⊗ P))}

/-- Mirror of `unitsWhiskerGen` (`SortBotLevelsCoevPrefix`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (k4°)-(k7°) of `coevExtractMirror cR cP _` with the box factor `y` (merged or split), whiskered as `kappaMirror` whiskers them, are
`coevBeside` whiskered by `y ⊙ (closing word of P) ⊙ (Q ⊗ 1) ⊙ b ⊙ E'_R`. -/
theorem unitsWhiskerGenMirror (y : R' ⊗ (R ⊗ (P' ⊗ P)) ⟶ R' ⊗ (P ⊗ (P' ⊗ P))) :
    whiskerLeftIso cR (whiskerRightIso (runitInvTensor R' R) ((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP)) ≫ y ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫ whiskerRightIso (runitInvNaturalityWeak cR) (assoc R' R (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP)) ≫ y ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (k16Gen R' R cP) (y ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge cR cP) (assoc R' R (P' ⊗ P) ≫ y ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) =
      Iso.refl _ ≪⊗≫
      whiskerRightIso (coevBesideGenMirror cR cP) (y ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [coevBesideGenMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight, Category.id_comp, Category.comp_id]
  bicategory

/-- Mirror of `extractUnitsGen` (`SortBotLevelsCoevPrefix`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). A cell `m : x ≅ x'` on the box factor, placed after (k3°) (as the merge `M₃`, inverted) and before (k8°) (as the split `J₃₈`),
passes the group (k4°)-(k7°), which acts on the factors before it, and cancels: (k4°)-(k7°) over the merged factor `x` equal
(k4°)-(k7°) over the split factor `x'` (one `whisker_exchange` with `coevBeside`). -/
theorem extractUnitsGenMirror (m : x ≅ x') :
    whiskerLeftIso cR (whiskerLeftIso (𝟙 R' ⊗ₘ runitInv R) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP)) (whiskerRightIso m.symm ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))) ≪⊗≫ whiskerLeftIso cR (whiskerRightIso (runitInvTensor R' R) ((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP)) ≫ x ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫ whiskerRightIso (runitInvNaturalityWeak cR) (assoc R' R (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP)) ≫ x ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (k16Gen R' R cP) (x ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge cR cP) (assoc R' R (P' ⊗ P) ≫ x ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cP) (whiskerLeftIso (assoc R' R (P' ⊗ P)) (whiskerRightIso m ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))) =
      Iso.refl _ ≪⊗≫
      whiskerLeftIso cR (whiskerRightIso (runitInvTensor R' R) ((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP)) ≫ x' ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫
      whiskerRightIso (runitInvNaturalityWeak cR) (assoc R' R (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP)) ≫ x' ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (k16Gen R' R cP) (x' ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge cR cP) (assoc R' R (P' ⊗ P) ≫ x' ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id]
  calc _ = ⊗𝟙.hom ≫ ((cR ≫ (𝟙 R' ⊗ₘ runitInv R) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP))) ◁ (m.inv ▷ ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≫ (coevBesideGenMirror cR cP).hom ▷ (x ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≫ (runitInv (unitObj B) ≫ (cR ⊗ₘ cP) ≫ assoc R' R (P' ⊗ P)) ◁ (m.hom ▷ ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≫ ⊗𝟙.hom := by
        simp only [coevBesideGenMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight, Category.comp_id]
        bicategory
    _ = ⊗𝟙.hom ≫ ((coevBesideGenMirror cR cP).hom ▷ (x' ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) ≫ (runitInv (unitObj B) ≫ (cR ⊗ₘ cP) ≫ assoc R' R (P' ⊗ P)) ◁ (m.inv ▷ ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≫ (runitInv (unitObj B) ≫ (cR ⊗ₘ cP) ≫ assoc R' R (P' ⊗ P)) ◁ (m.hom ▷ ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≫ ⊗𝟙.hom := by rw [whisker_exchange]
    _ = ⊗𝟙.hom ≫ (coevBesideGenMirror cR cP).hom ▷ (x' ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) ≫ ⊗𝟙.hom := by
        simp only [Category.assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]
    _ = _ := by
        simp only [coevBesideGenMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight, Category.comp_id]
        bicategory

/-- Mirror of `extractAssemblyGen` (`SortBotLevelsCoevPrefix`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The cells (k2°)-(k8°) of `coevExtractMirror cR cP w.eval`, glued as `kappaMirror` glues them, with (k2°), (k3°), (k8°) flattened at the
factors of `w` (`extractK2GenMirror`, `extractK3GenMirror`, `extractK8GenMirror`): the interface pairs are left in place — `J₂₃.symm ≪≫ J₂₃` (the merge after (k2°) and
the split before (k3°)), and the merge `M₃` after (k3°) and the split `J₃₈` before (k8°) around the group (k4°)-(k7°). Pure coherence. -/
theorem extractAssemblyGenMirror :
    whiskerLeftIso cR (whiskerRightIso (k2MirrorGen R' w.eval) ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫ whiskerLeftIso cR (whiskerLeftIso (𝟙 R' ⊗ₘ runitInv R) (whiskerRightIso (k3MirrorGen R' cP w.eval) ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫ whiskerLeftIso cR (whiskerRightIso (runitInvTensor R' R) ((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ (w.eval ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫ whiskerRightIso (runitInvNaturalityWeak cR) (assoc R' R (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ (w.eval ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (k16Gen R' R cP) ((𝟙 R' ⊗ₘ (w.eval ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge cR cP) (assoc R' R (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ (w.eval ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cP) (whiskerRightIso (k8MirrorGen R' w.eval (P' ⊗ P)) ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) =
      Iso.refl _ ≪⊗≫
      whiskerLeftIso cR (whiskerRightIso (splitLeft R' w) ((𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫
      whiskerLeftIso cR (whiskerRightIso (k2MirrorFlat R' w) ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫
      ((whiskerLeftIso cR (whiskerLeftIso (𝟙 R' ⊗ₘ runitInv R) (whiskerRightIso (splitRightLeft R' (unitObj B) w) ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))).symm ≪≫ whiskerLeftIso cR (whiskerLeftIso (𝟙 R' ⊗ₘ runitInv R) (whiskerRightIso (splitRightLeft R' (unitObj B) w) ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))) ≪⊗≫
      whiskerLeftIso cR (whiskerLeftIso (𝟙 R' ⊗ₘ runitInv R) (whiskerRightIso (k3MirrorFlat R' cP w) ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
      (whiskerLeftIso cR (whiskerLeftIso (𝟙 R' ⊗ₘ runitInv R) (whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP)) (whiskerRightIso (splitRightLeft R' (P' ⊗ P) w).symm ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)))) ≪⊗≫ whiskerLeftIso cR (whiskerRightIso (runitInvTensor R' R) ((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ (w.eval ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫ whiskerRightIso (runitInvNaturalityWeak cR) (assoc R' R (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ (w.eval ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (k16Gen R' R cP) ((𝟙 R' ⊗ₘ (w.eval ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge cR cP) (assoc R' R (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ (w.eval ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cP) (whiskerLeftIso (assoc R' R (P' ⊗ P)) (whiskerRightIso (splitRightLeft R' (P' ⊗ P) w) ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cP) (whiskerRightIso (k8MirrorFlat R' w (P' ⊗ P)).symm ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cP) (whiskerRightIso (splitLeftRight R' (P' ⊗ P) w).symm (assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
      Iso.refl _ := by
  rw [extractK2GenMirror, extractK3GenMirror, extractK8GenMirror]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_hom, Category.id_comp, Category.comp_id]
  bicategory

/-- Mirror of `extractSortedGen` (`SortBotLevelsCoevPrefix`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). PART A, the P-pair's coevaluation to the front at the factors of the box `w.eval`: the cells (k2°)-(k8°) of
`coevExtractMirror cR cP w.eval` equal the split of `w.eval ⊗ 1` (`splitLeft`, = (w1Mirror) at the word), the flattened (k2°) cells
(`k2MirrorFlat`), the flattened (k3°) cells (`k3MirrorFlat`), the group (k4°)-(k7°) over the SPLIT box (`wordRL`), the flattened (k8°) cells
(`k8MirrorFlat⁻¹`) and the merge of `U ⊗ (fᵢ ⊗ 1)` into `U ⊗ (w.eval ⊗ 1)` (`splitLeftRight⁻¹`) — CELL_ORDER.md §1a. -/
theorem extractSortedGenMirror :
    whiskerLeftIso cR (whiskerRightIso (k2MirrorGen R' w.eval) ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫ whiskerLeftIso cR (whiskerLeftIso (𝟙 R' ⊗ₘ runitInv R) (whiskerRightIso (k3MirrorGen R' cP w.eval) ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫ whiskerLeftIso cR (whiskerRightIso (runitInvTensor R' R) ((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ (w.eval ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫ whiskerRightIso (runitInvNaturalityWeak cR) (assoc R' R (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ (w.eval ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (k16Gen R' R cP) ((𝟙 R' ⊗ₘ (w.eval ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge cR cP) (assoc R' R (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ (w.eval ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cP) (whiskerRightIso (k8MirrorGen R' w.eval (P' ⊗ P)) ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) =
      Iso.refl _ ≪⊗≫
      whiskerLeftIso cR (whiskerRightIso (splitLeft R' w) ((𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫
      whiskerLeftIso cR (whiskerRightIso (k2MirrorFlat R' w) ((𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫
      whiskerLeftIso cR (whiskerLeftIso (𝟙 R' ⊗ₘ runitInv R) (whiskerRightIso (k3MirrorFlat R' cP w) ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
      whiskerLeftIso cR (whiskerRightIso (runitInvTensor R' R) ((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP)) ≫ wordRL R' (P' ⊗ P) w ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫
      whiskerRightIso (runitInvNaturalityWeak cR) (assoc R' R (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cP)) ≫ wordRL R' (P' ⊗ P) w ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (k16Gen R' R cP) (wordRL R' (P' ⊗ P) w ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge cR cP) (assoc R' R (P' ⊗ P) ≫ wordRL R' (P' ⊗ P) w ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail)) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cP) (whiskerRightIso (k8MirrorFlat R' w (P' ⊗ P)).symm ((𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (cR ⊗ₘ cP) (whiskerRightIso (splitLeftRight R' (P' ⊗ P) w).symm (assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail))) ≪⊗≫
      Iso.refl _ := by
  rw [extractAssemblyGenMirror, Iso.symm_self_id, extractUnitsGenMirror]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id]
  bicategory

end Cattrace.MonoidalBicategory
