import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.WhiskerNatLean
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR1

/-!
# The bridge of the weak unit leaves, rule (K2): the solved middle 2-unitor `μ•` is natural in each of its strands

Part module of the family of the weak unit leaves (owner of the bridge: G3 hand KT; this module: G3 hand TT, 2026-12-02; statements
typed by KT, `lean/.sandbox/G3/unit_leaves_KT/scratch/P1Hyps.lean` 19d54156, regions T4, T5 of its `FOR TT:`). Node
`lem_braiding_naturality_unitor_bridge_weak`. Generic, class `MonoidalBicategoryWeak`.

`μ•_{X,Y} = middleTwoUnitorMirror X Y : U_X ⊗ L_Y ≅ a•_{X,I,Y} ⊙ (R_X ⊗ U_Y)`. Along `g : Y ⟶ Y'` (`…_natural_right`) and along
`f : X ⟶ X'` (`…_natural_left`) its instances satisfy the modification axiom, written in the letters in which the bridge meets
it at the two crossings `g = b_{Z,W}`, `f = b_{X,W}`: the squares of `a•` at `(𝟙, 𝟙, g)`, `(f, 𝟙, 𝟙)`, the interchange of `R_X`
with `g` (resp. of `f` with `L_Z`) as `blockInterchange`, the unit constraints `tensorIdLeft`, `tensorIdRight` of `⊗`, and the
naturality squares `L_g` under `U_X ⊗ −`, `R_f` under `− ⊗ U_Z`.

**Proof.** The class axiom `middleTwoUnitor_isModif` (the modification axiom of `μ`), carried to `μ•` by `IsModif.varTgtFirst`
with `assocCounit_isModif` — word for word the proofs of the landed `middleTwoUnitorMirror_isModif` (`SlotUnitForms/Modif`) and
`middleTwoUnitorMirror_strand_isModif` (`SlotUnitForms/JumpStackNat`), whose binder is the quasistrict class and which use nothing
beyond the weak one — gives the square of `μ•` against `compNat (assocInvNat …) (whiskerNatRight (runitNat …) …)` and
`whiskerNatLeft … (lunitNat …)`. Solved for the latter; then the unit laws of `R` and `L` at an identity 1-cell (landed
`whiskerNatRight_runitNat_id`; `lunitNat_id` with `whiskerNatLeft_unitSwapIso'`) and the landed `whiskerNatLeft_id_eq_tlWhisk`,
`whiskerNatRight_id_eq_trWhisk` turn the tensored squares into the letters of the statement; coherence (one exchange in the second).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- T4, (K2) at `(𝟙_X, g)`: `μ•_{X,−}` is natural at `g : Y ⟶ Y'`. 2-cells `(U_X ⊗ L_Y) ⊙ (U_X ⊗ g) ⟹ (U_X ⊗ (U_I ⊗ g)) ⊙ (U_X ⊗ L_{Y'})`: through
`μ•_{X,Y}`, the interchange of `R_X` and `g`, the square of `a•` at `(𝟙, 𝟙, g)`, `μ•_{X,Y'}⁻¹` — it is `L_g⁻¹` under `U_X ⊗ −`. From
`middleTwoUnitor_isModif (𝟙 X) g` (the pattern of `middleTwoUnitorMirror_isModif`, whose binder is quasistrict), `whiskerNatRight_runitNat_id`,
`whiskerNatLeft_id_eq_tlWhisk`. -/
theorem middleTwoUnitorMirror_natural_right (X : B) {Y Y' : B} (g : Y ⟶ Y') :
    (middleTwoUnitorMirror X Y).hom ▷ (𝟙 X ⊗ₘ g) ⊗≫
        assocInv X (unitObj B) Y ◁ (blockInterchange (runit X) g).inv ⊗≫
        (assocInv X (unitObj B) Y ◁ (tensorIdLeft X (unitObj B) g).inv ≫ (assocInvNat (𝟙 X) (𝟙 (unitObj B)) g).inv) ▷
          (runit X ⊗ₘ 𝟙 Y') ⊗≫
        (𝟙 X ⊗ₘ (𝟙 (unitObj B) ⊗ₘ g)) ◁ (middleTwoUnitorMirror X Y').inv =
      (tlComp₂₂ X (lunitNat g).symm).hom := by
  have hm : (𝟙 X ⊗ₘ (𝟙 (unitObj B) ⊗ₘ g)) ◁ (middleTwoUnitorMirror X Y').inv ≫ (whiskerNatLeft (𝟙 X) (lunitNat g)).hom =
      (compNat (assocInvNat (𝟙 X) (𝟙 (unitObj B)) g) (whiskerNatRight (runitNat (𝟙 X)) g)).hom ≫
        (middleTwoUnitorMirror X Y).inv ▷ (𝟙 X ⊗ₘ g) := by
    have h := middleTwoUnitor_isModif (𝟙 X) g
    unfold middleTwoUnitorSrcNat middleTwoUnitorTgtNat at h
    exact IsModif.varTgtFirst (assocCounit_isModif (𝟙 X) (𝟙 (unitObj B)) g) h
  have key : (whiskerNatLeft (𝟙 X) (lunitNat g)).inv =
      (middleTwoUnitorMirror X Y).hom ▷ (𝟙 X ⊗ₘ g) ≫
        (compNat (assocInvNat (𝟙 X) (𝟙 (unitObj B)) g) (whiskerNatRight (runitNat (𝟙 X)) g)).inv ≫
        (𝟙 X ⊗ₘ (𝟙 (unitObj B) ⊗ₘ g)) ◁ (middleTwoUnitorMirror X Y').inv := by
    rw [← cancel_mono (whiskerNatLeft (𝟙 X) (lunitNat g)).hom, Iso.inv_hom_id]
    simp only [Category.assoc]
    rw [hm]
    simp only [Iso.inv_hom_id_assoc, hom_inv_whiskerRight]
  have e : (tlComp₂₂ X (lunitNat g).symm).hom = (whiskerNatLeft (𝟙 X) (lunitNat g)).inv := by
    rw [whiskerNatLeft_id_eq_tlWhisk]
    simp only [tlComp₂₂, tlWhisk_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  rw [e, key, whiskerNatRight_runitNat_id]
  simp only [compNat, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  bicategory

/-- T5, (K2) at `(f, 𝟙_Z)`: `μ•_{−,Z}` is natural at `f : X ⟶ X'`. 2-cells `(U_X ⊗ L_Z) ⊙ (f ⊗ U_Z) ⟹ (f ⊗ U_{I⊗Z}) ⊙ (U_{X'} ⊗ L_Z)`: through
`μ•_{X,Z}`, `R_f⁻¹` under `− ⊗ U_Z`, the square of `a•` at `(f, 𝟙, 𝟙)` with `tensorIdRight`, `μ•_{X',Z}⁻¹` — it is the interchange of `f` and `L_Z`.
From `middleTwoUnitor_isModif f (𝟙 Z)` (the pattern of `middleTwoUnitorMirror_strand_isModif`), `lunitNat_id`, `whiskerNatRight_id_eq_trWhisk`. -/
theorem middleTwoUnitorMirror_natural_left {X X' : B} (f : X ⟶ X') (Z : B) :
    (middleTwoUnitorMirror X Z).hom ▷ (f ⊗ₘ 𝟙 Z) ⊗≫
        assocInv X (unitObj B) Z ◁ (trComp₂₂ (runitNat f).symm Z).hom ⊗≫
        ((assocInvNat f (𝟙 (unitObj B)) (𝟙 Z)).inv ≫ (tensorIdRight f (unitObj B) Z).hom ▷ assocInv X' (unitObj B) Z) ▷
          (runit X' ⊗ₘ 𝟙 Z) ⊗≫
        (f ⊗ₘ 𝟙 (unitObj B ⊗ Z)) ◁ (middleTwoUnitorMirror X' Z).inv =
      (blockInterchange f (lunit Z)).hom := by
  have hm : (f ⊗ₘ (𝟙 (unitObj B) ⊗ₘ 𝟙 Z)) ◁ (middleTwoUnitorMirror X' Z).inv ≫ (whiskerNatLeft f (lunitNat (𝟙 Z))).hom =
      (compNat (assocInvNat f (𝟙 (unitObj B)) (𝟙 Z)) (whiskerNatRight (runitNat f) (𝟙 Z))).hom ≫
        (middleTwoUnitorMirror X Z).inv ▷ (f ⊗ₘ 𝟙 Z) := by
    have h := middleTwoUnitor_isModif f (𝟙 Z)
    unfold middleTwoUnitorSrcNat middleTwoUnitorTgtNat at h
    exact IsModif.varTgtFirst (assocCounit_isModif f (𝟙 (unitObj B)) (𝟙 Z)) h
  have key : (whiskerNatLeft f (lunitNat (𝟙 Z))).inv =
      (middleTwoUnitorMirror X Z).hom ▷ (f ⊗ₘ 𝟙 Z) ≫
        (compNat (assocInvNat f (𝟙 (unitObj B)) (𝟙 Z)) (whiskerNatRight (runitNat f) (𝟙 Z))).inv ≫
        (f ⊗ₘ (𝟙 (unitObj B) ⊗ₘ 𝟙 Z)) ◁ (middleTwoUnitorMirror X' Z).inv := by
    rw [← cancel_mono (whiskerNatLeft f (lunitNat (𝟙 Z))).hom, Iso.inv_hom_id]
    simp only [Category.assoc]
    rw [hm]
    simp only [Iso.inv_hom_id_assoc, hom_inv_whiskerRight]
  have hu : whiskerNatLeft f (lunitNat (𝟙 Z)) =
      whiskerRightIso (tensorIdRight f (unitObj B) Z) (𝟙 X' ⊗ₘ lunit Z) ≪≫ (blockInterchange f (lunit Z)).symm := by
    rw [lunitNat_id, whiskerNatLeft_unitSwapIso', Iso.refl_symm, map₂Iso_prod_refl, whiskerLeftIso_refl', Iso.trans_refl]
    rfl
  have e : (blockInterchange f (lunit Z)).hom =
      (whiskerNatLeft f (lunitNat (𝟙 Z))).inv ≫ (tensorIdRight f (unitObj B) Z).hom ▷ (𝟙 X' ⊗ₘ lunit Z) := by
    rw [hu]
    simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, Category.assoc, inv_hom_whiskerRight, Category.comp_id]
  rw [e, key, whiskerNatRight_id_eq_trWhisk]
  simp only [Category.assoc]
  rw [whisker_exchange]
  simp only [compNat, trComp₂₂, trWhisk_symm_weak, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc]
  bicategory

end Cattrace.MonoidalBicategory
