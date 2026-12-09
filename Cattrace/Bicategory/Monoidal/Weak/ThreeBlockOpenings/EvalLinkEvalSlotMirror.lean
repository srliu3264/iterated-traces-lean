import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Strands
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCellsUpper
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp3
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsComp

/-!
# The evaluation link, upper side, part L2b°: the evaluation of `R` as a function of its slot (the mirror of `EvalLinkEvalSlot`)

For `lem_three_block_openings_eval_link_upper`: the mirror of `Weak/ThreeBlockOpenings/EvalLinkEvalSlot.lean` (rightB, 2026-11-14, md5 77d836d6)
declaration by declaration under the dictionary of CANONICAL_FORMS.md §5 / UPPER_NOTES.md (tensor factors reversed, `a ↔ a•`, `L ↔ R`,
`tensorLeftComp ↔ tensorRightComp`, `tensorIdCompLeft ↔ tensorIdCompRight`, `unitBlockMerge f g ↔ blockUnitMerge g f`, `k16Gen X Y E ↔ k6Gen E Y X`,
k17 `rightTwoUnitor X Y ↔ leftTwoUnitorAssocInv Y X` (inverted), `k18 ↔ k18Mirror`, `υ_I⁻¹ ↔ υ_I`, `closeOpen ↔ closeOpenMirror`,
`closeRebracket ↔ closeRebracketMirror`, `blockClose ↔ blockCloseMirror`, `map₂_fst_id_comp ↔ map₂_snd_id_comp`). The cells k16°–k20° of the
upper opening evaluate `R` against `R'` with a block `g : A ⟶ I` in the slot `(g ⊗ U_R) ⊗ U_{R'}`:
`evalSlotMirror dR g : a•_{A,R,R'} ⊙ ((g ⊗ U_R) ⊗ U_{R'}) ⊙ (l_R ⊗ U_{R'}) ⊙ E'_R ⟶ (g ⊗ E'_R) ⊙ R_I`
(the naturality of `a•` at `(g, U_R, U_{R'})` with `U_R ⊗ U_{R'}` normalised, Stay's `λ`, the naturality of `L` at `E'_R`, `blockUnitMerge`,
`υ_I`). It is natural in the slot's 2-cell (`evalSlotMirror_natural`) and S2 at a composite slot `g₁ ⊙ g₂` (`evalSlotMirror_comp`, with the
merged form `evalSlotMirror_comp'`). `innerSMirror dS dP` is the S-pair evaluated against `P'` with its a-parts rebracketed (`closeOpenMirror`,
then `closeRebracketMirror⁻¹`); `innerSMirror_eq` spells its structural glue, `innerSMirror_slot_eq` reads it in the slot `(− ⊗ U_R) ⊗ U_{R'}`.
Over `[SymmetricMonoidalBicategoryWeak B]`; no cast. G1 hand ED (text protocol for G2), 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R : B} (dR : ShadowDatum .upper R)

/-- Mirror of `evalSlot` (`EvalLinkEvalSlot.lean` l. 34): the evaluation of `R` against `R'` with the block `g` in the slot
`(g ⊗ U_R) ⊗ U_{R'}`: k16° (`k6Gen g R R'`), Stay's `λ_{R,R'}` (`leftTwoUnitorAssocInv`), k18° (`k18Mirror`), `blockUnitMerge g E'_R`, `υ_I`. -/
def evalSlotMirror {A : B} (g : A ⟶ unitObj B) :
    assocInv A R dR.dual ≫ ((g ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev ⟶
      (g ⊗ₘ dR.ev) ≫ runit (unitObj B) :=
  𝟙 _ ⊗≫
    (k6Gen g R dR.dual).hom ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev) ⊗≫
    (g ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev) ⊗≫
    (g ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (k18Mirror dR).hom ⊗≫
    (blockUnitMerge g dR.ev).hom ▷ lunit (unitObj B) ⊗≫
    (g ⊗ₘ dR.ev) ◁ unitorsAgreeIso.hom ⊗≫
    𝟙 _

/-- Mirror of `evalSlot_natural` (l. 45): `evalSlotMirror` is natural in the slot's 2-cell,
`(a• ◁ (((ψ ⊗ U_R) ⊗ U_{R'}) ▷ −)) ; evalSlotMirror g' = evalSlotMirror g ; ((ψ ⊗ E'_R) ▷ R_I)` (`k6Gen_natural`, two whisker exchanges,
`blockUnitMerge_natural_left`). -/
theorem evalSlotMirror_natural {A : B} {g g' : A ⟶ unitObj B} (ψ : g ⟶ g') :
    assocInv A R dR.dual ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (ψ ×ₘ 𝟙 (𝟙 R)) ×ₘ 𝟙 (𝟙 dR.dual)) ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ≫ evalSlotMirror dR g' =
      evalSlotMirror dR g ≫ (tensorFun B).map₂ (ψ ×ₘ 𝟙 dR.ev) ▷ runit (unitObj B) := by
  have e1 := k6Gen_natural dR.dual R ψ
  have e2 : (g ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev ≫ (k18Mirror dR).hom) ≫ (tensorFun B).map₂ (ψ ×ₘ 𝟙 (𝟙 (R ⊗ dR.dual))) ▷ ((𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ lunit (unitObj B)) = (tensorFun B).map₂ (ψ ×ₘ 𝟙 (𝟙 (R ⊗ dR.dual))) ▷ ((assocInv (unitObj B) R dR.dual ≫ (lunit R ⊗ₘ 𝟙 dR.dual)) ≫ dR.ev) ≫ (g' ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev ≫ (k18Mirror dR).hom) :=
      whisker_exchange _ _
  have e3 := blockUnitMerge_natural_left ψ dR.ev
  have e4 : (g ⊗ₘ dR.ev) ◁ unitorsAgreeIso.hom ≫ (tensorFun B).map₂ (ψ ×ₘ 𝟙 dR.ev) ▷ runit (unitObj B) = (tensorFun B).map₂ (ψ ×ₘ 𝟙 dR.ev) ▷ lunit (unitObj B) ≫ (g' ⊗ₘ dR.ev) ◁ unitorsAgreeIso.hom :=
      whisker_exchange _ _
  simp only [evalSlotMirror]
  calc _ = 𝟙 _ ⊗≫
        ((assocInv A R dR.dual ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (ψ ×ₘ 𝟙 (𝟙 R)) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (k6Gen g' R dR.dual).hom) ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
        (g' ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev ≫ (k18Mirror dR).hom) ⊗≫
        (blockUnitMerge g' dR.ev).hom ▷ lunit (unitObj B) ⊗≫
        (g' ⊗ₘ dR.ev) ◁ unitorsAgreeIso.hom ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (k6Gen g R dR.dual).hom ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev) ⊗≫
          ((tensorFun B).map₂ (ψ ×ₘ 𝟙 (𝟙 (R ⊗ dR.dual))) ▷ ((assocInv (unitObj B) R dR.dual ≫ (lunit R ⊗ₘ 𝟙 dR.dual)) ≫ dR.ev) ≫ (g' ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev ≫ (k18Mirror dR).hom)) ⊗≫
          (blockUnitMerge g' dR.ev).hom ▷ lunit (unitObj B) ⊗≫
          (g' ⊗ₘ dR.ev) ◁ unitorsAgreeIso.hom ⊗≫
          𝟙 _ := by
        rw [e1]; bicategory
    _ = 𝟙 _ ⊗≫
          (k6Gen g R dR.dual).hom ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev) ⊗≫
          (g ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev ≫ (k18Mirror dR).hom) ⊗≫
          ((tensorFun B).map₂ (ψ ×ₘ 𝟙 (𝟙 (R ⊗ dR.dual))) ▷ (𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ (blockUnitMerge g' dR.ev).hom) ▷ lunit (unitObj B) ⊗≫
          (g' ⊗ₘ dR.ev) ◁ unitorsAgreeIso.hom ⊗≫
          𝟙 _ := by
        rw [← e2]; bicategory
    _ = 𝟙 _ ⊗≫
          (k6Gen g R dR.dual).hom ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev) ⊗≫
          (g ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev ≫ (k18Mirror dR).hom) ⊗≫
          (blockUnitMerge g dR.ev).hom ▷ lunit (unitObj B) ⊗≫
          ((tensorFun B).map₂ (ψ ×ₘ 𝟙 dR.ev) ▷ lunit (unitObj B) ≫ (g' ⊗ₘ dR.ev) ◁ unitorsAgreeIso.hom) ⊗≫
          𝟙 _ := by
        rw [e3]; bicategory
    _ = _ := by rw [← e4]; bicategory

/-- Mirror of `evalSlot_comp` (l. 87): S2 for `evalSlotMirror` at a composite slot `g₁ ⊙ g₂`: the slot split (`tensorRightComp` twice
behind `a•`), the naturality of `a•` at `g₁` (`k6Gen`), the evaluation at `g₂` under `g₁ ⊗ U_{R⊗R'}`, and `tensorIdCompRight E'_R g₁ g₂`
(`k6Gen_comp`, `blockUnitMerge_comp_left_tensorIdCompRight`, two whisker exchanges). -/
theorem evalSlotMirror_comp {A A' : B} (g₁ : A ⟶ A') (g₂ : A' ⟶ unitObj B) :
    evalSlotMirror dR (g₁ ≫ g₂) =
      assocInv A R dR.dual ◁ (((tensorFun B).map₂ ((tensorRightComp g₁ g₂ R).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (g₁ ⊗ₘ 𝟙 R) (g₂ ⊗ₘ 𝟙 R) dR.dual).inv) ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
      (k6Gen g₁ R dR.dual).hom ▷ (((g₂ ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev) ⊗≫
      (g₁ ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ evalSlotMirror dR g₂ ⊗≫
      (tensorIdCompRight dR.ev g₁ g₂).hom ▷ runit (unitObj B) ⊗≫
      𝟙 _ := by
  have e1 : ((g₁ ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (g₂ ⊗ₘ 𝟙 (R ⊗ dR.dual))) ◁ ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev ≫ (k18Mirror dR).hom) ≫ (tensorRightComp g₁ g₂ (R ⊗ dR.dual)).hom ▷ ((𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ lunit (unitObj B)) = (tensorRightComp g₁ g₂ (R ⊗ dR.dual)).hom ▷ ((assocInv (unitObj B) R dR.dual ≫ (lunit R ⊗ₘ 𝟙 dR.dual)) ≫ dR.ev) ≫ ((g₁ ≫ g₂) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev ≫ (k18Mirror dR).hom) :=
      whisker_exchange _ _
  have e2 : ((g₁ ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (g₂ ⊗ₘ dR.ev)) ◁ unitorsAgreeIso.hom ≫ (tensorIdCompRight dR.ev g₁ g₂).hom ▷ runit (unitObj B) = (tensorIdCompRight dR.ev g₁ g₂).hom ▷ lunit (unitObj B) ≫ ((g₁ ≫ g₂) ⊗ₘ dR.ev) ◁ unitorsAgreeIso.hom :=
      whisker_exchange _ _
  simp only [evalSlotMirror]
  rw [k6Gen_comp, blockUnitMerge_comp_left_tensorIdCompRight]
  calc _ = assocInv A R dR.dual ◁ (((tensorFun B).map₂ ((tensorRightComp g₁ g₂ R).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (g₁ ⊗ₘ 𝟙 R) (g₂ ⊗ₘ 𝟙 R) dR.dual).inv) ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
        (k6Gen g₁ R dR.dual).hom ▷ (((g₂ ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev) ⊗≫
        (g₁ ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((k6Gen g₂ R dR.dual).hom ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
        ((tensorRightComp g₁ g₂ (R ⊗ dR.dual)).hom ▷ ((assocInv (unitObj B) R dR.dual ≫ (lunit R ⊗ₘ 𝟙 dR.dual)) ≫ dR.ev) ≫ ((g₁ ≫ g₂) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev ≫ (k18Mirror dR).hom)) ⊗≫
        (tensorRightComp g₁ g₂ (R ⊗ dR.dual)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ lunit (unitObj B)) ⊗≫
        (g₁ ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((blockUnitMerge g₂ dR.ev).hom ▷ lunit (unitObj B)) ⊗≫
        ((tensorIdCompRight dR.ev g₁ g₂).hom ▷ lunit (unitObj B) ≫ ((g₁ ≫ g₂) ⊗ₘ dR.ev) ◁ unitorsAgreeIso.hom) ⊗≫
        𝟙 _ := by
        bicategory
    _ = assocInv A R dR.dual ◁ (((tensorFun B).map₂ ((tensorRightComp g₁ g₂ R).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (g₁ ⊗ₘ 𝟙 R) (g₂ ⊗ₘ 𝟙 R) dR.dual).inv) ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
          (k6Gen g₁ R dR.dual).hom ▷ (((g₂ ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev) ⊗≫
          (g₁ ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((k6Gen g₂ R dR.dual).hom ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
          ((g₁ ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (g₂ ⊗ₘ 𝟙 (R ⊗ dR.dual))) ◁ ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev ≫ (k18Mirror dR).hom) ⊗≫
          ((tensorRightComp g₁ g₂ (R ⊗ dR.dual)).hom ≫ (tensorRightComp g₁ g₂ (R ⊗ dR.dual)).inv) ▷ ((𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ lunit (unitObj B)) ⊗≫
          (g₁ ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((blockUnitMerge g₂ dR.ev).hom ▷ lunit (unitObj B)) ⊗≫
          ((g₁ ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (g₂ ⊗ₘ dR.ev)) ◁ unitorsAgreeIso.hom ⊗≫
          (tensorIdCompRight dR.ev g₁ g₂).hom ▷ runit (unitObj B) ⊗≫
          𝟙 _ := by
        rw [← e1, ← e2]; bicategory
    _ = _ := by rw [Iso.hom_inv_id, id_whiskerRight]; bicategory

/-- Mirror of `evalSlot_comp'` (l. 130): `evalSlotMirror_comp` read from the split: `k6Gen` at `g₁`, the evaluation at `g₂` under
`g₁ ⊗ U_{R⊗R'}` and `tensorIdCompRight` are the slot MERGED (`tensorRightComp` twice behind `a•`) followed by the evaluation at `g₁ ⊙ g₂`. -/
theorem evalSlotMirror_comp' {A A' : B} (g₁ : A ⟶ A') (g₂ : A' ⟶ unitObj B) :
    ((k6Gen g₁ R dR.dual).hom ▷ (((g₂ ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev) ⊗≫ (g₁ ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ evalSlotMirror dR g₂ ⊗≫ (tensorIdCompRight dR.ev g₁ g₂).hom ▷ runit (unitObj B) ⊗≫ 𝟙 _ : (assocInv A R dR.dual ≫ ((g₁ ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ ((g₂ ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev ⟶ ((g₁ ≫ g₂) ⊗ₘ dR.ev) ≫ runit (unitObj B)) =
      (𝟙 _ ⊗≫ assocInv A R dR.dual ◁ (((tensorRightComp (g₁ ⊗ₘ 𝟙 R) (g₂ ⊗ₘ 𝟙 R) dR.dual).hom ≫ (tensorFun B).map₂ ((tensorRightComp g₁ g₂ R).hom ×ₘ 𝟙 (𝟙 dR.dual))) ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫ evalSlotMirror dR (g₁ ≫ g₂) : (assocInv A R dR.dual ≫ ((g₁ ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ ((g₂ ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev ⟶ ((g₁ ≫ g₂) ⊗ₘ dR.ev) ≫ runit (unitObj B)) := by
  have c : (tensorRightComp (g₁ ⊗ₘ 𝟙 R) (g₂ ⊗ₘ 𝟙 R) dR.dual).hom ≫ (tensorFun B).map₂ ((tensorRightComp g₁ g₂ R).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorFun B).map₂ ((tensorRightComp g₁ g₂ R).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (g₁ ⊗ₘ 𝟙 R) (g₂ ⊗ₘ 𝟙 R) dR.dual).inv = 𝟙 _ := by
    slice_lhs 2 3 => rw [← map₂_snd_id_comp, Iso.hom_inv_id]
    rw [show (𝟙 ((g₁ ⊗ₘ 𝟙 R) ≫ (g₂ ⊗ₘ 𝟙 R)) ×ₘ 𝟙 (𝟙 dR.dual) : ((g₁ ⊗ₘ 𝟙 R) ≫ (g₂ ⊗ₘ 𝟙 R), 𝟙 dR.dual) ⟶ ((g₁ ⊗ₘ 𝟙 R) ≫ (g₂ ⊗ₘ 𝟙 R), 𝟙 dR.dual)) = 𝟙 ((g₁ ⊗ₘ 𝟙 R) ≫ (g₂ ⊗ₘ 𝟙 R), 𝟙 dR.dual) from rfl, PrelaxFunctor.map₂_id, Category.id_comp, Iso.hom_inv_id]
  rw [evalSlotMirror_comp]
  symm
  calc _ = 𝟙 _ ⊗≫
        assocInv A R dR.dual ◁ (((tensorRightComp (g₁ ⊗ₘ 𝟙 R) (g₂ ⊗ₘ 𝟙 R) dR.dual).hom ≫ (tensorFun B).map₂ ((tensorRightComp g₁ g₂ R).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorFun B).map₂ ((tensorRightComp g₁ g₂ R).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (g₁ ⊗ₘ 𝟙 R) (g₂ ⊗ₘ 𝟙 R) dR.dual).inv) ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
        (k6Gen g₁ R dR.dual).hom ▷ (((g₂ ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev) ⊗≫
        (g₁ ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ evalSlotMirror dR g₂ ⊗≫
        (tensorIdCompRight dR.ev g₁ g₂).hom ▷ runit (unitObj B) ⊗≫
        𝟙 _ := by
        bicategory
    _ = _ := by rw [c, id_whiskerRight, whiskerLeft_id]; bicategory

variable {S P : B} (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)

/-- Mirror of `innerS` (l. 166): the S-pair evaluated against `P'` with the a-parts rebracketed: `closeOpenMirror dP dS` then
`closeRebracketMirror⁻¹`, `(bcS° ⊗ U_{P'}) ⊙ E'_P ⟶ (a•_{S,S',P} ⊗ U_{P'}) ⊙ a_{S⊗S',P,P'} ⊙ (E'_S ⊗ E'_P) ⊙ R_I` (`bcS° = blockCloseMirror dS P`). -/
def innerSMirror :
    (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ≫ dP.ev ⟶
      (assocInv S dS.dual P ⊗ₘ 𝟙 dP.dual) ≫ assoc (S ⊗ dS.dual) P dP.dual ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B) :=
  (closeOpenMirror dP dS).hom ⊗≫
    (closeRebracketMirror P dP.dual S dS.dual).inv ▷ ((dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B)) ⊗≫
    𝟙 _

/-- Mirror of `innerS_eq` (l. 173): `innerSMirror` with its structural glue spelled: the two associators regrouping `closeOpenMirror`'s
target to the source of `closeRebracketMirror⁻¹ ▷ −`, and the associator after it. -/
theorem innerSMirror_eq :
    innerSMirror dS dP =
      (closeOpenMirror dP dS).hom ≫ assoc S (dS.dual ⊗ P) dP.dual ◁ (α_ (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) (assocInv S dS.dual (P ⊗ dP.dual)) ((dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ≫ (α_ (assoc S (dS.dual ⊗ P) dP.dual) ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫ assocInv S dS.dual (P ⊗ dP.dual)) ((dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ≫ (closeRebracketMirror P dP.dual S dS.dual).inv ▷ ((dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B)) ≫ (α_ (assocInv S dS.dual P ⊗ₘ 𝟙 dP.dual) (assoc (S ⊗ dS.dual) P dP.dual) ((dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).hom := by
  simp only [innerSMirror]
  bicategory

/-- Mirror of `innerS_slot_eq` (l. 186): `innerSMirror` in the slot `(− ⊗ U_R) ⊗ U_{R'}` is `closeOpenMirror` in the slot followed by its
glue `ψ` in the slot. -/
theorem innerSMirror_slot_eq :
    (tensorFun B).map₂ ((tensorFun B).map₂ (innerSMirror dS dP ×ₘ 𝟙 (𝟙 R)) ×ₘ 𝟙 (𝟙 dR.dual)) =
      ((tensorFun B).map₂ ((tensorFun B).map₂ ((closeOpenMirror dP dS).hom ×ₘ 𝟙 (𝟙 R)) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ ((assoc S (dS.dual ⊗ P) dP.dual ◁ (α_ (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) (assocInv S dS.dual (P ⊗ dP.dual)) ((dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ≫ (α_ (assoc S (dS.dual ⊗ P) dP.dual) ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫ assocInv S dS.dual (P ⊗ dP.dual)) ((dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ≫ (closeRebracketMirror P dP.dual S dS.dual).inv ▷ ((dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B)) ≫ (α_ (assocInv S dS.dual P ⊗ₘ 𝟙 dP.dual) (assoc (S ⊗ dS.dual) P dP.dual) ((dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).hom) ×ₘ 𝟙 (𝟙 R)) ×ₘ 𝟙 (𝟙 dR.dual)) : ((((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ≫ dP.ev) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ⟶ ((((assocInv S dS.dual P ⊗ₘ 𝟙 dP.dual) ≫ assoc (S ⊗ dS.dual) P dP.dual ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B)) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) := by
  rw [innerSMirror_eq, map₂_snd_id_comp, map₂_snd_id_comp]

end Cattrace.ShadowDatum
