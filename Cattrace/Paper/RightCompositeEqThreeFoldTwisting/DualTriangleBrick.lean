import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.DualTriangle4
import Cattrace.Paper.DualTriangleEvents.Right
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.DualTriangleBrick
import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.EvSlot
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UpperTriangle
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps

/-!
# `lem_right_composite_dual_triangle_bridge`, the brick (B0): the dual-triangle square on the tail `C*_2, C_5, E_6`

Hand-written. After (L1), (L2) and the reduction to a generic rest (`DualTriangle4`), the node's remaining content is the equation
`dtrBrickLHS R = dtrBrickRHS R` on the tail `E_d, P, C*_2, C_5, E_6, R` of `twistWord3a`: the detour's twenty-four cells slide `C_5`, `E_6`
up to the top of the tail and close them into the box `T_A` (`lowerTriangleOpen⁻¹`), replace the box by `C_E` (`(△ ⊗ U)⁻¹`, then `π₀`
through the slot's conjugation and the syllepsis cancellations, `slotSinkSrc`), slide `E_6`, `E*_y` down past `E_d`, `P`, slide `E_6`
past `E*_y ⊙ C*_2` and close that pair into `T*_A` (`upperTriangleOpen⁻¹`, `(△* ⊗ U)⁻¹`); `pairCancel` cancels `C*_2 ⊙ C_5` under `E_d, P`.
It is the mirror dual-triangle square (`lem_dual_triangle_compare_mirror`) read in events on the stack `A ⊗ A*` — the four events,
`dtbUT`, `dtbLT`, `dtbCE` are the shared module `Cattrace.Paper.DualTriangleEvents` and the square `rightDualTriangle_events` its part
`.Right` (`lem_dual_triangle_events`) — plus the necklace bookkeeping of the tail, in five pieces:

* (4) `dtrbBack`: the seven cells sliding `C_5`, `E_6` up past `C*_2`, `P`, `E_d` and closing them equal: the pair closed into `T_A` in
  place (after `C*_2`) and the box `T_A` slid up (`dtrbTSlide`). After the interchange of the moves of the two events (`dtrbSwapL`), each
  obstacle is passed by a split identity (`sinkBottomPast_split`; `blockInterchange_comp_right` and `_natural_right`;
  `lowerTriangleOpen_slide` lifted through the two strands by `tlComp_lift_split`), read as "the pair up = close, box up, open"
  (`dtrbSplitUp`).
* (4') `dtrbBoxCollapse`: the box slid up and removed at the top (`dtrbK`) is the box removed in place: the three slides are unit swaps
  of the box (`sinkBottomPast_id_box`, `blockInterchange_id_right_nest`, `dtrbBlockInterchangeT` lifted by `tlComp₂₂_unitSwapIso'`) and
  `unitSwap_removal_inv`.
* (3) `dtrbSlot`: the eight slot cells are the removal of the box and `C_E` at the top (`evCEGen`), as on the left (`dtrbPhi_eq`:
  `slotConj_natural₂`, `slotCell` functoriality, the slot's content with the zig-zag of the syllepses, `slotBoxUpper_natural`/`_id`).
* (3a) `dtrbCESlide`: `C_E` at the top, then `E*_y`, `E_6` slid down past `E_d` (G3's `evCEGen_slide`) and `P` (`dtrbCEPastP`), is `C_E`
  after `P`.
* (3b) `dtrbFrontClose`: `E_6` slid down past `E*_y ⊙ C*_2`, the pair closed into `T*_A` and removed, is `E*_y ⊙ C*_2` collapsed in
  place under `E_6` (`dtbUT⁻¹`): `upperTriangleOpen_slide` (G3), the box's slide as a unit swap, `unitSwap_removal_inv`.

The assembly `dtrbBrickGen` composes these against `dtrBrickRHS_eq`, the right side read through `rightDualTriangle_events`.
The generic helpers of the left brick (`tlM`, `dtbZigzag`, `dtbPullOut`, `dtbEvOut`, `dtbIsoStep`, `tlC3_mid`) are imported from
`Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.DualTriangleBrick`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory MonoidalBicategory.DualPair

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : TwoDualizableData A)

/-! ### The tail's 1-cells at a generic rest -/

/-- The rest of the slot's block at the top of the tail: `X := A* ⊗ (A* ⊗ A)`. -/
abbrev dtrbX : B := d.dual ⊗ (d.dual ⊗ A)

/-- `E_d`'s core on the rest: `e : X ⟶ A*`. -/
abbrev dtrbE : dtrbX d ⟶ d.dual := (𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual

/-- `E_6` at the rest `R` (`dtbEx` at `R = A*`). -/
abbrev dtrbE6 (R : B) : A ⊗ (d.dual ⊗ (A ⊗ R)) ⟶ A ⊗ R :=
  𝟙 A ⊗ₘ (assocInv d.dual A R ≫ (d.ev ⊗ₘ 𝟙 R) ≫ lunit R)

/-- `E*_y` at the rest `R` (`dtbE8` at `R = A*`). -/
abbrev dtrbEy (R : B) : A ⊗ R ⟶ A ⊗ (d.dual ⊗ (A ⊗ R)) :=
  𝟙 A ⊗ₘ (lunitInv R ≫ (d.evDual ⊗ₘ 𝟙 R) ≫ assoc d.dual A R)

/-- `C*_2` at the rest `R` (`dtbC7` at `R = A ⊗ A*`). -/
abbrev dtrbC7 (R : B) : A ⊗ (d.dual ⊗ R) ⟶ R := assocInv A d.dual R ≫ (d.coevDual ⊗ₘ 𝟙 R) ≫ lunit R

/-- `C_5` at the rest `R` (`dtbC1` at `R = A ⊗ A*`). -/
abbrev dtrbC1 (R : B) : R ⟶ A ⊗ (d.dual ⊗ R) := lunitInv R ≫ (d.coev ⊗ₘ 𝟙 R) ≫ assoc A d.dual R

example : dtrbE6 d d.dual = dtbEx d := rfl
example : dtrbEy d d.dual = dtbE8 d := rfl
example : dtrbC7 d (A ⊗ d.dual) = dtbC7 d := rfl
example : dtrbC1 d (A ⊗ d.dual) = dtbC1 d := rfl

/-! ### The unit slot and `C_E` at a generic rest: G3's `evUnitSlotGen`, `evCEGen` (`SlotUnitForms.EvSlot`) -/

/-- At the rest `A*`, G3's generic unit slot is the shared module's `dtbEvUnitSlot`. -/
theorem dtrbEvUnitSlotGen_dual : evUnitSlotGen d d.dual = dtbEvUnitSlot d := rfl

/-- At the rest `A*`, G3's generic `C_E` is the shared module's `dtbCE`. -/
theorem dtrbCEGen_dual : evCEGen d d.dual = dtbCE d := rfl

/-! ### (3) The slot: the eight cells as one 2-cell on the slot's block -/

/-- `△_A ⊗ U_R : U_{A ⊗ R} ≅ T_A ⊗ U_R` at a generic rest `R` (`pentRTriangleTensor`, `dtbTriangleTensor` at `R = A*`). -/
def dtrbTriangleTensorGen (R : B) : 𝟙 (A ⊗ R) ≅ d.T ⊗ₘ 𝟙 R :=
  ((tensorFun B).mapId (A, R)).symm ≪≫ (tensorFun B).map₂Iso (Iso.prod d.triangle (Iso.refl (𝟙 R)))

/-- At the rest `A*` it is `pentRTriangleTensor`. -/
theorem dtrbTriangleTensorGen_dual : dtrbTriangleTensorGen d d.dual = pentRTriangleTensor d := rfl

/-- `dtrbTriangleTensorGen⁻¹` on the nose: `(△⁻¹ ⊗ U) ; ι`. -/
theorem dtrbTriangleTensorGen_inv (R : B) :
    (dtrbTriangleTensorGen d R).inv =
      (tensorFun B).map₂ (d.triangle.inv ×ₘ 𝟙 (𝟙 R)) ≫ ((tensorFun B).mapId (A, R)).hom := rfl

/-- The shared module's `dtbTriangleTensor` is the right set's `pentRTriangleTensor` (the same text). -/
theorem dtbTriangleTensor_eq_pentR : dtbTriangleTensor d = pentRTriangleTensor d := rfl

/-- The shared module's `dtbTStarTensor` is the right set's `pentRTStarTensor` (the same text). -/
theorem dtbTStarTensor_eq_pentR : dtbTStarTensor d = pentRTStarTensor d := rfl

/-- The box `T_A` on the third strand collapsed to the unit: `(△ ⊗ U)⁻¹` under `U_A ⊗ (U_{A*} ⊗ −)`, the unit boxes merged
(rest `X`). -/
def dtrbK : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 (dtrbX d)))) ⟶ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ dtrbX d))) :=
  (tlWhisk A (tlWhisk d.dual (dtrbTriangleTensorGen d (dtrbX d)).symm)).hom ≫ (tlWhisk A (tensorIdIso d.dual (A ⊗ dtrbX d))).hom ≫
    (tensorIdIso A (d.dual ⊗ (A ⊗ dtrbX d))).hom

/-- `c1` under the top strand: the crossing `(c1A*, ccA) ↦ (ccA, c1A*)` before the slot, rest `X`. -/
abbrev dtrbB4 : A ⊗ (d.dual ⊗ (A ⊗ dtrbX d)) ⟶ A ⊗ (A ⊗ (d.dual ⊗ dtrbX d)) :=
  𝟙 A ⊗ₘ (((assocInv d.dual A (dtrbX d)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (dtrbX d))) ≫ (assoc A d.dual (dtrbX d)))

/-- `c2` under the top strand: the crossing back after the slot, rest `X`. -/
abbrev dtrbB5 : A ⊗ (A ⊗ (d.dual ⊗ dtrbX d)) ⟶ A ⊗ (d.dual ⊗ (A ⊗ dtrbX d)) :=
  𝟙 A ⊗ₘ (((assocInv A d.dual (dtrbX d)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (dtrbX d))) ≫ (assoc d.dual A (dtrbX d)))

/-- The slot `Z` on `(ccA, c1A*)` under the top strand, rest `X`. -/
abbrev dtrbZs (Z : A ⊗ d.dual ⟶ A ⊗ d.dual) : A ⊗ (A ⊗ (d.dual ⊗ dtrbX d)) ⟶ A ⊗ (A ⊗ (d.dual ⊗ dtrbX d)) :=
  𝟙 A ⊗ₘ (assocInv A d.dual (dtrbX d) ≫ (Z ⊗ₘ 𝟙 (dtrbX d)) ≫ assoc A d.dual (dtrbX d))

/-- The frame's map on the slot's block (`dtrGSlotMap` without the tail). -/
def dtrbSMc {Z Z' : A ⊗ d.dual ⟶ A ⊗ d.dual} (π : Z ⟶ Z') :
    dtrbB4 d ≫ (dtrbZs d Z ≫ dtrbB5 d) ⟶ dtrbB4 d ≫ (dtrbZs d Z' ≫ dtrbB5 d) :=
  dtrbB4 d ◁ ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (assocInv A d.dual (dtrbX d) ◁ ((tensorFun B).map₂ (π ×ₘ 𝟙 (𝟙 (dtrbX d))) ▷ assoc A d.dual (dtrbX d)))) ▷ dtrbB5 d)

/-- The eight slot cells of the detour as one 2-cell from the box `T_A` (under two strands, rest `X`) to `E_6 ⊙ E*_y`. -/
noncomputable def dtrbPhi : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 (dtrbX d)))) ⟶ dtrbE6 d (dtrbX d) ≫ dtrbEy d (dtrbX d) :=
  (tlWhisk A (slotBoxUpper d.T (dtrbX d))).inv ≫
  (tlWhisk A (slotIso (whiskerLeftIso (braid d.dual A) (braidNat d.T (𝟙 d.dual)) ≪⊗≫ whiskerRightIso (syllepsis d.dual A) (𝟙 d.dual ⊗ₘ d.T) ≪⊗≫ Iso.refl _ : (braid d.dual A ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual) ≅ 𝟙 d.dual ⊗ₘ d.T) (dtrbX d))).inv ≫
  (tlComp₃₁ A ((Iso.refl _ ≪⊗≫ slotConj ((d.T ⊗ₘ 𝟙 d.dual)) (dtrbX d) ≪⊗≫ Iso.refl _))).inv ≫
  dtrbSMc d (pentRTriangleTensor d).inv ≫ dtrbSMc d (pentRPiZ0 d) ≫
  (tlComp₃₁ A ((Iso.refl _ ≪⊗≫ slotConj ((braid A d.dual ≫ d.ev ≫ d.evDual ≫ braid d.dual A)) (dtrbX d) ≪⊗≫ Iso.refl _))).hom ≫
  (tlWhisk A (slotIso (Iso.refl _ ≪⊗≫ whiskerRightIso (syllepsis d.dual A) (d.ev ≫ d.evDual ≫ braid d.dual A ≫ braid A d.dual) ≪⊗≫ whiskerLeftIso (d.ev ≫ d.evDual) (syllepsis d.dual A) ≪⊗≫ Iso.refl _ : (braid d.dual A ≫ (braid A d.dual ≫ d.ev ≫ d.evDual ≫ braid d.dual A) ≫ braid A d.dual) ≅ d.ev ≫ d.evDual) (dtrbX d))).hom ≫
  (tlComp₁₂ A (slotSinkSrc d.ev d.evDual (dtrbX d))).hom

/-- (B3-i) The box `T_A` carried through the braiding and collapsed equals the collapse on the other side (`braidNat_natural`
at `△⁻¹`, `braidNat_id_id_inv`). -/
theorem dtrbKey1 :
    (braidNat d.T (𝟙 d.dual)).inv ≫
        ((tensorFun B).map₂ (d.triangle.inv ×ₘ 𝟙 (𝟙 d.dual)) ≫ ((tensorFun B).mapId (A, d.dual)).hom) ▷ braid A d.dual =
      braid A d.dual ◁ ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ d.triangle.inv) ≫ ((tensorFun B).mapId (d.dual, A)).hom) ≫
        (ρ_ (braid A d.dual)).hom ≫ (λ_ (braid A d.dual)).inv := by
  rw [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, ← Category.assoc ((braidNat d.T (𝟙 d.dual)).inv),
    ← braidNat_natural_inv d.triangle.inv (𝟙 (𝟙 d.dual)), braidNat_id_id_inv]
  simp only [Category.assoc, Bicategory.inv_hom_whiskerRight, Category.comp_id]

/-- (B3) The slot's content: the conjugated `(△ ⊗ U)⁻¹ ; π₀`, read between the two slot forms, is `U ⊗ △⁻¹`, the unit constraint
and the unit of `E ⊣ E*` (the mirror of the left's `dtbSlotContent`, with `T_A` for `T*_A`). -/
theorem dtrbSlotContent :
    (whiskerLeftIso (braid d.dual A) (braidNat d.T (𝟙 d.dual)) ≪⊗≫ whiskerRightIso (syllepsis d.dual A) (𝟙 d.dual ⊗ₘ d.T) ≪⊗≫ Iso.refl _ :
        (braid d.dual A ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual) ≅ 𝟙 d.dual ⊗ₘ d.T).inv ≫
      braid d.dual A ◁ (((pentRTriangleTensor d).inv ≫ pentRPiZ0 d) ▷ braid A d.dual) ≫
      (Iso.refl _ ≪⊗≫ whiskerRightIso (syllepsis d.dual A) (d.ev ≫ d.evDual ≫ braid d.dual A ≫ braid A d.dual) ≪⊗≫ whiskerLeftIso (d.ev ≫ d.evDual) (syllepsis d.dual A) ≪⊗≫ Iso.refl _ :
        (braid d.dual A ≫ (braid A d.dual ≫ d.ev ≫ d.evDual ≫ braid d.dual A) ≫ braid A d.dual) ≅ d.ev ≫ d.evDual).hom =
    tlM d.dual d.triangle.inv ≫ (tensorIdIso d.dual A).hom ≫ d.evUnit := by
  simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    Iso.refl_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerRightIso_inv, pentRTriangleTensor_inv, pentRPiZ0, Category.assoc, Category.id_comp, Category.comp_id,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso]
  simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp]
  have hK := congrArg (fun z => braid d.dual A ◁ z) (dtrbKey1 d)
  simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc] at hK
  rw [reassoc_of% hK, ← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.whiskerLeft_comp,
    reassoc_of% dtbPullOut (braid d.dual A) (braid A d.dual) (syllepsis d.dual A).inv]
  simp only [tlM, tensorIdIso, Category.assoc]
  refine congrArg (fun z => (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ d.triangle.inv) ≫ ((tensorFun B).mapId (d.dual, A)).hom ≫ z) ?_
  calc _ = ((λ_ (𝟙 (d.dual ⊗ A))).inv ≫ (syllepsis d.dual A).inv ▷ 𝟙 (d.dual ⊗ A) ≫
          (α_ (braid d.dual A) (braid A d.dual) (𝟙 (d.dual ⊗ A))).hom ≫ braid d.dual A ◁ (ρ_ (braid A d.dual)).hom ≫
          braid d.dual A ◁ (λ_ (braid A d.dual)).inv ≫ braid d.dual A ◁ ((syllepsis A d.dual).inv ▷ braid A d.dual) ≫
          braid d.dual A ◁ ((braid A d.dual ◁ (λ_ (braid d.dual A)).inv) ▷ braid A d.dual)) ≫
        (braid d.dual A ◁ ((braid A d.dual ◁ (d.evUnit ▷ braid d.dual A)) ▷ braid A d.dual) ≫
          braid d.dual A ◁ (α_ (braid A d.dual) ((d.ev ≫ d.evDual) ≫ braid d.dual A) (braid A d.dual)).hom ≫
          braid d.dual A ◁ (braid A d.dual ◁ (α_ (d.ev ≫ d.evDual) (braid d.dual A) (braid A d.dual)).hom) ≫
          (α_ (braid d.dual A) (braid A d.dual) ((d.ev ≫ d.evDual) ≫ braid d.dual A ≫ braid A d.dual)).inv ≫
          (syllepsis d.dual A).hom ▷ ((d.ev ≫ d.evDual) ≫ braid d.dual A ≫ braid A d.dual) ≫
          (λ_ ((d.ev ≫ d.evDual) ≫ braid d.dual A ≫ braid A d.dual)).hom ≫ (d.ev ≫ d.evDual) ◁ (syllepsis d.dual A).hom ≫
          (ρ_ (d.ev ≫ d.evDual)).hom) := by
        bicategory
    _ = ((λ_ (𝟙 (d.dual ⊗ A))).inv ≫ (syllepsis d.dual A).inv ▷ 𝟙 (d.dual ⊗ A) ≫
          (α_ (braid d.dual A) (braid A d.dual) (𝟙 (d.dual ⊗ A))).hom ≫ braid d.dual A ◁ (ρ_ (braid A d.dual)).hom ≫
          braid d.dual A ◁ (λ_ (braid A d.dual)).inv ≫ braid d.dual A ◁ ((syllepsis A d.dual).inv ▷ braid A d.dual) ≫
          braid d.dual A ◁ ((braid A d.dual ◁ (λ_ (braid d.dual A)).inv) ▷ braid A d.dual)) ≫
        (braid d.dual A ◁ (α_ (braid A d.dual) (𝟙 (d.dual ⊗ A) ≫ braid d.dual A) (braid A d.dual)).hom ≫
          braid d.dual A ◁ (braid A d.dual ◁ (α_ (𝟙 (d.dual ⊗ A)) (braid d.dual A) (braid A d.dual)).hom) ≫
          (α_ (braid d.dual A) (braid A d.dual) (𝟙 (d.dual ⊗ A) ≫ braid d.dual A ≫ braid A d.dual)).inv ≫
          (syllepsis d.dual A).hom ▷ (𝟙 (d.dual ⊗ A) ≫ braid d.dual A ≫ braid A d.dual) ≫
          (λ_ (𝟙 (d.dual ⊗ A) ≫ braid d.dual A ≫ braid A d.dual)).hom ≫ 𝟙 (d.dual ⊗ A) ◁ (syllepsis d.dual A).hom ≫
          (ρ_ (𝟙 (d.dual ⊗ A))).hom ≫ d.evUnit) := by
        rw [dtbEvOut (braid d.dual A) (braid A d.dual) (syllepsis d.dual A) d.evUnit]
    _ = ((syllepsis d.dual A).inv ≫
          braid d.dual A ◁ ((λ_ (braid A d.dual)).inv ≫ (syllepsis A d.dual).inv ▷ braid A d.dual ≫
            (α_ (braid A d.dual) (braid d.dual A) (braid A d.dual)).hom) ≫
          (α_ (braid d.dual A) (braid A d.dual) (braid d.dual A ≫ braid A d.dual)).inv ≫
          (syllepsis d.dual A).hom ▷ (braid d.dual A ≫ braid A d.dual) ≫ (λ_ (braid d.dual A ≫ braid A d.dual)).hom ≫
          (syllepsis d.dual A).hom) ≫ d.evUnit := by
        bicategory
    _ = d.evUnit := by
        rw [dtbZigzag (braid d.dual A) (braid A d.dual) (syllepsis d.dual A) (syllepsis A d.dual)
          (SymmetricMonoidalBicategory.syllepsis_symmetry d.dual A), Category.id_comp]

/-- The engine's `Iso.refl _ ≪⊗≫ slotConj Z T ≪⊗≫ Iso.refl _` is `slotConj Z T` (rest `T` generic), its `hom`. -/
theorem dtrbConjWrap_hom (Z : A ⊗ d.dual ⟶ A ⊗ d.dual) (T : B) :
    (Iso.refl _ ≪⊗≫ slotConj Z T ≪⊗≫ Iso.refl _ :
      ((assocInv d.dual A T ≫ (braid d.dual A ⊗ₘ 𝟙 T)) ≫ assoc A d.dual T) ≫
        (assocInv A d.dual T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ≫
        ((assocInv A d.dual T ≫ (braid A d.dual ⊗ₘ 𝟙 T)) ≫ assoc d.dual A T) ≅
      assocInv d.dual A T ≫ ((braid d.dual A ≫ Z ≫ braid A d.dual) ⊗ₘ 𝟙 T) ≫ assoc d.dual A T).hom =
    (slotConj Z T).hom := by
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  bicategory

/-- The same for the inverse. -/
theorem dtrbConjWrap_inv (Z : A ⊗ d.dual ⟶ A ⊗ d.dual) (T : B) :
    (Iso.refl _ ≪⊗≫ slotConj Z T ≪⊗≫ Iso.refl _ :
      ((assocInv d.dual A T ≫ (braid d.dual A ⊗ₘ 𝟙 T)) ≫ assoc A d.dual T) ≫
        (assocInv A d.dual T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ≫
        ((assocInv A d.dual T ≫ (braid A d.dual ⊗ₘ 𝟙 T)) ≫ assoc d.dual A T) ≅
      assocInv d.dual A T ≫ ((braid d.dual A ≫ Z ≫ braid A d.dual) ⊗ₘ 𝟙 T) ≫ assoc d.dual A T).inv =
    (slotConj Z T).inv := by
  simp only [bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, Category.id_comp, Category.comp_id]
  bicategory

/-- `tlComp₃₁` of the wrapped `slotConj`, its `hom`: the tensorator then `U_A ⊗ slotConj`. -/
theorem dtrbC31hom (Z : A ⊗ d.dual ⟶ A ⊗ d.dual) (T : B) :
    (tlComp₃₁ A ((Iso.refl _ ≪⊗≫ slotConj Z T ≪⊗≫ Iso.refl _))).hom =
      (tensorLeftComp₃ A _ _ _).hom ≫ tlM A (slotConj Z T).hom := by
  rw [tlComp₃₁, Iso.trans_hom, tlWhisk_hom, dtrbConjWrap_hom]

/-- `tlComp₃₁` of the wrapped `slotConj`, its `inv`. -/
theorem dtrbC31inv (Z : A ⊗ d.dual ⟶ A ⊗ d.dual) (T : B) :
    (tlComp₃₁ A ((Iso.refl _ ≪⊗≫ slotConj Z T ≪⊗≫ Iso.refl _))).inv =
      tlM A (slotConj Z T).inv ≫ (tensorLeftComp₃ A _ _ _).inv := by
  rw [tlComp₃₁, Iso.trans_inv, tlWhisk_inv, dtrbConjWrap_inv]

/-- (B1) The slot conjugations around the slot map: the conjugated slot map (`slotConj_natural₂`, the tensorator's naturality). -/
theorem dtrbConjStep {Z₁ Z₀ : A ⊗ d.dual ⟶ A ⊗ d.dual} (θ : Z₁ ⟶ Z₀) :
    (tlComp₃₁ A ((Iso.refl _ ≪⊗≫ slotConj Z₁ (dtrbX d) ≪⊗≫ Iso.refl _))).inv ≫ dtrbSMc d θ ≫
        (tlComp₃₁ A ((Iso.refl _ ≪⊗≫ slotConj Z₀ (dtrbX d) ≪⊗≫ Iso.refl _))).hom =
      tlM A (slotCell (braid d.dual A ◁ θ ▷ braid A d.dual) (dtrbX d)) := by
  have hm := tlC3_mid A ((assocInv d.dual A (dtrbX d) ≫ (braid d.dual A ⊗ₘ 𝟙 (dtrbX d))) ≫ assoc A d.dual (dtrbX d))
    ((assocInv A d.dual (dtrbX d) ≫ (braid A d.dual ⊗ₘ 𝟙 (dtrbX d))) ≫ assoc d.dual A (dtrbX d)) (slotCell θ (dtrbX d))
  rw [dtrbC31inv, dtrbC31hom]
  unfold dtrbSMc
  simp only [Category.assoc]
  rw [reassoc_of% hm, tlM_comp, tlM_comp, slotConj_natural₂, Iso.inv_hom_id_assoc]

/-- The unit slot followed by the slot cell of the unit constraint and of `evUnit` is `evUnitSlotGen` (rest `T` generic). -/
theorem dtrbUnitSlotTail (T : B) :
    (unitSlot d.dual A T).inv ≫ slotCell (tensorIdIso d.dual A).hom T ≫ slotCell d.evUnit T =
      evUnitSlotGen d T := by
  have hc : (tensorIdLeft d.dual A (𝟙 T)).inv ▷ assoc d.dual A T ≫
      (tensorFun B).map₂ ((tensorIdIso d.dual A).hom ×ₘ 𝟙 (𝟙 T)) ▷ assoc d.dual A T = 𝟙 _ := by
    rw [← Bicategory.comp_whiskerRight, tensorIdLeft, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
      ← PrelaxFunctor.map₂_comp, tensorIdIso]
    rw [show (((tensorFun B).mapId (d.dual, A)).inv ×ₘ 𝟙 (𝟙 T)) ≫ (((tensorFun B).mapId (d.dual, A)).hom ×ₘ 𝟙 (𝟙 T)) =
      𝟙 _ from Prod.ext (by simp) (by simp)]
    rw [PrelaxFunctor.map₂_id, Bicategory.id_whiskerRight]
  simp only [unitSlot, slotCell, Iso.trans_inv, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, Category.assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc, Bicategory.comp_whiskerRight]
  rw [hc, Category.comp_id]
  simp only [evUnitSlotGen]

/-- (B4) The box `T_A` read as the slot `U ⊗ T_A`, then the slot's content collapsed and `C_E`: the box collapsed, the unit slot
and `C_E` (`slotBoxUpper_natural`, `slotBoxUpper_id`; rest `T` generic). -/
theorem dtrbUnitStep (T : B) :
    (slotBoxUpper d.T T).inv ≫
        slotCell (tlM d.dual d.triangle.inv ≫ (tensorIdIso d.dual A).hom ≫ d.evUnit) T =
      tlM d.dual (dtrbTriangleTensorGen d T).inv ≫ (tensorIdIso d.dual (A ⊗ T)).hom ≫ evUnitSlotGen d T := by
  have h1 := congrArg Iso.hom (slotBoxUpper_natural (y₁ := d.dual) d.triangle.symm T)
  simp only [Iso.trans_hom, slotIso_hom_eq_slotCell, tlWhisk_hom, Iso.symm_hom] at h1
  have h2 : (slotBoxUpper d.T T).inv ≫ slotCell (tlM d.dual d.triangle.inv) T =
      tlM d.dual (trWhisk d.triangle.symm T).hom ≫ (slotBoxUpper (𝟙 A) T).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h3 : (trWhisk d.triangle.symm T).hom = (tensorFun B).map₂ (d.triangle.inv ×ₘ 𝟙 (𝟙 T)) := by
    simp [trWhisk]
  rw [← slotCell_comp, ← slotCell_comp, reassoc_of% h2, slotBoxUpper_id, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, tlWhisk_hom]
  simp only [Category.assoc]
  rw [dtrbUnitSlotTail, dtrbTriangleTensorGen_inv, ← tlM_comp, h3, Category.assoc]
  rfl

/-- The slot map on the slot's block is functorial. -/
theorem dtrbSMc_comp {Z Z' Z'' : A ⊗ d.dual ⟶ A ⊗ d.dual} (π : Z ⟶ Z') (π' : Z' ⟶ Z'') :
    dtrbSMc d π ≫ dtrbSMc d π' = dtrbSMc d (π ≫ π') := by
  unfold dtrbSMc
  rw [← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight, tlM_comp, slotCell_comp]

/-- (3b) The eight slot cells are the collapse of the box and `C_E` at the rest `X`. -/
theorem dtrbPhi_eq : dtrbPhi d = dtrbK d ≫ evCEGen d (dtrbX d) := by
  unfold dtrbPhi
  rw [← Category.assoc (dtrbSMc d _), dtrbSMc_comp, reassoc_of% dtrbConjStep, reassoc_of% dtbIsoStep, dtrbSlotContent,
    tlWhisk_inv, ← Category.assoc, tlM_comp, dtrbUnitStep]
  unfold dtrbK evCEGen
  rw [tlWhisk_hom, tlWhisk_hom, tlWhisk_hom, Iso.symm_hom, ← tlM_comp, ← tlM_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

section Tail

variable (M N P : A ⟶ A) (R : A ⊗ d.dual ⟶ unitObj B)

/-- `E_d`: the sink `d.ev` on the last pair of the rest, under three strands. -/
abbrev dtrbEd : A ⊗ (d.dual ⊗ (A ⊗ dtrbX d)) ⟶ A ⊗ (d.dual ⊗ (A ⊗ d.dual)) :=
  𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))

/-- The block `P` on the top strand. -/
abbrev dtrbPb : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) ⟶ A ⊗ (d.dual ⊗ (A ⊗ d.dual)) := P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))

/-- The tail below the slot's block: `E_d, P, C*_2, R`. -/
abbrev dtrbTail : A ⊗ (d.dual ⊗ (A ⊗ dtrbX d)) ⟶ unitObj B := dtrbEd d ≫ dtrbPb d P ≫ dtbC7 d ≫ R

/-- (3a) The eight slot cells of the detour are `dtrbPhi` on the slot's block, up to the associator. -/
theorem dtrbSlotA :
    (dtrGBStep3 d M N P R).inv ≫ (dtrGBStep2 d M N P R).inv ≫ (dtrGBStep1 d M N P R).inv ≫
        dtrGSlotMap d M N P R (pentRTriangleTensor d).inv ≫ dtrGSlotMap d M N P R (pentRPiZ0 d) ≫
        (dtrGRStep1 d M N P R).hom ≫ (dtrGRStep2 d M N P R).hom ≫ (dtrGRStep3 d M N P R).hom =
      dtrbPhi d ▷ dtrbTail d P R ≫ (α_ (dtrbE6 d (dtrbX d)) (dtrbEy d (dtrbX d)) (dtrbTail d P R)).hom := by
  simp only [dtrGBStep1, dtrGBStep2, dtrGBStep3, dtrGSlotMap, dtrGRStep1, dtrGRStep2, dtrGRStep3, dtrbPhi, dtrbSMc,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, Category.assoc]
  bicategory

/-- **(3) The slot**: from the box `T_A` under two strands to `E_6 ⊙ E*_y` at the rest `X`: the slot forms, the slot maps
`(△ ⊗ U)⁻¹`, `π₀`, the conjugation and the syllepsis cancellations, `slotSinkSrc` — equal `dtrbK` then `C_E`. -/
theorem dtrbSlot :
    (dtrGBStep3 d M N P R).inv ≫ (dtrGBStep2 d M N P R).inv ≫ (dtrGBStep1 d M N P R).inv ≫
        dtrGSlotMap d M N P R (pentRTriangleTensor d).inv ≫ dtrGSlotMap d M N P R (pentRPiZ0 d) ≫
        (dtrGRStep1 d M N P R).hom ≫ (dtrGRStep2 d M N P R).hom ≫ (dtrGRStep3 d M N P R).hom =
      (dtrbK d ≫ evCEGen d (dtrbX d)) ▷ dtrbTail d P R ≫
        (α_ (dtrbE6 d (dtrbX d)) (dtrbEy d (dtrbX d)) (dtrbTail d P R)).hom := by
  rw [dtrbSlotA, dtrbPhi_eq]


/-! ### The right side of the brick through the square -/

/-- The right side of the brick through the square: `P_C` on `C*_2 ⊙ C_5` under `E_d, P` is `C*_2 ◁ dtbLT⁻¹` (the triangle `T_A`
closed in place) followed by `rdtLHS` (`C_E` after `C*_2`, then `E*_y ⊙ C*_2` collapsed under `E_6`), whiskered by the rest
(`rightDualTriangle_events`). -/
theorem dtrBrickRHS_eq :
    dtrBrickRHS d M N P R =
      dtrbEd d ◁ (dtrbPb d P ◁
        (dtbC7 d ◁ ((α_ (dtbC1 d) (dtbEx d) R).inv ≫ (dtbLT d).inv ▷ R ≫ (λ_ R).hom) ≫
          (λ_ (dtbC7 d ≫ R)).inv ≫ dtbCE d ▷ (dtbC7 d ≫ R) ≫ (α_ (dtbEx d) (dtbE8 d) (dtbC7 d ≫ R)).hom ≫
          dtbEx d ◁ ((α_ (dtbE8 d) (dtbC7 d) R).inv ≫ (dtbUT d).inv ▷ R ≫ (λ_ R).hom))) := by
  unfold dtrBrickRHS
  have h : (α_ (dtbC7 d) (dtbC1 d) (dtbEx d ≫ R)).inv ≫ pairCancel d.coevDual d.coev d.coevCounit ▷ (dtbEx d ≫ R) ≫
      (λ_ (dtbEx d ≫ R)).hom =
    dtbC7 d ◁ ((α_ (dtbC1 d) (dtbEx d) R).inv ≫ (dtbLT d).inv ▷ R ≫ (λ_ R).hom) ≫ rdtRHS d ▷ R := by
    symm
    calc _ = dtbC7 d ◁ ((α_ (dtbC1 d) (dtbEx d) R).inv ≫ ((dtbLT d).inv ≫ (dtbLT d).hom) ▷ R ≫ (α_ (dtbC1 d) (dtbEx d) R).hom) ≫
        (α_ (dtbC7 d) (dtbC1 d) (dtbEx d ≫ R)).inv ≫ pairCancel d.coevDual d.coev d.coevCounit ▷ (dtbEx d ≫ R) ≫
        (λ_ (dtbEx d ≫ R)).hom := by
          simp only [rdtRHS, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
          bicategory
      _ = _ := by
          rw [Iso.inv_hom_id, Bicategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
            Category.id_comp]
  rw [h, ← rightDualTriangle_events]
  simp only [rdtLHS, Bicategory.comp_whiskerRight]
  bicategory

/-! ### (3a, the `P` direction) `C_E` passes the block `P` -/

/-- `dtbCE` as `U_A ⊗ (unit slot ; slotSinkSrc)` between the unit constraint and the tensorator. -/
theorem dtrbCE_eq :
    dtbCE d = (tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))).inv ≫
      tlM A (dtbEvUnitSlot d ≫ (slotSinkSrc d.ev d.evDual d.dual).hom) ≫
      (tensorLeftComp A (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)
        (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).inv := by
  rw [dtbCE, tlComp₁₂, Iso.trans_hom, Iso.symm_hom, tlWhisk_hom, ← tlM_comp, Category.assoc]

/-- (3a, `P`) `C_E` then `E*_y`, `E_6` slid down past `P ⊗ U` (`blockInterchange`) is `P ⊗ U` then `C_E`
(`blockInterchange_natural_right`, `blockInterchange_comp_right`, `blockInterchange_id_right_hom`). -/
theorem dtrbCEPastP :
    dtbCE d ▷ dtrbPb d P ≫ (α_ (dtbEx d) (dtbE8 d) (dtrbPb d P)).hom ≫
        dtbEx d ◁ (blockInterchange P (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).hom ≫
        (α_ (dtbEx d) (P ⊗ₘ 𝟙 d.dual) (dtbE8 d)).inv ≫
        (blockInterchange P (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)).hom ▷ dtbE8 d ≫
        (α_ (dtrbPb d P) (dtbEx d) (dtbE8 d)).hom =
      (λ_ (dtrbPb d P)).hom ≫ (ρ_ (dtrbPb d P)).inv ≫ dtrbPb d P ◁ dtbCE d := by
  have hc := congrArg Iso.hom (blockInterchange_comp_right P (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)
    (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom, squarePaste_hom,
    Category.assoc] at hc
  have hn := blockInterchange_natural_right P (dtbEvUnitSlot d ≫ (slotSinkSrc d.ev d.evDual d.dual).hom)
  have hid := blockInterchange_id_right_hom (Y := d.dual ⊗ (A ⊗ d.dual)) P
  rw [dtrbCE_eq]
  calc _ = (tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))).inv ▷ dtrbPb d P ≫
        tlM A (dtbEvUnitSlot d ≫ (slotSinkSrc d.ev d.evDual d.dual).hom) ▷ dtrbPb d P ≫
        ((tensorLeftComp A (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)
            (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).inv ▷ dtrbPb d P ≫ (α_ _ _ _).hom ≫
          dtbEx d ◁ (blockInterchange P (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).hom ≫
          (α_ _ _ _).inv ≫ (blockInterchange P (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)).hom ▷ dtbE8 d ≫
          (α_ _ _ _).hom ≫ dtrbPb d P ◁ (tensorLeftComp A (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)
            (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).hom) ≫
        dtrbPb d P ◁ (tensorLeftComp A (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)
          (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).inv := by
        simp only [Bicategory.comp_whiskerRight, Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id,
          Bicategory.whiskerLeft_id, Category.comp_id]
    _ = (tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))).inv ▷ dtrbPb d P ≫
        (tlM A (dtbEvUnitSlot d ≫ (slotSinkSrc d.ev d.evDual d.dual).hom) ▷ dtrbPb d P ≫
          (blockInterchange P ((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ≫
            (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))).hom) ≫
        dtrbPb d P ◁ (tensorLeftComp A (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)
          (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).inv := by
        rw [← hc]
        simp only [Category.assoc]
    _ = (tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))).inv ▷ dtrbPb d P ≫
        ((blockInterchange P (𝟙 (d.dual ⊗ (A ⊗ d.dual)))).hom ≫
          dtrbPb d P ◁ tlM A (dtbEvUnitSlot d ≫ (slotSinkSrc d.ev d.evDual d.dual).hom)) ≫
        dtrbPb d P ◁ (tensorLeftComp A (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)
          (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).inv := by
        rw [hn]
    _ = _ := by
        rw [hid]
        simp only [tensorIdIso, Category.assoc, Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight_assoc,
          Iso.inv_hom_id, Bicategory.id_whiskerRight, Category.id_comp]

/-! ### (4) The back: generic facts for the pair slides -/

omit [SymmetricMonoidalBicategory B] in
/-- From the split identity of a pair (open at the top, the pair carried down past `w`, equals the box carried down then
opened at the bottom), the pair carried up: `(squarePaste σ τ)⁻¹` is: close at the bottom, the box up, open at the top. -/
theorem dtrbSplitUp {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} {f : X ⟶ X''} {g : Y ⟶ Y''}
    (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') (G : f ≅ a ≫ b) (C : f ≫ w'' ≅ w ≫ g) (DD : g ≅ a' ≫ b')
    (H : G.hom ▷ w'' ≫ (squarePaste σ τ).hom = C.hom ≫ w ◁ DD.hom) :
    (squarePaste σ τ).inv = w ◁ DD.inv ≫ C.inv ≫ G.hom ▷ w'' := by
  rw [← cancel_mono (squarePaste σ τ).hom, Iso.inv_hom_id, Category.assoc, Category.assoc, H, ← Category.assoc C.inv,
    Iso.inv_hom_id, Category.id_comp, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id]

omit [SymmetricMonoidalBicategory B] in
/-- Two cells on disjoint segments commute: `X` on the first two factors, `Y` on the rest (the interchange law). -/
theorem dtrbSwapL {a₀ b₀ b₁ c₀ e₀ : B} {p : a₀ ⟶ b₀} {q : b₀ ⟶ c₀} {r₁ : a₀ ⟶ b₁} {r₂ : b₁ ⟶ c₀} {w w' : c₀ ⟶ e₀}
    (X : p ≫ q ⟶ r₁ ≫ r₂) (Y : w ⟶ w') :
    (α_ p q w).inv ≫ X ▷ w ≫ (α_ r₁ r₂ w).hom ≫ r₁ ◁ (r₂ ◁ Y) =
      p ◁ (q ◁ Y) ≫ (α_ p q w').inv ≫ X ▷ w' ≫ (α_ r₁ r₂ w').hom := by
  calc (α_ p q w).inv ≫ X ▷ w ≫ (α_ r₁ r₂ w).hom ≫ r₁ ◁ (r₂ ◁ Y)
      = (α_ p q w).inv ≫ (X ▷ w ≫ (r₁ ≫ r₂) ◁ Y) ≫ (α_ r₁ r₂ w').hom := by bicategory
    _ = (α_ p q w).inv ≫ ((p ≫ q) ◁ Y ≫ X ▷ w') ≫ (α_ r₁ r₂ w').hom := by rw [← Bicategory.whisker_exchange]
    _ = p ◁ (q ◁ Y) ≫ (α_ p q w').inv ≫ X ▷ w' ≫ (α_ r₁ r₂ w').hom := by bicategory


omit [SymmetricMonoidalBicategory B] in
/-- `dtrbSwapL` under a left whisker, with a rest. -/
theorem dtrbSwapL' {a₀ b₀ b₁ c₀ e₀ z : B} (f : z ⟶ a₀) {p : a₀ ⟶ b₀} {q : b₀ ⟶ c₀} {r₁ : a₀ ⟶ b₁} {r₂ : b₁ ⟶ c₀}
    {w w' : c₀ ⟶ e₀} (X : p ≫ q ⟶ r₁ ≫ r₂) (Y : w ⟶ w') {u : z ⟶ e₀} (Z : f ≫ (r₁ ≫ r₂ ≫ w') ⟶ u) :
    f ◁ ((α_ p q w).inv ≫ X ▷ w ≫ (α_ r₁ r₂ w).hom) ≫ f ◁ (r₁ ◁ (r₂ ◁ Y)) ≫ Z =
      f ◁ (p ◁ (q ◁ Y)) ≫ f ◁ ((α_ p q w').inv ≫ X ▷ w' ≫ (α_ r₁ r₂ w').hom) ≫ Z := by
  rw [← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.whiskerLeft_comp_assoc, Category.assoc, Category.assoc,
    dtrbSwapL X Y]

omit [SymmetricMonoidalBicategory B] in
/-- The inverse of a pasted square, explicitly. -/
theorem dtrbSquarePaste_inv {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') :
    (squarePaste σ τ).inv =
      (α_ w a' b').inv ≫ σ.inv ▷ b' ≫ (α_ a w' b').hom ≫ a ◁ τ.inv ≫ (α_ a b w'').inv := by
  simp [squarePaste]

/-! ### (4) The back: the three split identities (the obstacles `E_d`, `P`, `C*_2`) -/

/-- `lowerTriangleOpen_slide d e` folded as a split identity (`squarePaste`), ready for `tlComp_lift_split`. -/
theorem dtrbHEd :
    (d.lowerTriangleOpen (dtrbX d)).hom ▷ (𝟙 A ⊗ₘ dtrbE d) ≫
        (squarePaste (srcBottomPast d.coev (𝟙 A ⊗ₘ dtrbE d)).symm
          (tlComp₂₂ A (sinkBottomPast d.ev (dtrbE d))).symm).hom =
      (blockInterchange d.T (dtrbE d)).symm.hom ≫ (𝟙 A ⊗ₘ dtrbE d) ◁ (d.lowerTriangleOpen d.dual).hom := by
  rw [squarePaste_hom]
  simp only [Iso.symm_hom]
  exact d.lowerTriangleOpen_slide (dtrbE d)

/-- The split identity at `E_d`, lifted through the two wrappers `U_A ⊗ (U_{A*} ⊗ −)`. -/
theorem dtrbHEd₂ :
    (tlComp₁₂ A (tlComp₁₂ d.dual (d.lowerTriangleOpen (dtrbX d)))).hom ▷ dtrbEd d ≫
        (squarePaste (tlComp₂₂ A (tlComp₂₂ d.dual (srcBottomPast d.coev (𝟙 A ⊗ₘ dtrbE d)).symm))
          (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.ev (dtrbE d))).symm))).hom =
      (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange d.T (dtrbE d)).symm)).hom ≫
        dtrbEd d ◁ (tlComp₁₂ A (tlComp₁₂ d.dual (d.lowerTriangleOpen d.dual))).hom :=
  tlComp_lift_split A (tlComp_lift_split d.dual (dtrbHEd d))

/-- The split identity at `C*_2` (G3's `sinkBottomPast_split`). -/
theorem dtrbHC7 :
    (tlComp₁₂ A (tlComp₁₂ d.dual (d.lowerTriangleOpen d.dual))).hom ▷ dtbC7 d ≫
        (squarePaste (sinkBottomPast d.coevDual (dtbC1 d)) (sinkBottomPast d.coevDual (dtbEx d))).hom =
      (sinkBottomPast d.coevDual (d.T ⊗ₘ 𝟙 d.dual)).hom ≫ dtbC7 d ◁ (d.lowerTriangleOpen d.dual).hom :=
  sinkBottomPast_split d.coevDual (d.lowerTriangleOpen d.dual)

/-- The split identity at `P` (`blockInterchange_natural_right`, `blockInterchange_comp_right`). -/
theorem dtrbHP :
    (tlComp₁₂ A (tlComp₁₂ d.dual (d.lowerTriangleOpen d.dual))).hom ▷ dtrbPb d P ≫
        (squarePaste (blockInterchange P (𝟙 d.dual ⊗ₘ dtbC1 d)) (blockInterchange P (𝟙 d.dual ⊗ₘ dtbEx d))).hom =
      (blockInterchange P (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 d.dual))).hom ≫
        dtrbPb d P ◁ (tlComp₁₂ A (tlComp₁₂ d.dual (d.lowerTriangleOpen d.dual))).hom := by
  have hc := congrArg Iso.hom (blockInterchange_comp_right P (𝟙 d.dual ⊗ₘ dtbC1 d) (𝟙 d.dual ⊗ₘ dtbEx d))
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom] at hc
  have hn := blockInterchange_natural_right P (tlComp₁₂ d.dual (d.lowerTriangleOpen d.dual)).hom
  have hG : (tlComp₁₂ A (tlComp₁₂ d.dual (d.lowerTriangleOpen d.dual))).hom =
      tlM A (tlComp₁₂ d.dual (d.lowerTriangleOpen d.dual)).hom ≫
        (tensorLeftComp A (𝟙 d.dual ⊗ₘ dtbC1 d) (𝟙 d.dual ⊗ₘ dtbEx d)).inv := by
    rw [tlComp₁₂, Iso.trans_hom, Iso.symm_hom, tlWhisk_hom]
  calc _ = tlM A (tlComp₁₂ d.dual (d.lowerTriangleOpen d.dual)).hom ▷ dtrbPb d P ≫
        ((tensorLeftComp A (𝟙 d.dual ⊗ₘ dtbC1 d) (𝟙 d.dual ⊗ₘ dtbEx d)).inv ▷ dtrbPb d P ≫
          (squarePaste (blockInterchange P (𝟙 d.dual ⊗ₘ dtbC1 d)) (blockInterchange P (𝟙 d.dual ⊗ₘ dtbEx d))).hom ≫
          dtrbPb d P ◁ (tensorLeftComp A (𝟙 d.dual ⊗ₘ dtbC1 d) (𝟙 d.dual ⊗ₘ dtbEx d)).hom) ≫
        dtrbPb d P ◁ (tensorLeftComp A (𝟙 d.dual ⊗ₘ dtbC1 d) (𝟙 d.dual ⊗ₘ dtbEx d)).inv := by
        rw [hG]
        simp only [Bicategory.comp_whiskerRight, Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id,
          Bicategory.whiskerLeft_id, Category.comp_id]
    _ = tlM A (tlComp₁₂ d.dual (d.lowerTriangleOpen d.dual)).hom ▷ dtrbPb d P ≫
        (blockInterchange P ((𝟙 d.dual ⊗ₘ dtbC1 d) ≫ (𝟙 d.dual ⊗ₘ dtbEx d))).hom ≫
        dtrbPb d P ◁ (tensorLeftComp A (𝟙 d.dual ⊗ₘ dtbC1 d) (𝟙 d.dual ⊗ₘ dtbEx d)).inv := by
        rw [← hc]
    _ = _ := by
        rw [reassoc_of% hn, hG, Bicategory.whiskerLeft_comp]

/-! ### (4) The back: the seven cells -/

/-- `C_5` inside two strands at the rest `A ⊗ A*`. -/
abbrev dtrbC1in : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) ⟶ A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) :=
  𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ dtbC1 d)
/-- `E_6` inside two strands at the rest `A*`. -/
abbrev dtrbE6in : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⟶ A ⊗ (d.dual ⊗ (A ⊗ d.dual)) :=
  𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ dtbEx d)
/-- `C_5` inside two strands at the rest `A ⊗ X` (the top). -/
abbrev dtrbC1top : A ⊗ (d.dual ⊗ (A ⊗ dtrbX d)) ⟶ A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ dtrbX d)))) :=
  𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ dtrbC1 d (A ⊗ dtrbX d))
/-- `E_6` inside two strands at the rest `X` (the top). -/
abbrev dtrbE6top : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ dtrbX d)))) ⟶ A ⊗ (d.dual ⊗ (A ⊗ dtrbX d)) :=
  𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ dtrbE6 d (dtrbX d))
/-- `E_d` under the top pair of `C_5`. -/
abbrev dtrbEdBig : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ dtrbX d)))) ⟶ A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) :=
  𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ dtrbE d))))
/-- `P` on the top strand above the rest with `C_5` inside. -/
abbrev dtrbPbig : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⟶ A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) :=
  P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))
/-- `C*_2` at the rest with `C_5` inside. -/
abbrev dtrbC7big : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⟶ A ⊗ (d.dual ⊗ (A ⊗ d.dual)) :=
  dtrbC7 d (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))
/-- The box `T_A` on the third strand at the rest `A*`. -/
abbrev dtrbTboxD : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) ⟶ A ⊗ (d.dual ⊗ (A ⊗ d.dual)) := 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 d.dual))
/-- The box `T_A` on the third strand at the rest `X`. -/
abbrev dtrbTboxX : A ⊗ (d.dual ⊗ (A ⊗ dtrbX d)) ⟶ A ⊗ (d.dual ⊗ (A ⊗ dtrbX d)) := 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 (dtrbX d)))

/-- The seven cells of the back, explicitly. -/
theorem dtrbBack_cells :
    (dtrGBStep10 d M N P R).inv ≫ (dtrGBStep9 d M N P R).inv ≫ (dtrGBStep8 d M N P R).inv ≫ (dtrGBStep7 d M N P R).inv ≫
        (dtrGBStep6 d M N P R).inv ≫ (dtrGBStep5 d M N P R).inv ≫ (dtrGBStep4 d M N P R).inv =
      dtrbEd d ◁ (dtrbPb d P ◁ ((α_ _ _ _).inv ≫ (sinkBottomPast d.coevDual (dtbC1 d)).inv ▷ (dtbEx d ≫ R) ≫ (α_ _ _ _).hom)) ≫
      dtrbEd d ◁ ((α_ _ _ _).inv ≫ (blockInterchange P (𝟙 d.dual ⊗ₘ dtbC1 d)).inv ▷ (dtrbC7big d ≫ dtbEx d ≫ R) ≫ (α_ _ _ _).hom) ≫
      ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (srcBottomPast d.coev (𝟙 A ⊗ₘ dtrbE d)).symm)).inv ▷
        (dtrbPbig d P ≫ dtrbC7big d ≫ dtbEx d ≫ R) ≫ (α_ _ _ _).hom) ≫
      dtrbC1top d ◁ (dtrbEdBig d ◁ (dtrbPbig d P ◁ ((α_ _ _ _).inv ≫ (sinkBottomPast d.coevDual (dtbEx d)).inv ▷ R ≫ (α_ _ _ _).hom))) ≫
      dtrbC1top d ◁ (dtrbEdBig d ◁ ((α_ _ _ _).inv ≫ (blockInterchange P (𝟙 d.dual ⊗ₘ dtbEx d)).inv ▷ (dtbC7 d ≫ R) ≫ (α_ _ _ _).hom)) ≫
      dtrbC1top d ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.ev (dtrbE d)).symm))).inv ▷
        (dtrbPb d P ≫ dtbC7 d ≫ R) ≫ (α_ _ _ _).hom) ≫
      ((α_ _ _ _).inv ≫ (tlComp₁₂ A (tlComp₁₂ d.dual (d.lowerTriangleOpen (dtrbX d)))).inv ▷ (dtrbEd d ≫ dtrbPb d P ≫ dtbC7 d ≫ R)) := by
  simp only [dtrGBStep4, dtrGBStep5, dtrGBStep6, dtrGBStep7, dtrGBStep8, dtrGBStep9, dtrGBStep10, Iso.trans_inv, Iso.symm_inv,
    Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, Category.assoc]

/-- The opening of `T_A` under two strands at the rest `A*` (`TboxD ≅ C1in ⊙ E6in`). -/
abbrev dtrbG : dtrbTboxD d ≅ dtrbC1in d ≫ dtrbE6in d := tlComp₁₂ A (tlComp₁₂ d.dual (d.lowerTriangleOpen d.dual))
/-- The opening of `T_A` under two strands at the rest `X` (`TboxX ≅ C1top ⊙ E6top`). -/
abbrev dtrbGX : dtrbTboxX d ≅ dtrbC1top d ≫ dtrbE6top d := tlComp₁₂ A (tlComp₁₂ d.dual (d.lowerTriangleOpen (dtrbX d)))
/-- The carry of `C_5` up past `E_d` (the cell of `dtrGBStep8`). -/
abbrev dtrbCarC1Ed : dtrbC1top d ≫ dtrbEdBig d ≅ dtrbEd d ≫ dtrbC1in d :=
  tlComp₂₂ A (tlComp₂₂ d.dual (srcBottomPast d.coev (𝟙 A ⊗ₘ dtrbE d)).symm)
/-- The carry of `E_6` up past `E_d` (the cell of `dtrGBStep5`). -/
abbrev dtrbCarE6Ed : dtrbE6top d ≫ dtrbEd d ≅ dtrbEdBig d ≫ dtrbE6in d :=
  tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.ev (dtrbE d))).symm)
/-- The box `T_A` carried past `E_d`, under two strands. -/
abbrev dtrbCarTEd : dtrbTboxX d ≫ dtrbEd d ≅ dtrbEd d ≫ dtrbTboxD d :=
  tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange d.T (dtrbE d)).symm)

/-- The box `T_A` (at the rest `A*`, after `C*_2`) slid up past `C*_2`, `P`, `E_d` to the top of the tail. -/
def dtrbTSlide : dtrbEd d ≫ dtrbPb d P ≫ dtbC7 d ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ R ⟶ dtrbTboxX d ≫ dtrbTail d P R :=
  dtrbEd d ◁ (dtrbPb d P ◁ ((α_ _ _ _).inv ≫ (sinkBottomPast d.coevDual (d.T ⊗ₘ 𝟙 d.dual)).inv ▷ R ≫ (α_ _ _ _).hom)) ≫
  dtrbEd d ◁ ((α_ _ _ _).inv ≫ (blockInterchange P (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 d.dual))).inv ▷ (dtbC7 d ≫ R) ≫ (α_ _ _ _).hom) ≫
  ((α_ _ _ _).inv ≫ (dtrbCarTEd d).inv ▷ (dtrbPb d P ≫ dtbC7 d ≫ R) ≫ (α_ _ _ _).hom)

/-- **(4) The back**: `C_5` and `E_6` slid up past `C*_2`, `P`, `E_d` and closed into the box `T_A` at the top equal: the pair
closed into `T_A` in place (after `C*_2`) and the box slid up. The three obstacles are passed by the three split identities
(`sinkBottomPast_split`, `blockInterchange_comp_right`/`_natural_right`, `lowerTriangleOpen_slide` lifted by `tlComp_lift_split`),
after the interchange of the moves of the two events. -/
theorem dtrbBack :
    (dtrGBStep10 d M N P R).inv ≫ (dtrGBStep9 d M N P R).inv ≫ (dtrGBStep8 d M N P R).inv ≫ (dtrGBStep7 d M N P R).inv ≫
        (dtrGBStep6 d M N P R).inv ≫ (dtrGBStep5 d M N P R).inv ≫ (dtrGBStep4 d M N P R).inv =
      dtrbEd d ◁ (dtrbPb d P ◁ (dtbC7 d ◁ ((α_ (dtbC1 d) (dtbEx d) R).inv ≫ (d.lowerTriangleOpen d.dual).inv ▷ R))) ≫
        dtrbTSlide d P R := by
  rw [dtrbBack_cells, tlComp₂₂_symm A (sinkBottomPast d.ev (dtrbE d))]
  simp only [Category.assoc]
  rw [reassoc_of% dtrbSwapL (dtrbCarC1Ed d).inv
    (dtrbPbig d P ◁ ((α_ _ _ _).inv ≫ (sinkBottomPast d.coevDual (dtbEx d)).inv ▷ R ≫ (α_ _ _ _).hom))]
  rw [dtrbSwapL' (dtrbEd d) (blockInterchange P (𝟙 d.dual ⊗ₘ dtbC1 d)).inv
    ((α_ _ _ _).inv ≫ (sinkBottomPast d.coevDual (dtbEx d)).inv ▷ R ≫ (α_ _ _ _).hom)]
  rw [reassoc_of% dtrbSwapL (dtrbCarC1Ed d).inv
    ((α_ _ _ _).inv ≫ (blockInterchange P (𝟙 d.dual ⊗ₘ dtbEx d)).inv ▷ (dtbC7 d ≫ R) ≫ (α_ _ _ _).hom)]
  trans dtrbEd d ◁ (dtrbPb d P ◁ (dtbC7 d ◁ (α_ (dtbC1 d) (dtbEx d) R).inv ≫ (α_ (dtbC7 d) (dtbC1 d ≫ dtbEx d) R).inv ≫
          (squarePaste (sinkBottomPast d.coevDual (dtbC1 d)) (sinkBottomPast d.coevDual (dtbEx d))).inv ▷ R ≫
          (α_ (dtrbC1in d ≫ dtrbE6in d) (dtbC7 d) R).hom)) ≫
        dtrbEd d ◁ ((α_ (dtrbPb d P) (dtrbC1in d ≫ dtrbE6in d) (dtbC7 d ≫ R)).inv ≫
          (squarePaste (blockInterchange P (𝟙 d.dual ⊗ₘ dtbC1 d)) (blockInterchange P (𝟙 d.dual ⊗ₘ dtbEx d))).inv ▷ (dtbC7 d ≫ R) ≫
          (α_ (dtrbC1in d ≫ dtrbE6in d) (dtrbPb d P) (dtbC7 d ≫ R)).hom) ≫
        ((α_ (dtrbEd d) (dtrbC1in d ≫ dtrbE6in d) (dtrbPb d P ≫ dtbC7 d ≫ R)).inv ≫
          (squarePaste (dtrbCarC1Ed d) (dtrbCarE6Ed d)).inv ▷ (dtrbPb d P ≫ dtbC7 d ≫ R) ≫
          (α_ (dtrbC1top d ≫ dtrbE6top d) (dtrbEd d) (dtrbPb d P ≫ dtbC7 d ≫ R)).hom) ≫
        (dtrbGX d).inv ▷ (dtrbEd d ≫ dtrbPb d P ≫ dtbC7 d ≫ R)
  · rw [dtrbSquarePaste_inv, dtrbSquarePaste_inv, dtrbSquarePaste_inv]
    dsimp only [dtrbCarC1Ed, dtrbCarE6Ed, dtrbGX]
    bicategory
  rw [dtrbSplitUp _ _ _ _ _ (dtrbHC7 d), dtrbSplitUp _ _ _ _ _ (dtrbHP d P), dtrbSplitUp _ _ _ _ _ (dtrbHEd₂ d)]
  trans dtrbEd d ◁ (dtrbPb d P ◁ (dtbC7 d ◁ ((α_ (dtbC1 d) (dtbEx d) R).inv ≫ (d.lowerTriangleOpen d.dual).inv ▷ R) ≫
          ((α_ _ _ _).inv ≫ (sinkBottomPast d.coevDual (d.T ⊗ₘ 𝟙 d.dual)).inv ▷ R ≫ (α_ _ _ _).hom) ≫
          ((dtrbG d).hom ≫ (dtrbG d).inv) ▷ (dtbC7 d ≫ R))) ≫
        dtrbEd d ◁ (((α_ _ _ _).inv ≫ (blockInterchange P (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 d.dual))).inv ▷ (dtbC7 d ≫ R) ≫ (α_ _ _ _).hom) ≫
          ((dtrbG d).hom ≫ (dtrbG d).inv) ▷ (dtrbPb d P ≫ dtbC7 d ≫ R)) ≫
        ((α_ _ _ _).inv ≫ (dtrbCarTEd d).inv ▷ (dtrbPb d P ≫ dtbC7 d ≫ R) ≫ (α_ _ _ _).hom) ≫
        ((dtrbGX d).hom ≫ (dtrbGX d).inv) ▷ (dtrbEd d ≫ dtrbPb d P ≫ dtbC7 d ≫ R)
  · dsimp only [dtrbG, dtrbGX, dtrbCarTEd]
    bicategory
  simp only [Iso.hom_inv_id, Bicategory.id_whiskerRight, Category.comp_id, dtrbTSlide, dtrbCarTEd, Bicategory.whiskerLeft_comp,
    Category.assoc]

/-! ### (4') The box collapsed: the slides of the box `T_A` are unit swaps, and a unit swap followed by the removal is the removal -/

/-- `△*_A ⊗ U_R : U_{A ⊗ R} ≅ T*_A ⊗ U_R` at a generic rest `R` (`pentRTStarTensor`, `dtbTStarTensor` at `R = A*`). -/
def dtrbTStarTensorGen (T : B) : 𝟙 (A ⊗ T) ≅ d.TStar ⊗ₘ 𝟙 T :=
  ((tensorFun B).mapId (A, T)).symm ≪≫ (tensorFun B).map₂Iso (Iso.prod d.triangleStarIso (Iso.refl (𝟙 T)))

/-- At the rest `A*` it is the shared module's `dtbTStarTensor`. -/
theorem dtrbTStarTensorGen_dual : dtrbTStarTensorGen d d.dual = dtbTStarTensor d := rfl

/-- `dtrbTriangleTensorGen⁻¹` as the removal iso `(△⁻¹ ⊗ U) ≪≫ ι`. -/
theorem dtrbTTG_symm_eq (T : B) :
    (dtrbTriangleTensorGen d T).symm =
      (tensorFun B).map₂Iso (Iso.prod d.triangle.symm (Iso.refl (𝟙 T))) ≪≫ tensorIdIso A T := by
  ext
  simp only [Iso.symm_hom, dtrbTriangleTensorGen_inv, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, tensorIdIso]

/-- `dtrbTStarTensorGen⁻¹` as the removal iso `(△*⁻¹ ⊗ U) ≪≫ ι`. -/
theorem dtrbTSTG_symm_eq (T : B) :
    (dtrbTStarTensorGen d T).symm =
      (tensorFun B).map₂Iso (Iso.prod d.triangleStarIso.symm (Iso.refl (𝟙 T))) ≪≫ tensorIdIso A T := by
  ext
  simp only [Iso.symm_hom, dtrbTStarTensorGen, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.refl_inv, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, tensorIdIso]

/-- A box `e ≅ U_A` on the top strand carried past `U_A ⊗ G` is the unit swap of the box (`blockInterchange_natural_left`,
`blockInterchange_id_left_inv'`): the left-box twin of `blockInterchange_id_right_nest`. -/
theorem dtrbBlockInterchangeBox {e : A ⟶ A} (ι : e ≅ 𝟙 A) {R₁ R₂ : B} (G : R₁ ⟶ R₂) :
    (blockInterchange e G).symm =
      unitSwapIso ((tensorFun B).map₂Iso (Iso.prod ι (Iso.refl (𝟙 R₁))) ≪≫ tensorIdIso A R₁)
        ((tensorFun B).map₂Iso (Iso.prod ι (Iso.refl (𝟙 R₂))) ≪≫ tensorIdIso A R₂) (𝟙 A ⊗ₘ G) := by
  apply unitSwapIso_of_natural
  rw [← blockInterchange_id_left_inv', Iso.symm_hom]
  simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  have h := blockInterchange_natural_left ι.hom G
  rw [← cancel_mono (blockInterchange (𝟙 A) G).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The box `T_A` carried past `U_A ⊗ G` is the unit swap of `△ ⊗ U`. -/
theorem dtrbBlockInterchangeT {R₁ R₂ : B} (G : R₁ ⟶ R₂) :
    (blockInterchange d.T G).symm =
      unitSwapIso (dtrbTriangleTensorGen d R₁).symm (dtrbTriangleTensorGen d R₂).symm (𝟙 A ⊗ₘ G) := by
  rw [dtrbTTG_symm_eq, dtrbTTG_symm_eq]
  exact dtrbBlockInterchangeBox d.triangle.symm G

/-- The box `T*_A` carried past `U_A ⊗ G` is the unit swap of `△* ⊗ U`. -/
theorem dtrbBlockInterchangeTStar {R₁ R₂ : B} (G : R₁ ⟶ R₂) :
    (blockInterchange d.TStar G).symm =
      unitSwapIso (dtrbTStarTensorGen d R₁).symm (dtrbTStarTensorGen d R₂).symm (𝟙 A ⊗ₘ G) := by
  rw [dtrbTSTG_symm_eq, dtrbTSTG_symm_eq]
  exact dtrbBlockInterchangeBox d.triangleStarIso.symm G

/-- `dtrbK` is the nested removal of the box `T_A` at the rest `X`. -/
theorem dtrbK_eq :
    dtrbK d = (tensorIdNest A (tensorIdNest d.dual (dtrbTriangleTensorGen d (dtrbX d)).symm)).hom := by
  rw [dtrbK, tlWhisk_hom, tlWhisk_hom, tlWhisk_hom, ← Category.assoc, tlM_comp]
  rfl

/-- The slide of the box `T_A` past `C*_2` is a unit swap (`sinkBottomPast_id_box`). -/
theorem dtrbSlideC7_eq :
    sinkBottomPast d.coevDual (d.T ⊗ₘ 𝟙 d.dual) =
      unitSwapIso (tensorIdNest A (tensorIdNest d.dual (dtrbTriangleTensorGen d d.dual).symm))
        (dtrbTriangleTensorGen d d.dual).symm (dtbC7 d) :=
  sinkBottomPast_id_box d.coevDual (dtrbTriangleTensorGen d d.dual).symm

/-- The slide of the box `T_A` past `P` is a unit swap (`blockInterchange_id_right_nest`). -/
theorem dtrbSlideP_eq :
    blockInterchange P (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 d.dual)) =
      unitSwapIso (tensorIdNest A (tensorIdNest d.dual (dtrbTriangleTensorGen d d.dual).symm))
        (tensorIdNest A (tensorIdNest d.dual (dtrbTriangleTensorGen d d.dual).symm)) (dtrbPb d P) :=
  blockInterchange_id_right_nest P (tensorIdNest d.dual (dtrbTriangleTensorGen d d.dual).symm)

/-- The slide of the box `T_A` past `E_d` is a unit swap (`dtrbBlockInterchangeT` lifted twice by `tlComp₂₂_unitSwapIso'`). -/
theorem dtrbSlideEd_eq :
    dtrbCarTEd d =
      unitSwapIso (tensorIdNest A (tensorIdNest d.dual (dtrbTriangleTensorGen d (dtrbX d)).symm))
        (tensorIdNest A (tensorIdNest d.dual (dtrbTriangleTensorGen d d.dual).symm)) (dtrbEd d) := by
  unfold dtrbCarTEd
  rw [dtrbBlockInterchangeT, tlComp₂₂_unitSwapIso', tlComp₂₂_unitSwapIso']

/-- **(4') The box collapsed**: the box `T_A` slid up past `C*_2`, `P`, `E_d` and removed at the top (`dtrbK`) is the box removed in
place (`(△ ⊗ U)⁻¹` after `C*_2`): three unit swaps followed by the removal (`unitSwap_removal_inv`). -/
theorem dtrbBoxCollapse :
    dtrbTSlide d P R ≫ dtrbK d ▷ dtrbTail d P R ≫ (λ_ (dtrbTail d P R)).hom =
      dtrbEd d ◁ (dtrbPb d P ◁ (dtbC7 d ◁ ((pentRTriangleTensor d).inv ▷ R ≫ (λ_ R).hom))) := by
  rw [dtrbTSlide, dtrbK_eq, dtrbSlideEd_eq, dtrbSlideP_eq, dtrbSlideC7_eq]
  simp only [Category.assoc]
  rw [unitSwap_removal_inv, ← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [unitSwap_removal_inv, ← Bicategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [unitSwap_removal_inv, Iso.symm_hom, dtrbTriangleTensorGen_dual]

/-! ### (3a) `C_E` slid down past `E_d` and `P` -/

/-- The four cells of `E*_y`, `E_6` sliding down past `E_d` and `P`, explicitly. -/
theorem dtrbCESlide_cells :
    (dtrGTStep7 d M N P R).inv ≫ (dtrGTStep6 d M N P R).inv ≫ (dtrGTStep5 d M N P R).inv ≫ (dtrGTStep4 d M N P R).inv =
      dtrbE6 d (dtrbX d) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (dtrbE d))).inv ▷ (dtrbPb d P ≫ dtbC7 d ≫ R) ≫
        (α_ _ _ _).hom) ≫
      dtrbE6 d (dtrbX d) ◁ ((𝟙 A ⊗ₘ dtrbE d) ◁ ((α_ _ _ _).inv ≫
        (blockInterchange P (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).hom ▷ (dtbC7 d ≫ R) ≫
        (α_ _ _ _).hom)) ≫
      ((α_ _ _ _).inv ≫ (tlComp₂₂ A (sinkBottomPast d.ev (dtrbE d))).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ dtbE8 d ≫ dtbC7 d ≫ R) ≫
        (α_ _ _ _).hom) ≫
      dtrbEd d ◁ ((α_ _ _ _).inv ≫
        (blockInterchange P (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)).hom ▷ (dtbE8 d ≫ dtbC7 d ≫ R) ≫
        (α_ _ _ _).hom) := by
  simp only [dtrGTStep4, dtrGTStep5, dtrGTStep6, dtrGTStep7, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv,
    Bicategory.whiskerRightIso_inv, Category.assoc]

/-- **(3a) `C_E` slid down**: `C_E` at the top of the tail followed by `E*_y`, `E_6` slid down past `E_d` (`evCEGen_slide`) and `P`
(`dtrbCEPastP`) is `C_E` after `P` (at the rest `A*`). -/
theorem dtrbCESlide :
    (λ_ (dtrbTail d P R)).inv ≫ evCEGen d (dtrbX d) ▷ dtrbTail d P R ≫
        (α_ (dtrbE6 d (dtrbX d)) (dtrbEy d (dtrbX d)) (dtrbTail d P R)).hom ≫
        (dtrGTStep7 d M N P R).inv ≫ (dtrGTStep6 d M N P R).inv ≫ (dtrGTStep5 d M N P R).inv ≫ (dtrGTStep4 d M N P R).inv =
      dtrbEd d ◁ (dtrbPb d P ◁ ((λ_ (dtbC7 d ≫ R)).inv ≫ dtbCE d ▷ (dtbC7 d ≫ R) ≫
        (α_ (dtbEx d) (dtbE8 d) (dtbC7 d ≫ R)).hom)) := by
  rw [dtrbCESlide_cells]
  simp only [Category.assoc]
  rw [← reassoc_of% dtrbSwapL (tlComp₂₂ A (sinkBottomPast d.ev (dtrbE d))).inv
    ((α_ _ _ _).inv ≫ (blockInterchange P (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).hom ▷ (dtbC7 d ≫ R) ≫
      (α_ _ _ _).hom)]
  trans (λ_ (dtrbEd d ≫ dtrbPb d P ≫ dtbC7 d ≫ R)).inv ≫ (α_ (𝟙 _) (dtrbEd d) (dtrbPb d P ≫ dtbC7 d ≫ R)).inv ≫
        (evCEGen d (dtrbX d) ▷ dtrbEd d ≫ (α_ (dtrbE6 d (dtrbX d)) (dtrbEy d (dtrbX d)) (dtrbEd d)).hom ≫
          dtrbE6 d (dtrbX d) ◁ (tlComp₂₂ A (srcBottomPast d.evDual (dtrbE d))).inv ≫
          (α_ (dtrbE6 d (dtrbX d)) (𝟙 A ⊗ₘ dtrbE d) (dtrbEy d d.dual)).inv ≫
          (tlComp₂₂ A (sinkBottomPast d.ev (dtrbE d))).inv ▷ dtrbEy d d.dual ≫
          (α_ (dtrbEd d) (dtrbE6 d d.dual) (dtrbEy d d.dual)).hom) ▷ (dtrbPb d P ≫ dtbC7 d ≫ R) ≫
        (α_ (dtrbEd d) (dtbEx d ≫ dtbE8 d) (dtrbPb d P ≫ dtbC7 d ≫ R)).hom ≫
        dtrbEd d ◁ ((α_ (dtbEx d ≫ dtbE8 d) (dtrbPb d P) (dtbC7 d ≫ R)).inv ≫
          ((α_ (dtbEx d) (dtbE8 d) (dtrbPb d P)).hom ≫
            dtbEx d ◁ (blockInterchange P (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).hom ≫
            (α_ (dtbEx d) (P ⊗ₘ 𝟙 d.dual) (dtbE8 d)).inv ≫
            (blockInterchange P (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)).hom ▷ dtbE8 d ≫
            (α_ (dtrbPb d P) (dtbEx d) (dtbE8 d)).hom) ▷ (dtbC7 d ≫ R) ≫
          (α_ (dtrbPb d P) (dtbEx d ≫ dtbE8 d) (dtbC7 d ≫ R)).hom ≫ dtrbPb d P ◁ (α_ (dtbEx d) (dtbE8 d) (dtbC7 d ≫ R)).hom)
  · bicategory
  rw [evCEGen_slide, dtrbCEGen_dual]
  trans dtrbEd d ◁ ((λ_ (dtrbPb d P ≫ dtbC7 d ≫ R)).inv ≫ (α_ (𝟙 _) (dtrbPb d P) (dtbC7 d ≫ R)).inv ≫
        (dtbCE d ▷ dtrbPb d P ≫ (α_ (dtbEx d) (dtbE8 d) (dtrbPb d P)).hom ≫
          dtbEx d ◁ (blockInterchange P (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).hom ≫
          (α_ (dtbEx d) (P ⊗ₘ 𝟙 d.dual) (dtbE8 d)).inv ≫
          (blockInterchange P (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)).hom ▷ dtbE8 d ≫
          (α_ (dtrbPb d P) (dtbEx d) (dtbE8 d)).hom) ▷ (dtbC7 d ≫ R) ≫
        (α_ (dtrbPb d P) (dtbEx d ≫ dtbE8 d) (dtbC7 d ≫ R)).hom ≫ dtrbPb d P ◁ (α_ (dtbEx d) (dtbE8 d) (dtbC7 d ≫ R)).hom)
  · bicategory
  rw [dtrbCEPastP]
  bicategory

/-! ### (3b) The front: `E_6` past `E*_y ⊙ C*_2`, the pair closed to `T*_A` and removed -/

/-- The five cells of the front, explicitly. -/
theorem dtrbFrontClose_cells :
    (dtrGTStep3 d M N P R).inv ≫ (dtrGTStep2 d M N P R).inv ≫ (dtrGTStep1 d M N P R).inv ≫ dtrGTri d M N P R ≫
        dtrGUnit d M N P R =
      dtrbEd d ◁ (dtrbPb d P ◁ ((α_ _ _ _).inv ≫
        (tlComp₂₂ A (srcBottomPast d.evDual (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))).hom ▷
          (dtbC7 d ≫ R) ≫ (α_ _ _ _).hom)) ≫
      dtrbEd d ◁ (dtrbPb d P ◁ (dtrbEy d (d.dual ⊗ (A ⊗ d.dual)) ◁ ((α_ _ _ _).inv ≫
        (sinkBottomPast d.coevDual (dtbEx d)).hom ▷ R ≫ (α_ _ _ _).hom))) ≫
      dtrbEd d ◁ (dtrbPb d P ◁ ((α_ _ _ _).inv ≫ (d.upperTriangleOpen (d.dual ⊗ (A ⊗ d.dual))).inv ▷ (dtbEx d ≫ R))) ≫
      dtrbEd d ◁ (dtrbPb d P ◁
        ((tensorFun B).map₂ (d.triangleStarIso.inv ×ₘ 𝟙 (𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ▷ (dtbEx d ≫ R))) ≫
      dtrbEd d ◁ (dtrbPb d P ◁
        (((tensorFun B).mapId (A, d.dual ⊗ (A ⊗ d.dual))).hom ▷ (dtbEx d ≫ R) ≫ (λ_ (dtbEx d ≫ R)).hom)) := by
  simp only [dtrGTStep1, dtrGTStep2, dtrGTStep3, dtrGTri, dtrGUnit, tlComp₂₂_symm, Iso.trans_inv, Iso.symm_inv,
    Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, Category.assoc]

/-- The slides of `E_6` down past `E*_y` and `C*_2` (at the rest `A* ⊗ (A ⊗ A*)`), then the pair closed to `T*_A` there, equal the
pair closed to `T*_A` at the rest `A*` and the box carried up past `E_6` (`upperTriangleOpen_slide`, inverted). -/
theorem dtrbFrontK :
    (α_ (dtbEx d) (dtbE8 d) (dtbC7 d)).inv ≫
        (tlComp₂₂ A (srcBottomPast d.evDual (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))).hom ▷ dtbC7 d ≫
        (α_ _ _ _).hom ≫ dtrbEy d (d.dual ⊗ (A ⊗ d.dual)) ◁ (sinkBottomPast d.coevDual (dtbEx d)).hom ≫ (α_ _ _ _).inv ≫
        (d.upperTriangleOpen (d.dual ⊗ (A ⊗ d.dual))).inv ▷ dtbEx d =
      dtbEx d ◁ (d.upperTriangleOpen d.dual).inv ≫
        (blockInterchange d.TStar (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)).hom := by
  have hs := d.upperTriangleOpen_slide (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)
  rw [← cancel_mono ((blockInterchange d.TStar (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)).inv ≫
    dtbEx d ◁ (d.upperTriangleOpen d.dual).hom)]
  conv_lhs => rw [← hs]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Bicategory.inv_hom_whiskerRight_assoc,
    Bicategory.hom_inv_whiskerRight_assoc, Bicategory.whiskerLeft_hom_inv_assoc, Iso.inv_hom_id,
    Bicategory.whiskerLeft_inv_hom]

/-- **(3b) The front**: `E_6` slid down past `E*_y ⊙ C*_2`, the pair closed to `T*_A` and removed (`△*⁻¹`, the unit box) equal
`E*_y ⊙ C*_2` collapsed in place under `E_6` (`dtbUT⁻¹`): the slide law, then the box's slide as a unit swap and
`unitSwap_removal_inv`. -/
theorem dtrbFrontClose :
    (dtrGTStep3 d M N P R).inv ≫ (dtrGTStep2 d M N P R).inv ≫ (dtrGTStep1 d M N P R).inv ≫ dtrGTri d M N P R ≫
        dtrGUnit d M N P R =
      dtrbEd d ◁ (dtrbPb d P ◁ (dtbEx d ◁ ((α_ (dtbE8 d) (dtbC7 d) R).inv ≫ (dtbUT d).inv ▷ R ≫ (λ_ R).hom))) := by
  rw [dtrbFrontClose_cells]
  have hbox : (blockInterchange d.TStar (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)).hom =
      (unitSwapIso (dtrbTStarTensorGen d (d.dual ⊗ (A ⊗ d.dual))).symm (dtrbTStarTensorGen d d.dual).symm (dtbEx d)).inv := by
    rw [← dtrbBlockInterchangeTStar, Iso.symm_inv]
  have hrem : (tensorFun B).map₂ (d.triangleStarIso.inv ×ₘ 𝟙 (𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫
      ((tensorFun B).mapId (A, d.dual ⊗ (A ⊗ d.dual))).hom = (dtrbTStarTensorGen d (d.dual ⊗ (A ⊗ d.dual))).inv := rfl
  trans dtrbEd d ◁ (dtrbPb d P ◁ (dtbEx d ◁ (α_ (dtbE8 d) (dtbC7 d) R).inv ≫ (α_ (dtbEx d) (dtbE8 d ≫ dtbC7 d) R).inv ≫
          ((α_ (dtbEx d) (dtbE8 d) (dtbC7 d)).inv ≫
            (tlComp₂₂ A (srcBottomPast d.evDual (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))).hom ▷ dtbC7 d ≫
            (α_ (dtrbEy d (d.dual ⊗ (A ⊗ d.dual))) (dtrbE6in d) (dtbC7 d)).hom ≫
            dtrbEy d (d.dual ⊗ (A ⊗ d.dual)) ◁ (sinkBottomPast d.coevDual (dtbEx d)).hom ≫
            (α_ (dtrbEy d (d.dual ⊗ (A ⊗ d.dual))) (dtrbC7 d (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (dtbEx d)).inv ≫
            (d.upperTriangleOpen (d.dual ⊗ (A ⊗ d.dual))).inv ▷ dtbEx d) ▷ R ≫
          (α_ (d.TStar ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) (dtbEx d) R).hom ≫
          ((tensorFun B).map₂ (d.triangleStarIso.inv ×ₘ 𝟙 (𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫
            ((tensorFun B).mapId (A, d.dual ⊗ (A ⊗ d.dual))).hom) ▷ (dtbEx d ≫ R) ≫ (λ_ (dtbEx d ≫ R)).hom))
  · bicategory
  rw [dtrbFrontK, hbox, hrem]
  trans dtrbEd d ◁ (dtrbPb d P ◁ (dtbEx d ◁ ((α_ (dtbE8 d) (dtbC7 d) R).inv ≫ (d.upperTriangleOpen d.dual).inv ▷ R) ≫
          ((α_ (dtbEx d) (d.TStar ⊗ₘ 𝟙 d.dual) R).inv ≫
            (unitSwapIso (dtrbTStarTensorGen d (d.dual ⊗ (A ⊗ d.dual))).symm (dtrbTStarTensorGen d d.dual).symm (dtbEx d)).inv ▷ R ≫
            (α_ (d.TStar ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) (dtbEx d) R).hom ≫
            (dtrbTStarTensorGen d (d.dual ⊗ (A ⊗ d.dual))).inv ▷ (dtbEx d ≫ R) ≫ (λ_ (dtbEx d ≫ R)).hom)))
  · bicategory
  rw [← Iso.symm_hom (dtrbTStarTensorGen d (d.dual ⊗ (A ⊗ d.dual))), unitSwap_removal_inv]
  delta dtbUT
  rw [Iso.trans_inv, ← dtrbTStarTensorGen_dual, Iso.symm_hom]
  bicategory

/-! ### The brick -/

/-- **The brick** with a generic rest: the pieces assembled — the back (the pair up, closed in place), the box collapsed, the slot
(`C_E` at the top), `C_E` slid down, the front (`E*_y ⊙ C*_2` collapsed under `E_6`), against the square read through
`dtrBrickRHS_eq`. -/
theorem dtrbBrickGen : dtrBrickLHS d M N P R = dtrBrickRHS d M N P R := by
  unfold dtrBrickLHS
  rw [reassoc_of% dtrbBack d M N P R, reassoc_of% dtrbSlot d M N P R, dtrbFrontClose d M N P R]
  have e : (dtrbK d ≫ evCEGen d (dtrbX d)) ▷ dtrbTail d P R ≫
      (α_ (dtrbE6 d (dtrbX d)) (dtrbEy d (dtrbX d)) (dtrbTail d P R)).hom =
    (dtrbK d ▷ dtrbTail d P R ≫ (λ_ (dtrbTail d P R)).hom) ≫
      ((λ_ (dtrbTail d P R)).inv ≫ evCEGen d (dtrbX d) ▷ dtrbTail d P R ≫
        (α_ (dtrbE6 d (dtrbX d)) (dtrbEy d (dtrbX d)) (dtrbTail d P R)).hom) := by
    bicategory
  rw [reassoc_of% e, reassoc_of% dtrbBoxCollapse d P R, reassoc_of% dtrbCESlide d M N P R, dtrBrickRHS_eq]
  delta dtbLT
  rw [Iso.trans_inv, dtbTriangleTensor_eq_pentR]
  bicategory

end Tail

end TwoDualizableData

end Cattrace
