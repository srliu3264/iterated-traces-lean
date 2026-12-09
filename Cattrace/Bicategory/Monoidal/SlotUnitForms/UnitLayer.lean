import Cattrace.Bicategory.StrongTransWhisker
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Unnest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseLift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.OpenBlock
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkUnitCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcUnitCarry

/-!
# The unit layer of the left unnesting (stage square 29WBlk4)

The stage square `g1eBStg29WBlk4` (side B, `EqStepsB29`) opens the closed slot `Z₁ = T*_A ⊗ U` under the top sink
`ev` into the canonical events and carries the sink letter through: one far commutation (`open_block_of`, OpenBlock) and
one modification axiom (III), `slotOpenUnnest_topSink_isModif_of`. By `slotTopSinkPast_eq` the axiom splits into the
E-layer (I) along the rest letter, `slotOpenUnnest_isModif` (Unnest), and the **unit layer (II)**: the unit letter
`U_A ⊗ R_{A*}` passing the opened slot word `E*_8' ⊙ C*_7` (`slotUnitPast`) against the pasting of the two carries at the
unit letter. (II) is `slotUnitPast_isModif_iso` (the opening itself) followed by (IIb) `slotEventsUnnest_unit_isModif`,
assembled like `slotEventsUnnest_isModif` from the tensorator (`runitNat_symm_isModif`) and the two halves:

* the **sink half** `slotSinkEventUnnestL_unit_isModif`: the `ρ`-squares of the re-nesting chain `Φ` (`rhoSqAssoc`, carried
  under `U_A ⊗ −` with the honest identity bare word by `idL`), the unit of `a ⊣ a•` (`rhoSqAssoc_unitSq₁_isModif`,
  `idL_assocUnit_isModif`), the regroup at the empty rest (`sinkBottomPast_runit_isModif`, SinkUnitCarry, read through the
  bridge `nestRho_eq_compNat`) and the carry along `a` at the identity event (`sinkBottomPast_isModif_square_id`);
* the **source half** `slotSrcEventUnnestL_unit_isModif`: the naturality of `unitSq₁` in its second slot
  (`unitSq₁_natural`, the transposed modification axiom of `ρ• = rightTwoUnitorAssocInv`, the mate of
  `rightTwoUnitor_isModif`), the counit of `a` (`unitSq₁_rhoSqAssoc_counit_isModif`), the tensorator
  (`tensorLeftComp₃_isModif`, with `compNat_idL`) and the regroup twin `srcBottomPast_runit_isModif` (SrcUnitCarry) in
  unit-square form (`rhoComp_eq_compNat`), carried through `A ⊗ −`.

The bare cell of (IIb) is the identity (`unitBare_eq_id`): the only non-structural pieces are the unit constraints of `⊗`,
which cancel by the pseudofunctor's unit coherence (`unitCoh_eq`).

Generic tools: `IsModif.rhoSquare_counit`, `IsModif.rhoSquare_transpose` (the `ρ`-squares of mates), `IsModif.unconjUpper`,
`postNat_id_hom`, `rhoSquare_varTgtFirst_comp` (mates along a composite counit), `map₂Iso_varTgtFirst` (pseudofunctors carry
`varTgtFirst` mates), `unitCoh_eq`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The naturality of `R` at an isomorphism `e : Z ≅ Z'`, as a modification axiom between the inverse squares. -/
theorem runitNat_symm_isModif_iso {X Y : B} {Z Z' : X ⟶ Y} (e : Z ≅ Z') :
    IsModif (runitNat Z).symm (runitNat Z').symm e.hom ((tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 (unitObj B)))) := by
  unfold IsModif
  simp only [Iso.symm_hom]
  rw [Iso.eq_inv_comp, ← Category.assoc, ← runitNat_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **`slotUnitPast` is natural in the slot**: along `e : Z ≅ Z'` its two instances satisfy the modification axiom with
`e` on the bare side and `slotIso e I` on the slot side (`slotUnitPast_eq_compNat`, the naturality of `R` at `e`). -/
theorem slotUnitPast_isModif_iso {y₁ y₂ : B} {Z Z' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂} (e : Z ≅ Z') :
    IsModif (slotUnitPast Z) (slotUnitPast Z') e.hom (slotIso e (unitObj B)).hom := by
  have hM := IsModif.whiskerLeft (unitSq₁ y₁ y₂) (IsModif.whiskerRight (runitNat_symm_isModif_iso e) (unitSq₃ y₁ y₂))
  have hU := (hM.conjUpper ((λ_ Z).symm ≪≫ whiskerLeftIso (𝟙 _) (ρ_ Z).symm)
    ((λ_ Z').symm ≪≫ whiskerLeftIso (𝟙 _) (ρ_ Z').symm) (θ₀ := e.hom) (by simp)).postWhisker
    (rightTwoUnitorAssocInv y₁ y₂)
  rw [slotUnitPast_eq_compNat, slotUnitPast_eq_compNat, slotIso_hom_eq_slotCell]
  simp only [Iso.trans_assoc] at hU
  exact hU

end


end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : TwoDualizableData A)

/-- **(III) from (II)**: the top sink `(U ⊗ ev) ⊙ R` passing the closed slot `Z₁` (`slotTopSinkPast`) is a modification
from the bare opening to the slot-form opening at the rest `A* ⊗ A`, with the unnested carries of the full top sink —
given the unit layer `h` (the right unitor of the pair passing the opening). The E-layer is `slotOpenUnnest_isModif`;
the two layers paste (`IsModif.squarePaste`) and the letter is fused by the tensorator (`slotTopSinkPast_eq`,
`srcBottomPast_split`, `sinkBottomPast_split`, `tlComp_lift_split`, `compNat_squarePaste`). -/
theorem slotOpenUnnest_topSink_isModif_of
    (h : IsModif (slotUnitPast (d.TStar ⊗ₘ 𝟙 d.dual))
      (compNat (tlComp₂₂ A (srcBottomPast d.evDual (runit d.dual)))
        (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ runit d.dual)))
      (d.upperTriangleOpen d.dual).hom
      (slotIso (d.upperTriangleOpen d.dual) (unitObj B) ≪≫ d.slotEventsUnnest (unitObj B)).hom) :
    IsModif (slotTopSinkPast (d.TStar ⊗ₘ 𝟙 d.dual) d.ev)
      (compNat (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))
        (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))
      (d.upperTriangleOpen d.dual).hom
      (slotIso (d.upperTriangleOpen d.dual) (d.dual ⊗ A) ≪≫ d.slotEventsUnnest (d.dual ⊗ A)).hom := by
  have hP := IsModif.squarePaste (d.slotOpenUnnest_isModif d.ev) h
  have hQ := (hP.preWhisker (tensorLeftComp A (𝟙 d.dual ⊗ₘ d.ev) (runit d.dual)).symm).postWhisker
    (tensorLeftComp A (𝟙 d.dual ⊗ₘ d.ev) (runit d.dual))
  refine hQ.congr_sq ?_ ?_
  · rw [slotTopSinkPast_eq, Iso.trans_assoc]
  · rw [← compNat_squarePaste, Iso.trans_assoc, compNat_whiskerLeft, compNat_whiskerRight]
    have eκ : tlComp₁₂ A (Iso.refl ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) =
        (tensorLeftComp A (𝟙 d.dual ⊗ₘ d.ev) (runit d.dual)).symm := by
      simp [tlComp₁₂, tlWhisk_refl]
    have e₁ : whiskerRightIso (tensorLeftComp A (𝟙 d.dual ⊗ₘ d.ev) (runit d.dual)).symm _ ≪≫
          squarePaste (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ d.ev)))
            (tlComp₂₂ A (srcBottomPast d.evDual (runit d.dual))) =
        tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≪≫
          whiskerLeftIso _ (tlComp₁₂ A (tlComp₁₂ d.dual (tensorLeftComp A (𝟙 d.dual ⊗ₘ d.ev) (runit d.dual)).symm)) := by
      have e := tlComp_lift_split A (srcBottomPast_split d.evDual (Iso.refl ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))
      rw [eκ] at e
      ext
      simpa using e
    have e₂ : squarePaste (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.ev)))
            (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ runit d.dual)) ≪≫
          whiskerLeftIso _ (tensorLeftComp A (𝟙 d.dual ⊗ₘ d.ev) (runit d.dual)) =
        whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tensorLeftComp A (𝟙 d.dual ⊗ₘ d.ev) (runit d.dual)).symm)).symm _ ≪≫
          sinkBottomPast d.coevDual (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) := by
      have e := sinkBottomPast_split d.coevDual (tensorLeftComp A (𝟙 d.dual ⊗ₘ d.ev) (runit d.dual)).symm
      ext
      simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
      rw [← cancel_epi ((tlComp₁₂ A (tlComp₁₂ d.dual (tensorLeftComp A (𝟙 d.dual ⊗ₘ d.ev) (runit d.dual)).symm)).hom ▷ _),
        ← Category.assoc, e]
      simp
    rw [e₁, e₂, compNat_conj_middle]
    congr 1
    ext
    simp

end TwoDualizableData

namespace MonoidalBicategory

section
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- A square `n : x ≫ 𝟙 ≅ t ≫ y` carried under `U_A ⊗ −` with the honest identity bare word `𝟙 (A ⊗ Q)`: the unit
constraint `tensorIdIso` then `whiskerNatLeft (𝟙 A) n`. -/
def idL (A : B) {P Q S : B} {x : P ⟶ Q} {t : P ⟶ S} {y : S ⟶ Q} (n : x ≫ 𝟙 Q ≅ t ≫ y) :
    (𝟙 A ⊗ₘ x) ≫ 𝟙 (A ⊗ Q) ≅ (𝟙 A ⊗ₘ t) ≫ (𝟙 A ⊗ₘ y) :=
  whiskerLeftIso (𝟙 A ⊗ₘ x) (tensorIdIso A Q).symm ≪≫ whiskerNatLeft (𝟙 A) n

/-- The `ρ`-square of `a_{X,Y,I}` at the empty rest: the right unitor `R_{X⊗Y}` passes `a` and becomes `U_X ⊗ R_Y`
(`unitSq₃`, then `rightTwoUnitorAssocInv`); bare word the identity. -/
def rhoSqAssoc (X Y : B) :
    runit (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) ≅ assoc X Y (unitObj B) ≫ (𝟙 X ⊗ₘ runit Y) :=
  unitSq₃ X Y ≪≫ whiskerLeftIso (assoc X Y (unitObj B)) (rightTwoUnitorAssocInv X Y)

/-- The unit of `a ⊣ a•` at the empty rest against the `ρ`-squares: `assocUnit X Y I` is a modification from the identity
square of `R_{X⊗Y}` to the pasting of `rhoSqAssoc` with `unitSq₁` (`unitSq_assocUnit_isModif` read backwards). -/
theorem rhoSqAssoc_unitSq₁_isModif (X Y : B) :
    IsModif (idNat (runit (X ⊗ Y))) (compNat (rhoSqAssoc X Y) (unitSq₁ X Y)) (λ_ (𝟙 (X ⊗ Y))).inv
      (assocUnit X Y (unitObj B)).hom := by
  have h := IsModif.symm (θ := λ_ (𝟙 (X ⊗ Y))) (θ' := (assocUnit X Y (unitObj B)).symm)
    (unitSq_assocUnit_isModif X Y)
  refine h.congr_sq rfl ?_
  rw [rhoSqAssoc, compNat_conj_middle]
  congr 1
  ext
  simp [unitSq₁, unitSq₅]

end

section UnitSquares
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The unit of the whiskered equivalence `U_X ⊗ U_Y` at `λ`: the unit constraints and the left unitor
(`tensor_mapId_unit`). -/
theorem whiskerLeftEquivUnit_lambda_hom (X Y : B) :
    (whiskerLeftEquivUnit X (λ_ (𝟙 Y)).symm).hom =
      (λ_ (𝟙 (X ⊗ Y))).inv ≫ (tensorIdIso X Y).inv ▷ 𝟙 (X ⊗ Y) ≫ (𝟙 X ⊗ₘ 𝟙 Y) ◁ (tensorIdIso X Y).inv := by
  have h := tensor_mapId_unit X Y
  let e : (𝟙 X ⊗ₘ 𝟙 Y) ≫ (𝟙 X ⊗ₘ 𝟙 Y) ≅ 𝟙 (X ⊗ Y) :=
    ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (𝟙 X ×ₘ 𝟙 Y)).symm ≪≫
      (tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 X)) (λ_ (𝟙 Y))) ≪≫ (tensorFun B).mapId (X, Y)
  rw [← cancel_mono e.hom]
  have he : e.hom = ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (𝟙 X ×ₘ 𝟙 Y)).inv ≫
      (tensorFun B).map₂ ((λ_ (𝟙 X)).hom ×ₘ (λ_ (𝟙 Y)).hom) ≫ ((tensorFun B).mapId (X, Y)).hom := by
    simp [e]
  rw [he]
  simp only [Category.assoc, tensorIdIso, h, Iso.inv_hom_id]
  simp only [whiskerLeftEquivUnit, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Iso.refl_inv, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Category.assoc,
    Iso.hom_inv_id_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  have e2 : ((𝟙 (𝟙 X) ×ₘ (λ_ (𝟙 Y)).inv) ≫ ((λ_ (𝟙 X)).inv ×ₘ 𝟙 (𝟙 Y ≫ 𝟙 Y)) ≫
      ((λ_ (𝟙 X)).hom ×ₘ (λ_ (𝟙 Y)).hom) : (𝟙 X, 𝟙 Y) ⟶ (𝟙 X, 𝟙 Y)) = 𝟙 _ := by
    refine Prod.ext ?_ ?_ <;> simp
  have e3 : (tensorFun B).map₂ (𝟙 (𝟙 X ×ₘ 𝟙 Y)) = 𝟙 (𝟙 X ⊗ₘ 𝟙 Y) := (tensorFun B).map₂_id (𝟙 X ×ₘ 𝟙 Y)
  rw [e2, e3]
  simp

end UnitSquares

section
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `idL A` of a pasting with honest identity bare words: the unit-constraint fixes come out in front
(`compNat_conj_upper`, `compNat_conj_upper₂`). -/
theorem compNat_idL (A : B) {P Q S T : B} {x : P ⟶ Q} {t : P ⟶ S} {y : S ⟶ Q} {t' : S ⟶ T} {y' : T ⟶ Q}
    (n : x ≫ 𝟙 Q ≅ t ≫ y) (m : y ≫ 𝟙 Q ≅ t' ≫ y') :
    compNat (idL A n) (idL A m) =
      whiskerLeftIso (𝟙 A ⊗ₘ x) (whiskerRightIso (tensorIdIso A Q).symm (𝟙 (A ⊗ Q)) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ 𝟙 Q) (tensorIdIso A Q).symm) ≪≫
      compNat (whiskerNatLeft (𝟙 A) n) (whiskerNatLeft (𝟙 A) m) := by
  simp only [idL]
  rw [compNat_conj_upper, compNat_conj_upper₂, ← Iso.trans_assoc]
  congr 1
  ext
  simp

end

section UnitSquares
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **The unit of `U_A ⊗ (a ⊣ a•)` at the empty rest against the honest `ρ`-squares**: `whiskerLeftEquivUnit A (assocUnit
X Y I)` is a modification from the identity square of `U_A ⊗ R_{X⊗Y}` to the pasting of `idL A (rhoSqAssoc X Y)` with
`idL A (unitSq₁ X Y)`, the bare 2-cell the left unitor (`whiskerLeftEquivUnit_isModif`, the unit constraints absorbed by
`whiskerLeftEquivUnit_lambda_hom`). -/
theorem idL_assocUnit_isModif (A X Y : B) :
    IsModif (idNat (𝟙 A ⊗ₘ runit (X ⊗ Y))) (compNat (idL A (rhoSqAssoc X Y)) (idL A (unitSq₁ X Y)))
      (λ_ (𝟙 (A ⊗ (X ⊗ Y)))).inv (whiskerLeftEquivUnit A (assocUnit X Y (unitObj B))).hom := by
  have h := whiskerLeftEquivUnit_isModif (η₁ := (λ_ (𝟙 (X ⊗ Y))).symm) (rhoSqAssoc_unitSq₁_isModif X Y) A
  have h' := h.conjUpper (Iso.refl _)
    (whiskerRightIso (tensorIdIso A (X ⊗ Y)).symm (𝟙 (A ⊗ (X ⊗ Y))) ≪≫
      whiskerLeftIso (𝟙 A ⊗ₘ 𝟙 (X ⊗ Y)) (tensorIdIso A (X ⊗ Y)).symm) (θ₀ := (λ_ (𝟙 (A ⊗ (X ⊗ Y)))).inv)
    (by rw [whiskerLeftEquivUnit_lambda_hom]; simp)
  rw [compNat_idL]
  refine h'.congr_sq ?_ rfl
  ext
  simp

end UnitSquares

section
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `whiskerNatLeft f` of a square whose upper word is rewritten by `e` (the upper twin of `whiskerNatLeft_whiskerLeftIso`):
the rewriting passes through `⊗` as `U_{f} ⊗ e`. -/
theorem whiskerNatLeft_conj_upper {A A' : B} (f : A ⟶ A') {X X' Y Y' : B} {x : X ⟶ X'} {s₀ s' : X' ⟶ Y'} (e : s₀ ≅ s')
    {s : X ⟶ Y} {y : Y ⟶ Y'} (n : x ≫ s' ≅ s ≫ y) :
    whiskerNatLeft f (whiskerLeftIso x e ≪≫ n) =
      whiskerLeftIso (f ⊗ₘ x) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A')) e)) ≪≫ whiskerNatLeft f n := by
  have key : (tensorFun B).map (f ×ₘ x) ◁ (tensorFun B).map₂ (𝟙 (𝟙 A') ×ₘ e.hom) ≫
      ((tensorFun B).mapComp (f ×ₘ x) (𝟙 A' ×ₘ s')).inv =
      ((tensorFun B).mapComp (f ×ₘ x) (𝟙 A' ×ₘ s₀)).inv ≫ (tensorFun B).map₂ ((f ×ₘ x) ◁ (𝟙 (𝟙 A') ×ₘ e.hom)) := by
    rw [Pseudofunctor.map₂_whisker_left]
    simp
  ext
  simp only [whiskerNatLeft, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    whiskerLeftIso_hom]
  rw [reassoc_of% key, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  refine Prod.ext ?_ ?_ <;> simp

end

section UnitSquares
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- `sinkBottomPast_isModif_square` at the identity second event, with honest identity bare words: the carry past `x` pasted
with a unit square `m : x ≫ 𝟙 ≅ E₁ ≫ y`, against the square `m` carried under the pair (`idL`) pasted with the carry past
`y`; the bare 2-cell `ρ ≫ λ⁻¹`, the slot 2-cell the inverse carry at `E₁`. -/
theorem sinkBottomPast_isModif_square_id {y₁ y₂ R R₁ R₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {x : R ⟶ R₁} {E₁ : R ⟶ R₂}
    {y : R₂ ⟶ R₁} (m : x ≫ 𝟙 R₁ ≅ E₁ ≫ y) :
    IsModif (compNat (sinkBottomPast F x) m) (compNat (idL y₁ (idL y₂ m)) (sinkBottomPast F y))
      ((ρ_ (assocInv y₁ y₂ R₁ ≫ (F ⊗ₘ 𝟙 R₁) ≫ lunit R₁)).hom ≫ (λ_ _).inv) (sinkBottomPast F E₁).inv := by
  have h := sinkBottomPast_isModif_square F m
  have h' := h.conjUpper (Iso.refl _)
    (whiskerRightIso ((tensorIdIso y₁ (y₂ ⊗ R₁)).symm ≪≫ tlWhisk y₁ (tensorIdIso y₂ R₁).symm)
      (assocInv y₁ y₂ R₁ ≫ (F ⊗ₘ 𝟙 R₁) ≫ lunit R₁))
    (θ₀ := (ρ_ (assocInv y₁ y₂ R₁ ≫ (F ⊗ₘ 𝟙 R₁) ≫ lunit R₁)).hom ≫ (λ_ _).inv)
    (by
      rw [sinkBottomPast_id]
      simp [tensorIdIso, tlWhisk_symm])
  refine h'.congr_sq (by rw [whiskerLeftIso_refl', Iso.refl_trans]) ?_
  simp only [idL]
  rw [whiskerNatLeft_conj_upper, ← Iso.trans_assoc, ← whiskerLeftIso_trans', compNat_conj_upper]

end UnitSquares


end MonoidalBicategory

namespace MonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B]

end Generic

section
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `rhoSqAssoc X Y` is `ρ` followed by the right 2-unitor `ρ_{X,Y}` (`rightTwoUnitorAssocInv_mate`). -/
theorem rhoSqAssoc_eq (X Y : B) : rhoSqAssoc X Y = ρ_ (runit (X ⊗ Y)) ≪≫ rightTwoUnitor X Y := by
  ext
  simp only [rhoSqAssoc, unitSq₃, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [rightTwoUnitorAssocInv_mate]

/-- **The modification axiom of `ρ• = rightTwoUnitorAssocInv`** in the second slot: along `E : Y ⟶ Y'`, from the
naturality squares of `a•` and of `R` to the naturality square of `U_A ⊗ R` (the mate of `rightTwoUnitor_isModif`
through the counit of `a ⊣ a•`, `assocCounit_isModif`). -/
theorem rightTwoUnitorAssocInv_isModif (A : B) {Y Y' : B} (E : Y ⟶ Y') :
    IsModif (compNat (assocInvNat (𝟙 A) E (𝟙 (unitObj B))) (runitNat (𝟙 A ⊗ₘ E)))
      (whiskerNatLeft (𝟙 A) (runitNat E)) (rightTwoUnitorAssocInv A Y').hom (rightTwoUnitorAssocInv A Y).hom := by
  have hθ := rightTwoUnitor_isModif (𝟙 A) E
  have hε := assocCounit_isModif (𝟙 A) E (𝟙 (unitObj B))
  unfold rightTwoUnitorSrcNat rightTwoUnitorTgtNat at hθ
  have H := (hθ.whiskerLeft (assocInvNat (𝟙 A) E (𝟙 (unitObj B)))).comp
    ((IsModif.associator_inv _ _ _).comp ((hε.whiskerRight (whiskerNatLeft (𝟙 A) (runitNat E))).comp
      (IsModif.leftUnitor _)))
  refine IsModif.congr_cell H ?_ ?_
  all_goals
    simp only [rightTwoUnitorAssocInv, varTgtFirst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]

/-- **The counit twin of `rhoSqAssoc_unitSq₁_isModif`**: `unitSq₁` followed by `rhoSqAssoc` is a modification to the
identity square of `U_X ⊗ R_Y` along the counit of `a ⊣ a•` (bare cell `λ_{𝟙}`). -/
theorem unitSq₁_rhoSqAssoc_counit_isModif (X Y : B) :
    IsModif (compNat (unitSq₁ X Y) (rhoSqAssoc X Y)) (idNat (𝟙 X ⊗ₘ runit Y)) (λ_ (𝟙 (X ⊗ Y))).hom
      (assocCounit X Y (unitObj B)).hom := by
  rw [rhoSqAssoc_eq]
  exact IsModif.rhoSquare_counit (assocCounit X Y (unitObj B)) (rightTwoUnitor X Y)

/-- **`unitSq₁` is natural in its second slot**: along `E : Y ⟶ Y'`, the unit square of the pair `(A, Y)` followed by
the naturality of `R` at `U_A ⊗ E` is a modification to the naturality of `U_A ⊗ R` at `E` followed by the unit square
of `(A, Y')`, along the naturality of `a•` (`rightTwoUnitorAssocInv_isModif` transposed). -/
theorem unitSq₁_natural (A : B) {Y Y' : B} (E : Y ⟶ Y') :
    IsModif (compNat (unitSq₁ A Y) (runitNat (𝟙 A ⊗ₘ E)).symm)
      (compNat (whiskerNatLeft (𝟙 A) (runitNat E)).symm (unitSq₁ A Y'))
      ((λ_ (𝟙 A ⊗ₘ E)).hom ≫ (ρ_ (𝟙 A ⊗ₘ E)).inv) (assocInvNat (𝟙 A) E (𝟙 (unitObj B))).inv :=
  IsModif.rhoSquare_transpose _ _ _ _ _ (rightTwoUnitorAssocInv_isModif A E)

end


end MonoidalBicategory

namespace MonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B]

/-- Removing an upper conjugation: the inverse of `IsModif.conjUpper` on the first square. -/
theorem IsModif.unconjUpper {P Q R S : B} {x : P ⟶ Q} {s₀ s s' : Q ⟶ R} {t t' : P ⟶ S} {y : S ⟶ R}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} (e : s₀ ≅ s) {θ : s₀ ⟶ s'} {θ' : t ⟶ t'}
    (h : IsModif (whiskerLeftIso x e ≪≫ n) n' θ θ') : IsModif n n' (e.inv ≫ θ) θ' := by
  have H := h.conjUpper e.symm (Iso.refl s') (θ₀ := e.inv ≫ θ) (by simp)
  rwa [← Iso.trans_assoc, ← whiskerLeftIso_trans', Iso.symm_self_id, whiskerLeftIso_refl', Iso.refl_trans,
    whiskerLeftIso_refl', Iso.refl_trans] at H

end Generic

section
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- A square `n : x ≫ 𝟙 ≅ t ≫ y` carried through a pseudofunctor `F`, with the unit constraint `F_Q` absorbed: `ρ` followed
by `F(ρ⁻¹ ; n)` and the composition constraint (the unit axiom `map₂_right_unitor`). -/
theorem postNat_id_hom {C : Type*} {D : Type*} [Bicategory C] [Bicategory D] (F : C ⥤ᵖ D) {P Q S : C} {x : P ⟶ Q}
    {t : P ⟶ S} {y : S ⟶ Q} (n : x ≫ 𝟙 Q ≅ t ≫ y) :
    F.map x ◁ (F.mapId Q).inv ≫ (postNat F n).hom =
      (ρ_ (F.map x)).hom ≫ F.map₂ ((ρ_ x).inv ≫ n.hom) ≫ (F.mapComp t y).hom := by
  have u := F.map₂_right_unitor x
  have u' : F.map x ◁ (F.mapId Q).inv ≫ (F.mapComp x (𝟙 Q)).inv = (ρ_ (F.map x)).hom ≫ (F.map₂Iso (ρ_ x)).inv := by
    rw [← cancel_mono (F.map₂Iso (ρ_ x)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [PrelaxFunctor.map₂Iso_hom, u, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  rw [postNat_hom, F.map₂_comp, ← PrelaxFunctor.map₂Iso_inv, reassoc_of% u', Category.assoc]

/-- **`idL` through `A ⊗ −`**: the square with the honest identity bare word is `ρ` followed by `tensorLeftIso₁₂` of the
square read as a 2-cell (the unit axiom `map₂_right_unitor` of the pseudofunctor `tensorLeft A`). -/
theorem idL_eq (A : B) {P Q S : B} {x : P ⟶ Q} {t : P ⟶ S} {y : S ⟶ Q} (n : x ≫ 𝟙 Q ≅ t ≫ y) :
    idL A n = ρ_ (𝟙 A ⊗ₘ x) ≪≫ tensorLeftIso₁₂ A ((ρ_ x).symm ≪≫ n) := by
  have key : (𝟙 A ⊗ₘ x) ◁ ((tensorFun B).mapId (A, Q)).inv ≫ (whiskerNatLeft (𝟙 A) n).hom =
      (ρ_ (𝟙 A ⊗ₘ x)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ ((ρ_ x).inv ≫ n.hom)) ≫ (tensorLeftComp A t y).inv := by
    have k := postNat_id_hom (tensorLeft A) n
    simp only [tensorLeft_map, tensorLeft_mapId, postNat_tensorLeft, tensorLeft_mapComp_eq, Iso.symm_hom,
      tensorLeft_map₂] at k
    exact k
  ext
  simp only [idL, tensorIdIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  rw [key]
  simp only [tensorLeftIso₁₂, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]

/-- **The source bridge**: `ρ` followed by the `ρ`-cocycle `rhoComp` (UnitCarry) is, up to `λ_{𝟙}` on the bare side, the
pasting of the `ρ`-square of `a_{z₁,z₂⊗r,I}` with the `ρ`-square of `a_{z₂,r,I}` carried under `U_{z₁}`. -/
theorem rhoComp_eq_compNat (z₁ z₂ r : B) :
    ρ_ (runit (z₁ ⊗ (z₂ ⊗ r))) ≪≫ rhoComp z₁ z₂ r =
      whiskerLeftIso (runit (z₁ ⊗ (z₂ ⊗ r))) (λ_ (𝟙 (z₁ ⊗ (z₂ ⊗ r)))).symm ≪≫
        compNat (rhoSqAssoc z₁ (z₂ ⊗ r)) (idL z₁ (rhoSqAssoc z₂ r)) := by
  rw [rhoSqAssoc_eq, rhoSqAssoc_eq, idL_eq, Iso.symm_self_id_assoc]
  ext
  simp only [rhoComp, compNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  bicategory

/-- The source regroup twin (`srcBottomPast_runit_isModif`, SrcUnitCarry) in unit-square form. -/
theorem srcBottomPast_runit_isModif' {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B) :
    IsModif (compNat (runitNat (srcAt S r)).symm (compNat (rhoSqAssoc z₁ (z₂ ⊗ r)) (idL z₁ (rhoSqAssoc z₂ r))))
      (srcBottomPast S (runit r)) (srcAt S r ◁ (λ_ (𝟙 (z₁ ⊗ (z₂ ⊗ r)))).hom ≫ (ρ_ (srcAt S r)).hom)
      (srcRegroup S r (unitObj B)).inv := by
  have h := srcBottomPast_runit_isModif S r
  rw [rhoComp_eq_compNat, compNat_conj_upper₂] at h
  have H := IsModif.unconjUpper _ h
  simpa only [Iso.symm_inv, whiskerLeftIso_inv, srcNest] using H

end


end MonoidalBicategory

namespace MonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B]

/-- **The `ρ`-square of a mate along a composite equivalence** is the pasting of the `ρ`-squares of the mates along the
factors (up to `λ_{𝟙}` on the bare side): for `ε₁ : e₁' ≫ e₁ ≅ 𝟙`, `ε₂ : e₂' ≫ e₂ ≅ 𝟙`, `m₁ : y ≅ e₁ ≫ x₁`,
`m₂ : x₁ ≅ e₂ ≫ x₂`. One interchange of `ε₁⁻¹` and `m₂⁻¹`. -/
theorem rhoSquare_varTgtFirst_comp {P Q R₀ T : B} {e₁ : P ⟶ Q} {e₁' : Q ⟶ P} {e₂ : Q ⟶ R₀} {e₂' : R₀ ⟶ Q}
    (ε₁ : e₁' ≫ e₁ ≅ 𝟙 Q) (ε₂ : e₂' ≫ e₂ ≅ 𝟙 R₀) {y : P ⟶ T} {x₁ : Q ⟶ T} {x₂ : R₀ ⟶ T}
    (m₁ : y ≅ e₁ ≫ x₁) (m₂ : x₁ ≅ e₂ ≫ x₂) :
    ρ_ x₂ ≪≫ (varTgtFirst (compCounit₂ ε₁ ε₂) (m₁ ≪≫ whiskerLeftIso e₁ m₂ ≪≫ (α_ e₁ e₂ x₂).symm)).symm =
      whiskerLeftIso x₂ (λ_ (𝟙 T)).symm ≪≫
        compNat (ρ_ x₂ ≪≫ (varTgtFirst ε₂ m₂).symm) (ρ_ x₁ ≪≫ (varTgtFirst ε₁ m₁).symm) := by
  ext
  simp only [varTgtFirst, compCounit₂, compNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  calc _ = ((ρ_ x₂).hom ≫ (λ_ x₂).inv ≫ ε₂.inv ▷ x₂ ≫ (α_ e₂' e₂ x₂).hom ≫ e₂' ◁ (λ_ (e₂ ≫ x₂)).inv) ≫
        e₂' ◁ (ε₁.inv ▷ (e₂ ≫ x₂) ≫ (e₁' ≫ e₁) ◁ m₂.inv) ≫
        (e₂' ◁ (α_ e₁' e₁ x₁).hom ≫ e₂' ◁ e₁' ◁ m₁.inv ≫ (α_ e₂' e₁' y).inv) := by
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        bicategory

/-- **A pseudofunctor carries the mate `varTgtFirst ε θ` to the mate of the images**, up to the composition constraint at
`e' ≫ F₀` (the axioms `map₂_whisker_left`, `map₂_associator_inv`, `map₂_whisker_right`, `map₂_left_unitor`). -/
theorem map₂Iso_varTgtFirst {C : Type*} {D : Type*} [Bicategory C] [Bicategory D] (F : C ⥤ᵖ D) {P Q W : C}
    {e : P ⟶ Q} {e' : Q ⟶ P} (ε : e' ≫ e ≅ 𝟙 Q) {F₀ : P ⟶ W} {G' : Q ⟶ W} (θ : F₀ ≅ e ≫ G') :
    F.map₂Iso (varTgtFirst ε θ) =
      F.mapComp e' F₀ ≪≫
        varTgtFirst ((F.mapComp e' e).symm ≪≫ F.map₂Iso ε ≪≫ F.mapId Q) (F.map₂Iso θ ≪≫ F.mapComp e G') := by
  ext
  simp only [varTgtFirst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Cattrace.Pseudofunctor.map₂_associator_inv, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_left_unitor,
    Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp, comp_whiskerRight]

/-- `map₂Iso_varTgtFirst` read backwards: the image of the mate's inverse, followed by the composition constraint. -/
theorem map₂Iso_varTgtFirst_symm {C : Type*} {D : Type*} [Bicategory C] [Bicategory D] (F : C ⥤ᵖ D) {P Q W : C}
    {e : P ⟶ Q} {e' : Q ⟶ P} (ε : e' ≫ e ≅ 𝟙 Q) {F₀ : P ⟶ W} {G' : Q ⟶ W} (θ : F₀ ≅ e ≫ G') :
    F.map₂Iso (varTgtFirst ε θ).symm ≪≫ F.mapComp e' F₀ =
      (varTgtFirst ((F.mapComp e' e).symm ≪≫ F.map₂Iso ε ≪≫ F.mapId Q) (F.map₂Iso θ ≪≫ F.mapComp e G')).symm := by
  have h' : F.map₂Iso (varTgtFirst ε θ).symm = (F.map₂Iso (varTgtFirst ε θ)).symm := Iso.ext rfl
  rw [h', map₂Iso_varTgtFirst, Iso.trans_symm, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

end Generic

section
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `U_X ⊗ −` carries the mate `varTgtFirst ε θ` (read backwards) to the mate of the images along the whiskered counit. -/
theorem tensorLeftIso₁₂_varTgtFirst_symm (X : B) {P Q W : B} {e : P ⟶ Q} {e' : Q ⟶ P} (ε : e' ≫ e ≅ 𝟙 Q)
    {F₀ : P ⟶ W} {G' : Q ⟶ W} (θ : F₀ ≅ e ≫ G') :
    tensorLeftIso₁₂ X (varTgtFirst ε θ).symm =
      (varTgtFirst (whiskerLeftEquivCounit X ε) (tensorLeftIso₁₂ X θ)).symm := by
  rw [tensorLeftIso₁₂_eq_tlWhisk, tensorLeftIso₁₂_eq_tlWhisk, ← tensorLeft_map₂Iso, ← tensorLeft_map₂Iso,
    ← tensorLeft_mapComp_eq, ← tensorLeft_mapComp_eq, whiskerLeftEquivCounit_eq_map]
  exact map₂Iso_varTgtFirst_symm (tensorLeft X) ε θ

/-- **The sink bridge**: `nestRho` (SinkUnitCarry: the `ρ`-cocycle `rhoComp` mated along the nest) is, up to `λ_{𝟙}` on the
bare side, the unit square of `(y₂, r)` carried under `U_{y₁}` (`idL`) followed by the unit square of `(y₁, y₂ ⊗ r)`
(`rhoSquare_varTgtFirst_comp` for the composite counit `nestCounitInv_symm_eq`, `tensorLeftIso₁₂_varTgtFirst_symm`,
`idL_eq`). -/
theorem nestRho_eq_compNat (y₁ y₂ r : B) :
    nestRho y₁ y₂ r =
      whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runit r)) (λ_ (𝟙 (y₁ ⊗ (y₂ ⊗ r)))).symm ≪≫
        compNat (idL y₁ (unitSq₁ y₂ r)) (unitSq₁ y₁ (y₂ ⊗ r)) := by
  rw [nestRho_eq, nestCounitInv_symm_eq, idL_eq]
  unfold rhoComp unitSq₁ rightTwoUnitorAssocInv
  rw [rhoSquare_varTgtFirst_comp, Iso.symm_self_id_assoc, tensorLeftIso₁₂_varTgtFirst_symm]

end


end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : TwoDualizableData A)

/-- **The sink half of the left unnesting at the empty rest is a modification for the right unitor of the pair**: the
letter `R_{A ⊗ (A* ⊗ (A ⊗ A*))}` passing `(C*_7 ⊗ U_I) ⊙ a` by the naturality of `R` and the `ρ`-square of `a`, against
passing the re-nesting chain `Φ_I` (three `ρ`-squares, the inner ones carried by `idL`) and then `C*_7` at depth by its
carry; factor by factor: the unit of `a` (`rhoSqAssoc_unitSq₁_isModif`), the whiskered unit (`idL_assocUnit_isModif`), the
regrouping at the empty rest (`sinkBottomPast_runit_isModif`, SinkUnitCarry), the carry along `a` at the identity event
(`sinkBottomPast_isModif_square_id`). The bare 2-cell is the structural one. -/
theorem slotSinkEventUnnestL_unit_isModif :
    IsModif
      (compNat (runitNat (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))).symm
        (rhoSqAssoc A d.dual))
      (compNat (compNat (rhoSqAssoc A (d.dual ⊗ (A ⊗ d.dual)))
          (compNat (idL A (rhoSqAssoc d.dual (A ⊗ d.dual))) (idL A (idL d.dual (rhoSqAssoc A d.dual)))))
        (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ runit d.dual)))
      ((ρ_ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))).hom ≫
        (λ_ _).inv ≫ (λ_ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).inv ▷ _ ≫
        (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ◁ (λ_ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).inv) ▷ _)
      (d.slotSinkEventUnnestL (unitObj B)).hom := by
  have h₁ := (rhoSqAssoc_unitSq₁_isModif A (d.dual ⊗ (A ⊗ d.dual))).whiskerRight
    (compNat (runitNat (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))).symm
      (rhoSqAssoc A d.dual))
  have h₂ := ((idL_assocUnit_isModif A d.dual (A ⊗ d.dual)).whiskerRight
    (compNat (unitSq₁ A (d.dual ⊗ (A ⊗ d.dual)))
      (compNat (runitNat (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))).symm
        (rhoSqAssoc A d.dual)))).whiskerLeft (rhoSqAssoc A (d.dual ⊗ (A ⊗ d.dual)))
  have h₃ := ((IsModif.symm (θ := (λ_ _).symm) (θ' := sinkRegroup d.coevDual (A ⊗ d.dual) (unitObj B))
    (sinkBottomPast_runit_isModif d.coevDual (A ⊗ d.dual))).whiskerRight (rhoSqAssoc A d.dual)).whiskerLeft
    (compNat (rhoSqAssoc A (d.dual ⊗ (A ⊗ d.dual))) (idL A (rhoSqAssoc d.dual (A ⊗ d.dual))))
  have h₄ := (sinkBottomPast_isModif_square_id d.coevDual (rhoSqAssoc A d.dual)).whiskerLeft
    (compNat (rhoSqAssoc A (d.dual ⊗ (A ⊗ d.dual))) (idL A (rhoSqAssoc d.dual (A ⊗ d.dual))))
  unfold TwoDualizableData.slotSinkEventUnnestL
  refine IsModif.congr_cell (IsModif.trans (A := (λ_ _).symm) (IsModif.leftUnitor_inv _)
    (IsModif.bicategoricalIsoComp (A := whiskerRightIso (λ_ (𝟙 _)).symm _) h₁ ?_
    (IsModif.bicategoricalIsoComp (A := whiskerLeftIso _ (whiskerRightIso (λ_ (𝟙 _)).symm _)) h₂ ?_
    (IsModif.bicategoricalIsoComp (A := whiskerLeftIso _ (whiskerRightIso (λ_ _) _)) h₃ ?_
    (IsModif.bicategoricalIsoComp (A := whiskerLeftIso _ (ρ_ _ ≪≫ (λ_ _).symm)) (B := Iso.refl _) h₄ ?_
      (IsModif.id _)))))) ?_ rfl
  all_goals try unfold IsModif
  all_goals
    simp only [compNat_hom, idNat_hom, nestRho_eq_compNat, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerRightIso_hom, whiskerLeftIso_hom, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  all_goals bicategory

end TwoDualizableData

namespace TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : TwoDualizableData A)

/-- The unit-coherence part of the source half's bare cell: the unit constraint of `⊗` (twice, through `idL`), the
tensorator `tensorLeftComp₃` at two identities, and `A ⊗ −` applied to the structural cell of the regroup twin. It is
structural (`srcUnitCoh_eq`). -/
def srcUnitCoh :
    (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
        (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≅
      𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) :=
  (whiskerLeftIso (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))
      (whiskerRightIso (tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))).symm (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) (tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))).symm) ≪≫
    tensorLeftComp₃ A (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)
      (𝟙 (d.dual ⊗ (A ⊗ d.dual))) (𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≪≫
    (tensorLeft A).map₂Iso (whiskerLeftIso (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)
      (λ_ (𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≪≫ ρ_ _)

/-- The bare 2-cell of the source half of the unit layer: structural cells and `srcUnitCoh`. -/
def srcUnitBare :
    𝟙 (A ⊗ d.dual) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
        (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≅
      𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (λ_ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≪≫
        (ρ_ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))).symm)
      (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≪⊗≫
    whiskerLeftIso (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))
      (whiskerRightIso (λ_ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))
        (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≪⊗≫
    srcUnitCoh d

/-- **The source half of the left unnesting at the empty rest is a modification for the unit letter**: `U_A ⊗ R_{A*}`
passing `a• ⊙ (E*_8' ⊗ U_I) ⊙ Φ_I` by the unit square of the pair, the naturality of `R` at `E*_8'` and the `ρ`-squares of
`Φ`, against the carry `U_A ⊗ srcBottomPast E* R_{A*}`; factor by factor: `unitSq₁_natural` (the naturality of `a•`),
`unitSq₁_rhoSqAssoc_counit_isModif` (the counit of `a`), `tensorLeftComp₃_isModif` (the tensorator, with `idL` read through
`compNat_idL`), and the regroup twin `srcBottomPast_runit_isModif'` carried through `A ⊗ −`. -/
theorem slotSrcEventUnnestL_unit_isModif :
    IsModif
      (compNat (unitSq₁ A d.dual)
        (compNat (runitNat (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))).symm
          (compNat (rhoSqAssoc A (d.dual ⊗ (A ⊗ d.dual)))
            (compNat (idL A (rhoSqAssoc d.dual (A ⊗ d.dual))) (idL A (idL d.dual (rhoSqAssoc A d.dual)))))))
      (tlComp₂₂ A (srcBottomPast d.evDual (runit d.dual)))
      (srcUnitBare d).hom (d.slotSrcEventUnnestL (unitObj B)).hom := by
  have h₁ := (unitSq₁_natural A (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).whiskerRight
    (compNat (rhoSqAssoc A (d.dual ⊗ (A ⊗ d.dual)))
      (compNat (idL A (rhoSqAssoc d.dual (A ⊗ d.dual))) (idL A (idL d.dual (rhoSqAssoc A d.dual)))))
  rw [← whiskerNatLeft_id_symm] at h₁
  have h₂ := ((unitSq₁_rhoSqAssoc_counit_isModif A (d.dual ⊗ (A ⊗ d.dual))).whiskerRight
    (compNat (idL A (rhoSqAssoc d.dual (A ⊗ d.dual))) (idL A (idL d.dual (rhoSqAssoc A d.dual))))).whiskerLeft
    (whiskerNatLeft (𝟙 A) (runitNat (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).symm)
  have h₃ := tensorLeftComp₃_isModif A (runitNat (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).symm
    (rhoSqAssoc d.dual (A ⊗ d.dual)) (idL d.dual (rhoSqAssoc A d.dual))
  have h₃' := h₃.conjUpper
    (whiskerLeftIso (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))
      (whiskerRightIso (tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))).symm (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) (tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))).symm))
    (Iso.refl _) (θ₀ := (whiskerLeftIso (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))
      (whiskerRightIso (tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))).symm (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) (tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))).symm)).hom ≫
      (tensorLeftComp₃ A (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)
        (𝟙 (d.dual ⊗ (A ⊗ d.dual))) (𝟙 (d.dual ⊗ (A ⊗ d.dual)))).hom) (by simp)
  rw [← compNat_conj_upper₂, ← compNat_idL, whiskerLeftIso_refl', Iso.refl_trans] at h₃'
  have h₄ := IsModif.map₂ (tensorLeft A) (srcBottomPast_runit_isModif' d.evDual d.dual)
  simp only [postNat_tensorLeft] at h₄
  rw [tlComp₂₂_eq_whiskerNatLeft]
  unfold TwoDualizableData.slotSrcEventUnnestL srcUnitBare srcUnitCoh
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp h₁ ?_
    (IsModif.bicategoricalIsoComp h₂ ?_ (h₃'.trans h₄)))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, Category.assoc, whiskerLeft_comp,
      comp_whiskerRight]
    bicategory

end TwoDualizableData

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- `slotUnitPast Z` with the `ρ`-square of `a` in its fused form `rhoSqAssoc` (`slotUnitPast_eq_compNat`). -/
theorem slotUnitPast_eq_clean {y₁ y₂ : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) :
    slotUnitPast Z =
      whiskerLeftIso (𝟙 y₁ ⊗ₘ runit y₂) ((λ_ Z).symm ≪≫ whiskerLeftIso (𝟙 _) (ρ_ Z).symm) ≪≫
        compNat (unitSq₁ y₁ y₂) (compNat (runitNat Z).symm (rhoSqAssoc y₁ y₂)) := by
  rw [slotUnitPast_eq_compNat, compNat_whiskerLeft, compNat_whiskerLeft]
  rfl

end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : TwoDualizableData A)

/-- The bare 2-cell of the sink half of the unit layer (structural). -/
def sinkUnitBare :
    (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≅
      (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫
        (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) :=
  ρ_ _ ≪≫ (λ_ _).symm ≪≫ whiskerRightIso (λ_ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm _ ≪≫
    whiskerRightIso (whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (λ_ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm) _

/-- `slotSinkEventUnnestL_unit_isModif` with its bare cell named. -/
theorem slotSinkEventUnnestL_unit_isModif' :
    IsModif
      (compNat (runitNat (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))).symm
        (rhoSqAssoc A d.dual))
      (compNat (compNat (rhoSqAssoc A (d.dual ⊗ (A ⊗ d.dual)))
          (compNat (idL A (rhoSqAssoc d.dual (A ⊗ d.dual))) (idL A (idL d.dual (rhoSqAssoc A d.dual)))))
        (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ runit d.dual)))
      (sinkUnitBare d).hom (d.slotSinkEventUnnestL (unitObj B)).hom :=
  d.slotSinkEventUnnestL_unit_isModif

/-- The bare 2-cell of the unit layer: the two halves' bare cells, glued structurally. -/
def unitBare :
    𝟙 (A ⊗ d.dual) ≫
        (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
          (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ 𝟙 (A ⊗ d.dual)) ≅
      (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
        (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) :=
  whiskerLeftIso (𝟙 (A ⊗ d.dual)) (whiskerRightIso (Iso.refl _) (𝟙 (A ⊗ d.dual))) ≪⊗≫
    whiskerLeftIso (𝟙 (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))
      (sinkUnitBare d) ≪⊗≫
    whiskerRightIso (srcUnitBare d)
      (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≪⊗≫
    Iso.refl _

/-- **(IIb) The unit layer of the left unnesting**: the unit letter `U_A ⊗ R_{A*}` passing the slot word `E*_8' ⊙ C*_7`
(the unit square of the pair, the naturality of `R`, the `ρ`-square of `a`) against the pasting of the two carries at the
unit letter. The tensorator (`runitNat_symm_isModif`), the sink half and the source half; the `≪⊗≫` glue is structural. -/
theorem slotEventsUnnest_unit_isModif :
    IsModif
      (compNat (unitSq₁ A d.dual)
        (compNat (runitNat ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
            (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))).symm
          (rhoSqAssoc A d.dual)))
      (compNat (tlComp₂₂ A (srcBottomPast d.evDual (runit d.dual))) (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ runit d.dual)))
      (unitBare d).hom (d.slotEventsUnnest (unitObj B)).hom := by
  have h₁ := ((IsModif.symm (θ := Iso.refl _)
    (θ' := tensorRightComp (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))
      (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) (unitObj B))
    (runitNat_symm_isModif (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))
      (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))).whiskerRight
    (rhoSqAssoc A d.dual)).whiskerLeft (unitSq₁ A d.dual)
  have h₂ := (d.slotSinkEventUnnestL_unit_isModif').whiskerLeft (compNat (unitSq₁ A d.dual)
    (runitNat (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))).symm)
  have h₃ := (d.slotSrcEventUnnestL_unit_isModif).whiskerRight (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ runit d.dual))
  unfold TwoDualizableData.slotEventsUnnest unitBare
  refine IsModif.bicategoricalIsoComp h₁ ?_ (IsModif.bicategoricalIsoComp h₂ ?_
    (IsModif.bicategoricalIsoComp h₃ ?_ (IsModif.id _)))
  all_goals
    unfold IsModif
    simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
      BicategoricalCoherence.left'_iso, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

/-- **The unit coherence of a pseudofunctor at two identities**: the unit constraints `F_W` (twice), the composition
constraints at `(f, 𝟙 ≫ 𝟙)`, `(𝟙, 𝟙)` and `F(f ◁ λ ; ρ)` compose to `F f ◁ λ ; ρ` (one interchange of `F_W` with
itself; `map₂_whisker_left`, `map₂_left_unitor`, `map₂_right_unitor`). -/
theorem unitCoh_eq {C : Type*} {D : Type*} [Bicategory C] [Bicategory D] (F : C ⥤ᵖ D) {Y W : C} (f : Y ⟶ W) :
    (whiskerLeftIso (F.map f) (whiskerRightIso (F.mapId W).symm (𝟙 (F.obj W)) ≪≫
        whiskerLeftIso (F.map (𝟙 W)) (F.mapId W).symm) ≪≫
      (whiskerLeftIso (F.map f) (F.mapComp (𝟙 W) (𝟙 W)).symm ≪≫ (F.mapComp f (𝟙 W ≫ 𝟙 W)).symm)) ≪≫
      F.map₂Iso (whiskerLeftIso f (λ_ (𝟙 W)) ≪≫ ρ_ f) =
    whiskerLeftIso (F.map f) (λ_ (𝟙 (F.obj W))) ≪≫ ρ_ (F.map f) := by
  have inner : (F.mapId W).inv ▷ 𝟙 (F.obj W) ≫ F.map (𝟙 W) ◁ (F.mapId W).inv ≫ (F.mapId W).hom ▷ F.map (𝟙 W) ≫
      (λ_ (F.map (𝟙 W))).hom ≫ (F.mapId W).hom = (λ_ (𝟙 (F.obj W))).hom := by
    rw [whisker_exchange_assoc, inv_hom_whiskerRight_assoc, leftUnitor_naturality_assoc, Iso.inv_hom_id,
      Category.comp_id]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_left_unitor,
    Pseudofunctor.map₂_right_unitor, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp,
    whiskerLeft_inv_hom_assoc]
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
  simp only [Category.assoc]
  rw [inner]

/-- `srcUnitCoh` is structural (`unitCoh_eq` at `A ⊗ −`). -/
theorem srcUnitCoh_eq :
    srcUnitCoh d =
      whiskerLeftIso (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))
        (λ_ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≪≫
      ρ_ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) := by
  have k := unitCoh_eq (tensorLeft A) (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)
  simp only [tensorLeft_map, tensorLeft_mapId, tensorLeft_mapComp_eq] at k
  unfold srcUnitCoh tensorLeftComp₃ tensorIdIso
  exact k

/-- **The bare cell of the unit layer is the identity**: after `srcUnitCoh_eq` everything is structural. -/
theorem unitBare_eq_id :
    ((λ_ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
        (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))).symm ≪≫
      whiskerLeftIso (𝟙 _) (ρ_ _).symm).hom ≫ (unitBare d).hom = 𝟙 _ := by
  simp only [unitBare, srcUnitBare, srcUnitCoh_eq, sinkUnitBare, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- **(II) The unit layer for the closed slot `Z₁ = T*_A ⊗ U`**: the unit letter passing `Z₁` against the pasting of the
two carries at the unit letter, with the opening `upperTriangleOpen` as the cell (`slotUnitPast_isModif_iso` then
`slotEventsUnnest_unit_isModif`, whose bare cell is the identity by `unitBare_eq_id`). -/
theorem slotOpenUnnest_unit_isModif :
    IsModif (slotUnitPast (d.TStar ⊗ₘ 𝟙 d.dual))
      (compNat (tlComp₂₂ A (srcBottomPast d.evDual (runit d.dual))) (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ runit d.dual)))
      (d.upperTriangleOpen d.dual).hom
      (slotIso (d.upperTriangleOpen d.dual) (unitObj B) ≪≫ d.slotEventsUnnest (unitObj B)).hom := by
  have hb := (d.slotEventsUnnest_unit_isModif).conjUpper ((λ_ _).symm ≪≫ whiskerLeftIso (𝟙 _) (ρ_ _).symm)
    (Iso.refl _) (θ₀ := 𝟙 _) (by rw [unitBare_eq_id]; simp)
  rw [whiskerLeftIso_refl', Iso.refl_trans, ← slotUnitPast_eq_clean] at hb
  have H := (slotUnitPast_isModif_iso (d.upperTriangleOpen d.dual)).comp hb
  simpa only [Category.comp_id, Iso.trans_hom] using H

end TwoDualizableData

end Cattrace
