import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNatSink
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkWalk
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves

/-!
# Right-identity bricks: the Z-bundle sink brick without rest

`sinkAcrossZF F Z W T E E'` (BrickNatSink) is the sink `F` on the pair `(y₁, y₂)` in front of the crossing bundle `Z`,
carried back across the generated crossing `⟦(y₁ y₂ Z) ▷ W⟧` with a rest `T` behind `W`. On the right identity
(G4's `g1eRASinkZAcross1`, words 21–46 of `gamma1SlotR`) the crossing has no rest: the pair `(A*, A)` stands
tensor-left of the bundle `Z = A*`, and `W = A* ⊗ A` closes the word. This part has that brick in the no-rest form:

* `sinkAcrossZ1F₀`: its first letter (the sink carried past `E` and regrouped onto the bundle, no rest);
* `sinkAcrossZF₀ F Z W E E'`: the brick with the unnesting letters `E : Zn ⟶ Z ⊗ W`, `E' : Z ⟶ Zn'`, in G4's form
  `core(cross) ⊙ event-after ≅ event-before ⊙ core(cross')`;
* `sinkAcrossZ₀ F Z W`: the bare brick (no unnesting letters);
* `sinkAcrossZ₀' F Z W₁ W₂`: the bare brick with `W = W₁ ⊗ W₂` un-nested, letter by letter the generated placeholder
  (`sinkAcrossZ₀' d.ev d.dual d.dual A` is `g1eRASinkZAcross1`).

v2 adds the stage-(2) slot-move cores of the right identity (words 22, 28: the events `Eb`, `N` past the opened pair
`C_5, E_6` with the slot nested on a rest): `slotTopInsert_boxLower` (the right insertion of a pair passes the slot
`f ⊗ U` as the interchange with `f`), `lowerTriangleOpen_topInsert_split` and `lowerTriangleOpen_slotPast_split` (the
split identities of `split_rest_of` for `slotTopInsert`, resp. `slotPast`, with the nested slot opened by
`slotBoxLower d.T R ≪≫ d.lowerTriangleOpen (d.dual ⊗ R)`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

open BraidedMonoidalBicategory

/-- The first letter of the no-rest Z-bundle sink brick: the sink carried past `E` (`sinkBottomPast`) and regrouped
onto the bundle `Z` with `W` as the rest (`sinkRegroup`). -/
def sinkAcrossZ1F₀ {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z W : B) {Zn : B} (E : Zn ⟶ Z ⊗ W) :
    sinkAtF F Zn ≫ E ≅
      ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E) ≫ assocInv y₂ Z W)) ≫ assocInv y₁ (y₂ ⊗ Z) W) ≫ (sinkAtF F Z ⊗ₘ 𝟙 W) :=
  (sinkBottomPast F E).symm ≪≫
    whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) (sinkRegroup F Z W) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso ((α_ _ _ _).symm ≪≫
        whiskerRightIso (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (assocInv y₂ Z W)) (assocInv y₁ (y₂ ⊗ Z) W))
      (sinkAtF F Z ⊗ₘ 𝟙 W)

/-- **The no-rest Z-bundle sink brick** (G4's `g1eRASinkZAcross1`): the sink `F` on the pair `(y₁, y₂)` in front of the
bundle `Z` (unnested by `E : Zn ⟶ Z ⊗ W` before, re-nested by `E' : Z ⟶ Zn'` after) carried back across the
crossing `⟦(y₁ y₂ Z) ▷ W⟧` with nothing behind `W`, in the form `core(cross) ⊙ event-after ≅ event-before ⊙ core(cross')`. -/
def sinkAcrossZF₀ {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z W : B) {Zn Zn' : B} (E : Zn ⟶ Z ⊗ W) (E' : Z ⟶ Zn') :
    ((((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E) ≫ assocInv y₂ Z W)) ≫ assocInv y₁ (y₂ ⊗ Z) W) ≫ braid (y₁ ⊗ (y₂ ⊗ Z)) W) ≫
        (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E')))) ≫ (𝟙 W ⊗ₘ sinkAtF F Zn') ≅
      sinkAtF F Zn ≫ ((E ≫ braid Z W) ≫ (𝟙 W ⊗ₘ E')) :=
  (compNat (compNat (sinkAcrossZ1F₀ F Z W E) (braidNat (sinkAtF F Z) (𝟙 W)))
    (tlComp₂₂ W (sinkBottomPast F E').symm)).symm

/-- **The bare no-rest Z-bundle sink brick**: without unnesting letters, the sink `F` on the pair in front of the
bundle `Z` regrouped (`sinkRegroup`) and carried across the braiding with `W` (`braidNat`). -/
def sinkAcrossZ₀ {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z W : B) :
    (((𝟙 y₁ ⊗ₘ assocInv y₂ Z W) ≫ assocInv y₁ (y₂ ⊗ Z) W) ≫ braid (y₁ ⊗ (y₂ ⊗ Z)) W) ≫ (𝟙 W ⊗ₘ sinkAtF F Z) ≅
      sinkAtF F (Z ⊗ W) ≫ braid Z W :=
  (whiskerRightIso (sinkRegroup F Z W) (braid Z W) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (braidNat (sinkAtF F Z) (𝟙 W)) ≪≫ (α_ _ _ _).symm).symm

/-- **The bare no-rest Z-bundle sink brick with `W = W₁ ⊗ W₂` un-nested** (the letters of G4's generated
`g1eRASinkZAcross1`): after the braiding the strands of `W` are re-nested by `assoc W₁ W₂ _`, and the sink is whiskered
one strand at a time (`𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ ·)`); the re-nesting `assoc W₁ W₂ Z` closes both sides. From `sinkAcrossZ₀` by
the naturality of `a` and the unit constraint of `⊗` (`tensorIdLeft`). -/
def sinkAcrossZ₀' {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z W₁ W₂ : B) :
    ((((𝟙 y₁ ⊗ₘ assocInv y₂ Z (W₁ ⊗ W₂)) ≫ assocInv y₁ (y₂ ⊗ Z) (W₁ ⊗ W₂)) ≫ braid (y₁ ⊗ (y₂ ⊗ Z)) (W₁ ⊗ W₂)) ≫
        assoc W₁ W₂ (y₁ ⊗ (y₂ ⊗ Z))) ≫ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ sinkAtF F Z)) ≅
      sinkAtF F (Z ⊗ (W₁ ⊗ W₂)) ≫ (braid Z (W₁ ⊗ W₂) ≫ assoc W₁ W₂ Z) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso _ ((assocNat (𝟙 W₁) (𝟙 W₂) (sinkAtF F Z)).symm ≪≫
      whiskerRightIso (tensorIdLeft W₁ W₂ (sinkAtF F Z)) (assoc W₁ W₂ Z)) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (sinkAcrossZ₀ F Z (W₁ ⊗ W₂)) (assoc W₁ W₂ Z) ≪≫
    α_ _ _ _

end Braided

section Symmetric

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **A box on the first strand of the pair passes a right insertion on the second strand**: `slotTopInsert (f ⊗ U_{y₂}) S`
followed by the regrouping `slotBoxLower f` of the nested slot is the interchange `blockInterchange f (R• ⊙ (U ⊗ S))`
backwards (`blockInterchange_rightIns_isModif`, `boxOverTE'_eq`, the interchange law). -/
theorem slotTopInsert_boxLower {y₁ y₂ z₁ z₂ : B} (f : y₁ ⟶ y₁) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    slotTopInsert (f ⊗ₘ 𝟙 y₂) S ≪≫
        whiskerLeftIso (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S))) (slotBoxLower f (z₁ ⊗ z₂)) =
      (blockInterchange f (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S))).symm := by
  rw [IsModif.conj_eq (blockInterchange_rightIns_isModif f y₂ S), ← boxOverTE'_eq]
  unfold slotTopInsert boxOverTE'
  rw [topInsertUnnest_eq]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    compNat_hom, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Category.assoc, whiskerLeft_comp]
  rw [← whisker_exchange (topInsertUnnest' y₁ y₂ S).inv (slotBoxLower f (z₁ ⊗ z₂)).hom]
  bicategory

end Symmetric

end Cattrace.MonoidalBicategory

namespace Cattrace.TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : TwoDualizableData A)

/-- **The slot step of a right insertion against the opening of the slot** (the core of `g1eRAStg22A`): the pair-level
opening `lowerTriangleOpen d d.dual` whiskered by the insertion `Eb = U_A ⊗ (R• ⊙ (U ⊗ S))`, followed by the pasting of the
two carries (`Eb` past `C_5`, past `E_6` under `U_A`, inverse forms), is `slotTopInsert (d.T ⊗ U) S` followed by the opening
of the nested slot `slotBoxLower d.T _ ≪≫ lowerTriangleOpen d (d.dual ⊗ _)` (the hypothesis of `split_rest_of`;
`slotTopInsert_boxLower` and `lowerTriangleOpen_slide`). -/
theorem lowerTriangleOpen_topInsert_split {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    (d.lowerTriangleOpen d.dual).hom ▷ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ S))) ≫
        (squarePaste (srcBottomPast d.coev (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ S)))).symm
          (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ S))).symm)).hom =
      (slotTopInsert (d.T ⊗ₘ 𝟙 d.dual) S).hom ≫
        (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ S))) ◁
          (slotBoxLower d.T (z₁ ⊗ z₂) ≪≫ d.lowerTriangleOpen (d.dual ⊗ (z₁ ⊗ z₂))).hom := by
  have h := congrArg Iso.hom (slotTopInsert_boxLower (y₂ := d.dual) d.T S)
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom] at h
  simp only [squarePaste_hom, Iso.symm_hom, Iso.trans_hom, whiskerLeft_comp, tlComp₂₂_symm_hom]
  rw [d.lowerTriangleOpen_slide, ← Category.assoc, h]

/-- **The slot step past an event against the opening of the nested slot** (the core of `g1eRAStg28A`): the opening
`slotBoxLower d.T R ≪≫ lowerTriangleOpen d (d.dual ⊗ R)` whiskered by the event `U ⊗ (U ⊗ G)`, followed by the pasting of
the two inverse carries, is the inverse slot move `(slotPast (d.T ⊗ U) G)⁻¹` followed by the opening at `R'`
(`slotPast_boxLower`, `lowerTriangleOpen_slide`). -/
theorem lowerTriangleOpen_slotPast_split {R R' : B} (G : R ⟶ R') :
    (slotBoxLower d.T R ≪≫ d.lowerTriangleOpen (d.dual ⊗ R)).hom ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ G)) ≫
        (squarePaste (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ G))).symm
          (tlComp₂₂ A (sinkBottomPast d.ev (𝟙 d.dual ⊗ₘ G)).symm)).hom =
      (slotPast (d.T ⊗ₘ 𝟙 d.dual) G).symm.hom ≫
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ G)) ◁ (slotBoxLower d.T R' ≪≫ d.lowerTriangleOpen (d.dual ⊗ R')).hom := by
  have h := congrArg Iso.hom (slotPast_boxLower (y₂ := d.dual) d.T G)
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
  simp only [squarePaste_hom, Iso.symm_hom, Iso.trans_hom, whiskerLeft_comp, comp_whiskerRight, tlComp₂₂_symm_hom,
    Category.assoc]
  rw [d.lowerTriangleOpen_slide, Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

end Cattrace.TwoDualizableData
