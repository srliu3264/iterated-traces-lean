import Cattrace.Bicategory.Monoidal.SlotUnitForms.Fuse
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Unnest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageSquares
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseCore
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNatSink
import Cattrace.Bicategory.Monoidal.WhiskerNatLean

/-!
# The slot bricks at the closed slot, part `FuseLift`: the fuse squares of the side-B stage words

The generated bridges of `lem_3_fold_twisting_gamma1_eq_slot` (side B) carry the fused sink `Z ⊙ (P ⊗ U) ⊙ F` of the slot
program as one event under two tensor strands, `U_A ⊗ (U_{A*} ⊗ −)`, and open it by `slotBoxSinkFuse`⁻¹ (the bottom form,
`sinkBottomPast`) or by the three-fold tensorator (the top form, `sinkTopEmptyPast`, when the fused sink ends the word).
Their opening-stage squares are the landed fuse laws lifted along the tensorators (`tlComp₂₂`, `tlComp₃₁`) and whiskered by
the rest of the word. This part proves

* the lifts (through `tlWhisk_isModif` of `BrickNatSink`): `tlComp_lift_fuse` (a fuse modification between a three-fold
  pasting and a carry, lifted to the `tlComp₂₂`'s and `tlComp₃₁`'s), `tlComp_lift_split₃` (a split identity lifted),
  `tlComp₃₁_refl`;
* the sink carries past a fused event: `tlComp₃₁_nested_inv`, `sinkBottomPast_fuse₃` (the bottom carry, in the generated
  shape), `topSinkUnit` and `sinkTopEmptyPast_eq` (the top-empty carry is a tensorator, `topSinkUnit` and the bottom carry),
  `tensorLeftComp_assoc'` and `tlComp₃₁_regroup_last`, `tlComp₃₁_regroup_last_inv` (the four-factor coherence of the
  tensorator of `U_X ⊗ −`), `sinkTopEmptyPast_fuse₃` (the top-empty carry past a fused event);
* `fuse_glue` (the `≪⊗≫`-glued fuse of the generated cells is the fuse), `compNat_symm_symm`, and the shape lemmas
  `split₃_rest_of`, `fuse₃_rest_of` whiskering a square by the rest of the word, `fuse_disjoint_rest` (a step on the rest
  of the word past the unfuse).
* (v3, side B step 29: the fused sink carried as a top event) the unit layer `U_{y₁} ⊗ R_{y₂}`: `runitNat_comp`,
  `whiskerNatLeft_unitSwapIso'`, `whiskerNatLeft_runitNat_id`, `slotUnitPast` (the slot passing the right unitor of the top
  pair), the unit squares `unitSq₁`, `unitSq₃`, `unitSq₅`, `lruSq`, `tsuSq`, and `topPairUnnest_eq`, `assocUnit_slotKappa`,
  `slotUnitPast_eq_compNat`, `slotTopSinkPast_eq_compNat`, `slotTopSinkPast_eq` (a top carry is the bottom carry pasted with the
  unit carry), `tsuSq_eq_compNat`, `tsuSq_eq_compNat'`, `sinkTopEmptyPast_eq'`, `rightTwoUnitorAssocInv_mate`,
  `rightTwoUnitorAssocInv_mate_inv` (`ρ•` is the mate of Stay's `ρ`), `boxUnitSq`, `stageBox`, `boxUnit_isModif` (the box
  passing the unitor-carried pair against the fuse's box stage: the modification axiom of `ρ`), `blockInterchange_runit_eq`,
  `runitNat_symm_isModif`, `unitSq_assocUnit_isModif`, `topSinkUnit_fuse_isModif` (the unit twin of the fuse law),
  `slotBoxSinkFuse_sinkTopEmptyPast` (the top twin of `slotBoxSinkFuse_sinkBottomPast`: the bottom law and the unit twin pasted),
  `topSplitPaste`, `slotBoxSinkFuse_sinkTopEmptyPast_split`, `tlCompTop_lift_split₃` (the split identity lifted with the last
  squares in top form), and the generic `squarePaste_whiskerLeft_mid`, `squarePaste_whiskerLeft_second'`.

Used by the stage squares `g1eBStg23A`, `g1eBStg25A`, `g1eBStg26A`, `g1eBStg29A`, `g1eBStg32A` of `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C]


end Generic

section Lifts

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **Lifting a fuse identity through `U_X ⊗ −`**: a modification from a three-fold `compNat` to one square, with the
fusing 2-cells `θ`, `θ'`, lifts to the `tlComp₂₂`'s and the `tlComp₃₁`'s (`tensorLeftComp₃_isModif`, `tlWhisk_isModif` of `BrickNatSink`). -/
theorem tlComp_lift_fuse (X : B) {P Q R S T U V W : B} {x : P ⟶ Q} {s₁' : Q ⟶ R} {s₂' : R ⟶ S} {s₃' : S ⟶ T}
    {s₁ : P ⟶ U} {c₁ : U ⟶ R} {s₂ : U ⟶ V} {c₂ : V ⟶ S} {s₃ : V ⟶ W} {y : W ⟶ T} {s' : Q ⟶ T} {t' : P ⟶ W}
    {n₁ : x ≫ s₁' ≅ s₁ ≫ c₁} {n₂ : c₁ ≫ s₂' ≅ s₂ ≫ c₂} {n₃ : c₂ ≫ s₃' ≅ s₃ ≫ y} {n' : x ≫ s' ≅ t' ≫ y}
    {θ : s₁' ≫ s₂' ≫ s₃' ≅ s'} {θ' : s₁ ≫ s₂ ≫ s₃ ≅ t'}
    (h : IsModif (compNat n₁ (compNat n₂ n₃)) n' θ.hom θ'.hom) :
    IsModif (compNat (tlComp₂₂ X n₁) (compNat (tlComp₂₂ X n₂) (tlComp₂₂ X n₃))) (tlComp₂₂ X n')
      (tlComp₃₁ X θ).hom (tlComp₃₁ X θ').hom := by
  simp only [tlComp₂₂_eq_whiskerNatLeft]
  exact (tensorLeftComp₃_isModif X n₁ n₂ n₃).comp (tlWhisk_isModif X h)

/-- **Lifting a three-fold split identity through `U_X ⊗ −`** (the three-factor `tlComp_lift_split`): if the merge `g` of the
entering event, the carry `C` past it, the carries `C₁ C₂ C₃` past the factors and the merge `dd` of the exiting event
satisfy the split identity, so do their images under `tlComp` (the identity read as a modification between the squares
read backwards, `tlWhisk_isModif`, `tensorLeftComp₃_isModif`). -/
theorem tlComp_lift_split₃ (X : B) {R R₁ R₂ R₃ P Q Q₁ Q₂ : B} {F : R ⟶ R₃} {F₁ : R ⟶ R₁} {F₂ : R₁ ⟶ R₂} {F₃ : R₂ ⟶ R₃}
    {S₃ : R₃ ⟶ Q} {S₂ : R₂ ⟶ Q₂} {S₁ : R₁ ⟶ Q₁} {S : R ⟶ P} {A : P ⟶ Q} {A₁ : P ⟶ Q₁} {A₂ : Q₁ ⟶ Q₂} {A₃ : Q₂ ⟶ Q}
    {g : F₁ ≫ F₂ ≫ F₃ ≅ F} {C : F ≫ S₃ ≅ S ≫ A} {C₃ : F₃ ≫ S₃ ≅ S₂ ≫ A₃} {C₂ : F₂ ≫ S₂ ≅ S₁ ≫ A₂}
    {C₁ : F₁ ≫ S₁ ≅ S ≫ A₁} {dd : A₁ ≫ A₂ ≫ A₃ ≅ A}
    (H : g.inv ▷ S₃ ≫ (squarePaste C₁ (squarePaste C₂ C₃)).hom = C.hom ≫ S ◁ dd.inv) :
    (tlComp₃₁ X g).inv ▷ (𝟙 X ⊗ₘ S₃) ≫
        (squarePaste (tlComp₂₂ X C₁) (squarePaste (tlComp₂₂ X C₂) (tlComp₂₂ X C₃))).hom =
      (tlComp₂₂ X C).hom ≫ (𝟙 X ⊗ₘ S) ◁ (tlComp₃₁ X dd).inv := by
  have h : IsModif C.symm (compNat C₁.symm (compNat C₂.symm C₃.symm)) dd.inv g.inv := by
    unfold IsModif
    rw [compNat_symm_symm, compNat_symm_symm, Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, H,
      Iso.inv_hom_id_assoc]
  have h' := (tlWhisk_isModif X h).comp
    (Cattrace.IsModif.symm (tensorLeftComp₃_isModif X C₁.symm C₂.symm C₃.symm))
  unfold IsModif at h'
  simp only [← tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_symm, compNat_symm_symm, Iso.symm_hom] at h'
  rw [Iso.comp_inv_eq] at h'
  show ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ g.inv) ≫ (tensorLeftComp₃ X F₁ F₂ F₃).inv) ▷ (𝟙 X ⊗ₘ S₃) ≫ _ =
    (tlComp₂₂ X C).hom ≫ (𝟙 X ⊗ₘ S) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ dd.inv) ≫ (tensorLeftComp₃ X A₁ A₂ A₃).inv)
  rw [h']
  simp

/-- `tlComp₃₁` at the identity rewriting is the three-fold tensorator. -/
theorem tlComp₃₁_refl (X : B) {Y Z₁ Z₂ W : B} (a : Y ⟶ Z₁) (b : Z₁ ⟶ Z₂) (c : Z₂ ⟶ W) :
    tlComp₃₁ X (Iso.refl (a ≫ b ≫ c)) = tensorLeftComp₃ X a b c := by
  simp only [tlComp₃₁, tlWhisk_refl, Iso.trans_refl]


end Lifts

section TopUnit

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]




/-- The slot `Z` passing the right unitor of the top pair (the unit twin of `slotTopSinkPast`: Stay's `ρ` solved along `a•`
in `rightTwoUnitorAssocInv`, the naturality of `R` at `Z`, the unit of `a`):
`(U_{y₁} ⊗ R_{y₂}) ⊙ Z ≅ (a• ⊙ (Z ⊗ U_I) ⊙ a) ⊙ (U_{y₁} ⊗ R_{y₂})`. -/
def slotUnitPast {y₁ y₂ : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) :
    (𝟙 y₁ ⊗ₘ runit y₂) ≫ Z ≅
      (assocInv y₁ y₂ (unitObj B) ≫ (Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc y₁ y₂ (unitObj B)) ≫ (𝟙 y₁ ⊗ₘ runit y₂) :=
  whiskerRightIso (rightTwoUnitorAssocInv y₁ y₂).symm Z ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ (unitObj B)) (runitNat Z).symm ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ (unitObj B)) (whiskerLeftIso (Z ⊗ₘ 𝟙 (unitObj B))
      (whiskerRightIso (assocUnit y₁ y₂ (unitObj B)) (runit (y₁ ⊗ y₂)))) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ (unitObj B) ≫ (Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc y₁ y₂ (unitObj B))
      (rightTwoUnitorAssocInv y₁ y₂) ≪⊗≫ Iso.refl _

/-- `runitNat_comp` as a modification on the inverse squares (stated for a `MonoidalBicategory`, as the carries of
SrcUnitCarry need it): the pasted `R`-naturalities of `u` and `v` and that of `u ⊙ v`
satisfy the axiom with `tensorRightComp u v I`. -/
theorem runitNat_symm_isModif {X Y Z : B} (u : X ⟶ Y) (v : Y ⟶ Z) :
    IsModif (compNat (runitNat u).symm (runitNat v).symm) (runitNat (u ≫ v)).symm (𝟙 (u ≫ v))
      (tensorRightComp u v (unitObj B)).hom := by
  unfold IsModif
  have e := congrArg Iso.hom (compNat_symm_symm (runitNat u) (runitNat v))
  simp only [Iso.symm_hom] at e
  rw [whiskerLeft_id, Category.id_comp, Iso.symm_hom, runitNat_comp, Iso.trans_inv, whiskerRightIso_inv, Iso.symm_inv, e]

end TopUnit

section
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The three-fold merge `tlComp₃₁ y₁ (tlComp₃₁ y₂ h)`, `h : E₁ ⊙ E₂ ⊙ E₃ ≅ E`, read backwards: the split `⊗(𝟙, ⊗(𝟙, h⁻¹))` of the
merged event followed by the two-fold tensorators of `sinkBottomPast_comp` (`tensorLeftComp_inv_natural_right`). -/
theorem tlComp₃₁_nested_inv (y₁ y₂ : B) {R R₁ R₂ R₃ : B} {E₁ : R ⟶ R₁} {E₂ : R₁ ⟶ R₂} {E₃ : R₂ ⟶ R₃} {E : R ⟶ R₃}
    (h : E₁ ≫ E₂ ≫ E₃ ≅ E) :
    (tlComp₃₁ y₁ (tlComp₃₁ y₂ h)).inv =
      (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 y₂) ×ₘ h.inv)) ≫
        (tlComp₂₁ y₁ (tensorLeftComp y₂ E₁ (E₂ ≫ E₃))).inv ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ◁ (tlComp₂₁ y₁ (tensorLeftComp y₂ E₂ E₃)).inv := by
  simp only [tlComp₃₁, tlComp₂₁, tensorLeftComp₃, tlWhisk, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.refl_inv, whiskerLeftIso_inv, Category.assoc, whiskerLeft_comp]
  rw [← map₂_id_mkHom_comp, ← map₂_id_mkHom_comp]
  simp only [Category.assoc]
  rw [reassoc_of% tensorLeftComp_inv_natural_right]

end

section SinkFuse
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **The sink carry past a fused event** (the three-factor `sinkBottomPast_split`): for `h : E₁ ⊙ E₂ ⊙ E₃ ≅ E`, the split
of the entering event by `(tlComp₃₁ y₁ (tlComp₃₁ y₂ h))⁻¹` followed by the pasting of the three carries is the carry past `E`
followed by `h⁻¹` on the exiting event (`sinkBottomPast_natural_right`, `sinkBottomPast_comp` twice). -/
theorem sinkBottomPast_fuse₃ {y₁ y₂ R R₁ R₂ R₃ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {E₁ : R ⟶ R₁} {E₂ : R₁ ⟶ R₂}
    {E₃ : R₂ ⟶ R₃} {E : R ⟶ R₃} (h : E₁ ≫ E₂ ≫ E₃ ≅ E) :
    (tlComp₃₁ y₁ (tlComp₃₁ y₂ h)).inv ▷ (assocInv y₁ y₂ R₃ ≫ (F ⊗ₘ 𝟙 R₃) ≫ lunit R₃) ≫
        (squarePaste (sinkBottomPast F E₁) (squarePaste (sinkBottomPast F E₂) (sinkBottomPast F E₃))).hom =
      (sinkBottomPast F E).hom ≫ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ◁ h.inv := by
  have n := sinkBottomPast_natural_right F h.inv
  rw [sinkBottomPast_comp F E₁ (E₂ ≫ E₃), sinkBottomPast_comp F E₂ E₃] at n
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, squarePaste_hom, Category.assoc, whiskerLeft_comp] at n
  rw [← n, tlComp₃₁_nested_inv]
  simp only [squarePaste_hom, comp_whiskerRight, Category.assoc, whiskerLeft_comp]
  rw [← associator_naturality_middle_assoc]

/-- The fuse iso as the generated bridges write it, `Iso.refl _ ≪⊗≫ BraidedMonoidalBicategory.slotBoxSinkFuse Z P F T ≪⊗≫ Iso.refl _` between the words
themselves, is the fuse iso. -/
theorem fuse_glue {y₁ y₂ : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (P : y₁ ⟶ y₁) (F : y₁ ⊗ y₂ ⟶ unitObj B) (T : B) :
    (Iso.refl ((assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (P ⊗ₘ 𝟙 (y₂ ⊗ T)) ≫
        (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)) ≪⊗≫ BraidedMonoidalBicategory.slotBoxSinkFuse Z P F T ≪⊗≫
      Iso.refl (assocInv y₁ y₂ T ≫ ((Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T)) = BraidedMonoidalBicategory.slotBoxSinkFuse Z P F T := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  bicategory

end SinkFuse

section
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The sink `F` after the right unitor of the top pair, `(U_{y₁} ⊗ R_{y₂}) ⊙ F`, is the sink with the empty rest `I` above
it (Stay's `ρ` solved along `a•`, the naturality of `R` at `F`, `L_I ≅ R_I`): the part of `sinkTopEmptyPast` that is not a
`sinkBottomPast`. -/
def topSinkUnit {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    (𝟙 y₁ ⊗ₘ runit y₂) ≫ F ≅ assocInv y₁ y₂ (unitObj B) ≫ (F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B) :=
  whiskerRightIso (rightTwoUnitorAssocInv y₁ y₂).symm F ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (assocInv y₁ y₂ (unitObj B))
      ((runitNat F).symm ≪≫ whiskerLeftIso (F ⊗ₘ 𝟙 (unitObj B)) lunitIsoRunitUnit.symm)

/-- The carry of a top-empty sink past `E : R ⟶ I` is the tensorator splitting the entering event, `topSinkUnit`, and the
carry `sinkBottomPast F E` of the sink with the empty rest above it (the two definitions share their non-structural
cells). -/
theorem sinkTopEmptyPast_eq {y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ unitObj B) :
    sinkTopEmptyPast F E =
      whiskerRightIso (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (runit y₂)).symm F ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) (topSinkUnit F) ≪≫ sinkBottomPast F E := by
  ext
  simp only [sinkTopEmptyPast, sinkBottomPast, topSinkUnit, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Category.id_comp, Category.comp_id, Category.assoc, id_whiskerRight, comp_whiskerRight, whiskerLeft_comp]
/-- `tensorLeftComp_assoc` with `U_Z ⊗ α` carried to the other side. -/
theorem tensorLeftComp_assoc' (Z : B) {P Q R S : B} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S) :
    (tensorLeftComp Z a b).hom ▷ (𝟙 Z ⊗ₘ c) ≫ (tensorLeftComp Z (a ≫ b) c).hom =
      (α_ _ _ _).hom ≫ (𝟙 Z ⊗ₘ a) ◁ (tensorLeftComp Z b c).hom ≫ (tensorLeftComp Z a (b ≫ c)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (α_ a b c).inv) := by
  rw [reassoc_of% tensorLeftComp_assoc Z a b c, map₂_id_mkHom_comp, Iso.hom_inv_id, map₂_mkHom_id_id, Category.comp_id]

/-- The three-fold tensorator with a fourth factor `c` regrouped onto the third: `U_X ⊗ −` of the regrouping
`b₁ ⊙ b₂ ⊙ (b₃ ⊙ c) ≅ (b₁ ⊙ b₂ ⊙ b₃) ⊙ c ≅ b ⊙ c` equals the tensorator of `b₃ ⊙ c` under the first two factors, then
the three-fold tensorator with `k`, then the tensorator of `b ⊙ c` (`tensorLeftComp_assoc` twice and the naturality of
`tensorLeftComp`: the associativity coherence of the tensorator of `U_X ⊗ −` at four factors). -/
theorem tlComp₃₁_regroup_last (X : B) {P Q R S T : B} {b₁ : P ⟶ Q} {b₂ : Q ⟶ R} {b₃ : R ⟶ S} {b : P ⟶ S}
    (k : b₁ ≫ b₂ ≫ b₃ ≅ b) (c : S ⟶ T) :
    (𝟙 X ⊗ₘ b₁) ◁ (𝟙 X ⊗ₘ b₂) ◁ (tensorLeftComp X b₃ c).hom ≫
        (tlComp₃₁ X (whiskerLeftIso b₁ (α_ b₂ b₃ c).symm ≪≫ (α_ b₁ (b₂ ≫ b₃) c).symm ≪≫ whiskerRightIso k c)).hom =
      (𝟙 X ⊗ₘ b₁) ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (tlComp₃₁ X k).hom ▷ (𝟙 X ⊗ₘ c) ≫
        (tensorLeftComp X b c).hom := by
  simp only [tlComp₃₁, tensorLeftComp₃, tlWhisk, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, comp_whiskerRight]
  rw [DualPair.tensorLeftComp_natural_left X k.hom c, reassoc_of% tensorLeftComp_assoc' X b₁ (b₂ ≫ b₃) c,
    associator_naturality_middle_assoc, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc (𝟙 X ⊗ₘ b₁) ((tensorLeftComp X b₂ b₃).hom ▷ (𝟙 X ⊗ₘ c)) (tensorLeftComp X (b₂ ≫ b₃) c).hom,
    tensorLeftComp_assoc' X b₂ b₃ c,
    whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc, Category.assoc,
    whiskerLeft_inv_hom_assoc, reassoc_of% DualPair.tensorLeftComp_natural_right X b₁ (α_ b₂ b₃ c).inv,
    ← map₂_id_mkHom_comp, ← map₂_id_mkHom_comp]

/-- `tlComp₃₁_regroup_last` on the inverses: the regrouped `U_X ⊗ −` undone is the tensorator of `b ⊙ c` undone, the
three-fold tensorator with `k` undone, and the tensorator of `b₃ ⊙ c` undone under the first two factors. -/
theorem tlComp₃₁_regroup_last_inv (X : B) {P Q R S T : B} {b₁ : P ⟶ Q} {b₂ : Q ⟶ R} {b₃ : R ⟶ S} {b : P ⟶ S}
    (k : b₁ ≫ b₂ ≫ b₃ ≅ b) (c : S ⟶ T) :
    (tensorLeftComp X b c).inv ≫ (tlComp₃₁ X k).inv ▷ (𝟙 X ⊗ₘ c) ≫ (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ b₁) ◁ (α_ _ _ _).hom =
      (tlComp₃₁ X (whiskerLeftIso b₁ (α_ b₂ b₃ c).symm ≪≫ (α_ b₁ (b₂ ≫ b₃) c).symm ≪≫ whiskerRightIso k c)).inv ≫
        (𝟙 X ⊗ₘ b₁) ◁ (𝟙 X ⊗ₘ b₂) ◁ (tensorLeftComp X b₃ c).inv := by
  have h : whiskerLeftIso (𝟙 X ⊗ₘ b₁) (whiskerLeftIso (𝟙 X ⊗ₘ b₂) (tensorLeftComp X b₃ c)) ≪≫
        tlComp₃₁ X (whiskerLeftIso b₁ (α_ b₂ b₃ c).symm ≪≫ (α_ b₁ (b₂ ≫ b₃) c).symm ≪≫ whiskerRightIso k c) =
      whiskerLeftIso (𝟙 X ⊗ₘ b₁) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₃₁ X k) (𝟙 X ⊗ₘ c) ≪≫
        tensorLeftComp X b c := by
    ext
    simpa only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] using
      tlComp₃₁_regroup_last X k c
  have h' := congrArg Iso.inv h
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc] at h'
  exact h'.symm

end

section SinkFuse
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **The fuse square of a top-empty sink** (the stage squares of G4's fused words whose fused sink ends the word, side B
step 32): the carry of the top-empty sink past the fused event `E₁ ⊙ E₂ ⊙ E₃` is the three-fold tensorator of the top
form undone (`U_{y₁} ⊗ (a ⊙ b ⊙ (c ⊙ R)) ≅ U_{y₁} ⊗ (U_{y₂} ⊗ (E₁ ⊙ E₂ ⊙ E₃) ⊙ R)`), then the carries past the three
factors, the last one top-empty (`sinkTopEmptyPast_eq`, `sinkBottomPast_fuse₃`, `tlComp₃₁_regroup_last_inv`, one
interchange). -/
theorem sinkTopEmptyPast_fuse₃ {y₁ y₂ R R₁ R₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E₁ : R ⟶ R₁) (E₂ : R₁ ⟶ R₂)
    (E₃ : R₂ ⟶ unitObj B) :
    (sinkTopEmptyPast F (E₁ ≫ E₂ ≫ E₃)).hom =
      (tlComp₃₁ y₁ (whiskerLeftIso (𝟙 y₂ ⊗ₘ E₁) (α_ (𝟙 y₂ ⊗ₘ E₂) (𝟙 y₂ ⊗ₘ E₃) (runit y₂)).symm ≪≫
          (α_ (𝟙 y₂ ⊗ₘ E₁) ((𝟙 y₂ ⊗ₘ E₂) ≫ (𝟙 y₂ ⊗ₘ E₃)) (runit y₂)).symm ≪≫
          whiskerRightIso (tensorLeftComp₃ y₂ E₁ E₂ E₃) (runit y₂))).inv ▷ F ≫
        (α_ _ _ _).hom ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ◁ (α_ _ _ _).hom ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ◁ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₂)) ◁ (sinkTopEmptyPast F E₃).hom ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ◁ ((α_ _ _ _).inv ≫ (sinkBottomPast F E₂).hom ▷ E₃ ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (sinkBottomPast F E₁).hom ▷ (E₂ ≫ E₃) ≫ (α_ _ _ _).hom := by
  have h0 := sinkBottomPast_fuse₃ F (Iso.refl (E₁ ≫ E₂ ≫ E₃))
  rw [Iso.refl_inv, whiskerLeft_id, Category.comp_id, tlComp₃₁_refl] at h0
  have h1 := tlComp₃₁_regroup_last_inv y₁ (tensorLeftComp₃ y₂ E₁ E₂ E₃) (runit y₂)
  simp only [sinkTopEmptyPast_eq, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← h0, squarePaste_hom, squarePaste_hom,
    whisker_exchange_assoc (tlComp₃₁ y₁ (tensorLeftComp₃ y₂ E₁ E₂ E₃)).inv (topSinkUnit F).hom]
  have key := congrArg (fun z => z ▷ F) h1
  simp only [comp_whiskerRight] at key
  calc _ = ((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ (E₁ ≫ E₂ ≫ E₃)) (runit y₂)).inv ▷ F ≫
          ((tlComp₃₁ y₁ (tensorLeftComp₃ y₂ E₁ E₂ E₃)).inv ▷ (𝟙 y₁ ⊗ₘ runit y₂)) ▷ F ≫ (α_ _ _ _).hom ▷ F ≫
          ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ◁ (α_ _ _ _).hom) ▷ F) ≫
        (α_ _ _ _).hom ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ◁ (α_ _ _ _).hom ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ◁ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₂)) ◁ (α_ _ _ _).hom ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ◁ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₂)) ◁ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₃)) ◁ (topSinkUnit F).hom ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ◁ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₂)) ◁ (sinkBottomPast F E₃).hom ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ◁ ((α_ _ _ _).inv ≫ (sinkBottomPast F E₂).hom ▷ E₃ ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (sinkBottomPast F E₁).hom ▷ (E₂ ≫ E₃) ≫ (α_ _ _ _).hom := by
        bicategory
    _ = _ := by
        rw [key]
        simp only [Category.assoc]
        bicategory

/-! #### The top form: the fused sink carried as a top event (side B step 29) -/

set_option maxHeartbeats 1000000

end SinkFuse

section
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

theorem topPairUnnest_eq (x y : B) {W : B} (F : W ⟶ unitObj B) :
    topPairUnnest x y F =
      (tensorLeftComp x (𝟙 y ⊗ₘ F) (runit y)).symm ≪≫
        whiskerLeftIso (𝟙 x ⊗ₘ (𝟙 y ⊗ₘ F)) (rightTwoUnitorAssocInv x y).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (slotKappaInv x y F) (runit (x ⊗ y)) ≪≫ α_ _ _ _ := by
  ext
  simp only [topPairUnnest, slotKappaInv, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Category.comp_id, Category.assoc, comp_whiskerRight]
  bicategory

theorem assocUnit_slotKappa (y₁ y₂ : B) {R R' : B} (E : R ⟶ R') :
    (assocUnit y₁ y₂ R).hom ▷ (𝟙 (y₁ ⊗ y₂) ⊗ₘ E) ≫ (α_ _ _ _).hom ≫ assoc y₁ y₂ R ◁ (slotKappaInv y₁ y₂ E).inv =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ E) ◁ (assocUnit y₁ y₂ R').hom ≫ (α_ _ _ _).inv ≫
        (slotKappa y₁ y₂ E).hom ▷ assocInv y₁ y₂ R' ≫ (α_ _ _ _).hom := by
  have h := BraidedMonoidalBicategory.slotKappa_kappaInv_isModif y₁ y₂ E
  unfold IsModif at h
  simp only [compNat_hom, idNat_hom, Category.assoc] at h
  rw [← cancel_epi ((𝟙 (y₁ ⊗ y₂) ⊗ₘ E) ◁ (assocUnit y₁ y₂ R').inv ≫ (ρ_ _).hom ≫ (λ_ _).inv)]
  simp only [Category.assoc]
  rw [reassoc_of% h]
  simp only [inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc, 
    Iso.hom_inv_id_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- The unit square of the right unitor of the top pair at the empty rest: `RU ≫ 𝟙 ≅ a• ≫ R_X`. -/
def unitSq₁ (y₁ y₂ : B) : (𝟙 y₁ ⊗ₘ runit y₂) ≫ 𝟙 (y₁ ⊗ y₂) ≅ assocInv y₁ y₂ (unitObj B) ≫ runit (y₁ ⊗ y₂) :=
  ρ_ _ ≪≫ (rightTwoUnitorAssocInv y₁ y₂).symm

/-- The unit square inserting `a ⊙ a•` at the empty rest: `R_X ≫ 𝟙 ≅ a ≫ (a• ≫ R_X)`. -/
def unitSq₃ (y₁ y₂ : B) :
    runit (y₁ ⊗ y₂) ≫ 𝟙 (y₁ ⊗ y₂) ≅ assoc y₁ y₂ (unitObj B) ≫ (assocInv y₁ y₂ (unitObj B) ≫ runit (y₁ ⊗ y₂)) :=
  ρ_ _ ≪≫ (λ_ _).symm ≪≫ whiskerRightIso (assocUnit y₁ y₂ (unitObj B)) _ ≪≫ α_ _ _ _

theorem slotUnitPast_eq_compNat {y₁ y₂ : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) :
    slotUnitPast Z =
      whiskerLeftIso (𝟙 y₁ ⊗ₘ runit y₂) ((λ_ Z).symm ≪≫ whiskerLeftIso (𝟙 _) (ρ_ Z).symm) ≪≫
        compNat (unitSq₁ y₁ y₂) (compNat (runitNat Z).symm (unitSq₃ y₁ y₂)) ≪≫
        whiskerLeftIso (assocInv y₁ y₂ (unitObj B) ≫ (Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc y₁ y₂ (unitObj B))
          (rightTwoUnitorAssocInv y₁ y₂) := by
  ext
  simp only [slotUnitPast, unitSq₁, unitSq₃, compNat_hom, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left'_iso, 
    Category.id_comp, Category.comp_id, Category.assoc, comp_whiskerRight,
    whiskerLeft_comp, id_whiskerRight]
  bicategory

omit [MonoidalBicategory B] in
theorem squarePaste_whiskerLeft_mid {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' w₀'' : X'' ⟶ Y''} (u : w'' ≅ w₀'') (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w₀'' ≅ w' ≫ b') :
    squarePaste σ (whiskerLeftIso b u ≪≫ τ) = whiskerLeftIso (a ≫ b) u ≪≫ squarePaste σ τ := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_right_assoc]

set_option hygiene false in
local notation "E″" => (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E))
set_option hygiene false in
local notation "XE" => (𝟙 (y₁ ⊗ y₂) ⊗ₘ E)
set_option hygiene false in
local notation "RX" => runit (y₁ ⊗ y₂)
set_option hygiene false in
local notation "a•R" => assocInv y₁ y₂ R
set_option hygiene false in
local notation "aR" => assoc y₁ y₂ R
set_option hygiene false in
local notation "a•I" => assocInv y₁ y₂ (unitObj B)
set_option hygiene false in
local notation "Z1R" => (Z ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "SR" => (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R)
set_option hygiene false in
local notation "tE" => tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (runit y₂)
set_option hygiene false in
local notation "ρ̂" => rightTwoUnitorAssocInv y₁ y₂

theorem slotTopSinkPast_eq_compNat {y₁ y₂ R : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (E : R ⟶ unitObj B) :
    slotTopSinkPast Z E =
      whiskerRightIso (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (runit y₂)).symm Z ≪≫
        whiskerLeftIso ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ≫ (𝟙 y₁ ⊗ₘ runit y₂)) ((λ_ Z).symm ≪≫ whiskerLeftIso (𝟙 _) (ρ_ Z).symm) ≪≫
        compNat (squarePaste (slotKappaInv y₁ y₂ E) (unitSq₁ y₁ y₂))
          (compNat (squarePaste (blockInterchange Z E) (runitNat Z).symm)
            (squarePaste (slotKappa y₁ y₂ E) (unitSq₃ y₁ y₂))) ≪≫
        whiskerLeftIso (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R)
          (whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) (rightTwoUnitorAssocInv y₁ y₂) ≪≫
            tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (runit y₂)) := by
  ext
  simp only [slotTopSinkPast, topPairUnnest_eq, unitSq₁, unitSq₃, compNat_hom, squarePaste_hom, bicategoricalIsoComp,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso, 
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight, id_whiskerRight]
  calc _ = (tE).inv ▷ Z ⊗≫ (E″ ◁ (ρ̂).inv) ▷ Z ⊗≫ ((slotKappaInv y₁ y₂ E).hom ▷ RX) ▷ Z ⊗≫
          a•R ◁ XE ◁ (runitNat Z).inv ⊗≫ a•R ◁ (blockInterchange Z E).hom ▷ RX ⊗≫
          a•R ◁ Z1R ◁ (((assocUnit y₁ y₂ R).hom ▷ XE ≫ (α_ _ _ _).hom ≫ aR ◁ (slotKappaInv y₁ y₂ E).inv) ▷ RX) ⊗≫
          SR ◁ E″ ◁ (ρ̂).hom ⊗≫ SR ◁ (tE).hom := by
        bicategory
    _ = (tE).inv ▷ Z ⊗≫ (E″ ◁ (ρ̂).inv) ▷ Z ⊗≫ ((slotKappaInv y₁ y₂ E).hom ▷ RX) ▷ Z ⊗≫
          a•R ◁ XE ◁ (runitNat Z).inv ⊗≫ a•R ◁ (blockInterchange Z E).hom ▷ RX ⊗≫
          a•R ◁ Z1R ◁ (((λ_ _).hom ≫ (ρ_ _).inv ≫ XE ◁ (assocUnit y₁ y₂ (unitObj B)).hom ≫ (α_ _ _ _).inv ≫
            (slotKappa y₁ y₂ E).hom ▷ a•I ≫ (α_ _ _ _).hom) ▷ RX) ⊗≫
          SR ◁ E″ ◁ (ρ̂).hom ⊗≫ SR ◁ (tE).hom := by
        rw [assocUnit_slotKappa]
    _ = _ := by
        bicategory

/-- The box `P ⊗ U` passing the unitor-carried pair `a• ⊙ R_X` (the unit twin of `blockInterchange P (U ⊗ G)` read through
`rightTwoUnitorAssocInv`). -/
def boxUnitSq (y₁ y₂ : B) (P : y₁ ⟶ y₁) :
    (assocInv y₁ y₂ (unitObj B) ≫ runit (y₁ ⊗ y₂)) ≫ (P ⊗ₘ 𝟙 y₂) ≅
      (P ⊗ₘ 𝟙 (y₂ ⊗ unitObj B)) ≫ (assocInv y₁ y₂ (unitObj B) ≫ runit (y₁ ⊗ y₂)) :=
  whiskerRightIso (rightTwoUnitorAssocInv y₁ y₂) (P ⊗ₘ 𝟙 y₂) ≪≫ blockInterchange P (runit y₂) ≪≫
    whiskerLeftIso _ (rightTwoUnitorAssocInv y₁ y₂).symm

/-- Stages (1)-(2) of `slotBoxSinkFuse`: the box `P ⊗ U_{y₂ ⊗ T}` after `a` is `(P ⊗ U_{y₂}) ⊗ U_T` before it. -/
def stageBox (y₁ y₂ : B) (P : y₁ ⟶ y₁) (T : B) :
    assoc y₁ y₂ T ≫ (P ⊗ₘ 𝟙 (y₂ ⊗ T)) ≅ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T :=
  whiskerLeftIso (assoc y₁ y₂ T) (tensorIdRight P y₂ T).symm ≪≫ (assocNat P (𝟙 y₂) (𝟙 T)).symm

set_option hygiene false in
local notation "P1" => (P ⊗ₘ 𝟙 y₂)
set_option hygiene false in
local notation "P11" => ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 (unitObj B))
set_option hygiene false in
local notation "Pb'" => (P ⊗ₘ 𝟙 (y₂ ⊗ unitObj B))
set_option hygiene false in
local notation "aI" => assoc y₁ y₂ (unitObj B)
set_option hygiene false in
local notation "RU" => (𝟙 y₁ ⊗ₘ runit y₂)
set_option hygiene false in
local notation "ρ" => rightTwoUnitor y₁ y₂
set_option hygiene false in
local notation "ηI" => assocUnit y₁ y₂ (unitObj B)
set_option hygiene false in
local notation "εI" => assocCounit y₁ y₂ (unitObj B)

/-- `rightTwoUnitorAssocInv` is the mate of `rightTwoUnitor`: `ρ_{X,Y} = (η ▷ R_X) ; (a ◁ ρ•)` (the left triangle of `a ⊣ a•`,
one interchange). -/
theorem rightTwoUnitorAssocInv_mate (y₁ y₂ : B) :
    (λ_ (runit (y₁ ⊗ y₂))).inv ≫ (assocUnit y₁ y₂ (unitObj B)).hom ▷ runit (y₁ ⊗ y₂) ≫ (α_ _ _ _).hom ≫
        assoc y₁ y₂ (unitObj B) ◁ (rightTwoUnitorAssocInv y₁ y₂).hom =
      (rightTwoUnitor y₁ y₂).hom := by
  have T : (ηI).hom ▷ aI ⊗≫ aI ◁ (εI).hom = (λ_ aI).hom ≫ (ρ_ aI).inv :=
    ((assocEquiv B).app (y₁, y₂, unitObj B)).left_triangle_hom
  unfold rightTwoUnitorAssocInv varTgtFirst
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, rightTwoUnitorTgt,
    rightTwoUnitorSrc]
  calc _ = (λ_ _).inv ≫ (ηI).hom ▷ RX ≫ (aI ≫ a•I) ◁ (ρ).hom ≫ (α_ _ _ _).hom ≫ aI ◁ (α_ _ _ _).inv ≫
          aI ◁ (εI).hom ▷ RU ≫ aI ◁ (λ_ _).hom := by
        bicategory
    _ = (λ_ _).inv ≫ 𝟙 _ ◁ (ρ).hom ≫ (ηI).hom ▷ (aI ≫ RU) ≫ (α_ _ _ _).hom ≫ aI ◁ (α_ _ _ _).inv ≫
          aI ◁ (εI).hom ▷ RU ≫ aI ◁ (λ_ _).hom := by
        rw [← whisker_exchange_assoc]
    _ = (ρ).hom ≫ (λ_ (aI ≫ RU)).inv ≫ (α_ _ _ _).inv ≫ ((ηI).hom ▷ aI ⊗≫ aI ◁ (εI).hom) ▷ RU ≫ (α_ _ _ _).hom ≫
          aI ◁ (λ_ _).hom := by
        bicategory
    _ = _ := by
        rw [T]
        bicategory

/-- The inverse form of `rightTwoUnitorAssocInv_mate`: `a ◁ ρ•⁻¹ = ρ⁻¹ ; (η ▷ R_X)`. -/
theorem rightTwoUnitorAssocInv_mate_inv (y₁ y₂ : B) :
    assoc y₁ y₂ (unitObj B) ◁ (rightTwoUnitorAssocInv y₁ y₂).inv =
      (rightTwoUnitor y₁ y₂).inv ≫ (λ_ (runit (y₁ ⊗ y₂))).inv ≫ (assocUnit y₁ y₂ (unitObj B)).hom ▷ runit (y₁ ⊗ y₂) ≫
        (α_ _ _ _).hom := by
  have m := rightTwoUnitorAssocInv_mate y₁ y₂
  symm
  rw [Iso.inv_comp_eq, ← m]
  simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

theorem boxUnit_isModif (y₁ y₂ : B) (P : y₁ ⟶ y₁) :
    IsModif (compNat (unitSq₃ y₁ y₂) (boxUnitSq y₁ y₂ P))
      (compNat (runitNat (P ⊗ₘ 𝟙 y₂)).symm (unitSq₃ y₁ y₂)) ((λ_ _).hom ≫ (ρ_ _).inv) (stageBox y₁ y₂ P (unitObj B)).hom := by
  have h := rightTwoUnitor_naturality (B := B) P (𝟙 y₂)
  simp only [rightTwoUnitorSrcNat, rightTwoUnitorTgtNat, compNat_hom, whiskerNatLeft_runitNat_id, Iso.trans_hom,
    Iso.symm_hom, whiskerRightIso_hom, rightTwoUnitorTgt, rightTwoUnitorSrc] at h
  have hinv : (runitNat (P ⊗ₘ 𝟙 y₂)).inv =
      (ρ).hom ▷ P1 ≫ (α_ _ _ _).hom ≫ aI ◁ ((blockInterchange P (runit y₂)).hom ≫ (tensorIdRight P y₂ (unitObj B)).inv ▷ RU) ≫
        (α_ _ _ _).inv ≫ (assocNat P (𝟙 y₂) (𝟙 (unitObj B))).inv ▷ RU ≫ (α_ _ _ _).hom ≫ P11 ◁ (ρ).inv := by
    rw [← cancel_epi (runitNat (P ⊗ₘ 𝟙 y₂)).hom, Iso.hom_inv_id, ← reassoc_of% h]
    simp
  have tri := rightTwoUnitorAssocInv_mate_inv y₁ y₂
  unfold IsModif
  simp only [compNat_hom, unitSq₃, boxUnitSq, stageBox, Iso.trans_hom, Iso.symm_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight, hinv, rightTwoUnitorTgt, rightTwoUnitorSrc]
  calc _ = RX ◁ ((λ_ P1).hom ≫ (ρ_ P1).inv) ⊗≫ (ρ).hom ▷ P1 ⊗≫ aI ◁ (blockInterchange P (runit y₂)).hom ⊗≫
          (aI ◁ (tensorIdRight P y₂ (unitObj B)).inv ≫ (assocNat P (𝟙 y₂) (𝟙 (unitObj B))).inv) ▷ RU ⊗≫
          P11 ◁ ((ρ).inv ≫ (λ_ RX).inv ≫ (ηI).hom ▷ RX ≫ (α_ _ _ _).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = RX ◁ ((λ_ P1).hom ≫ (ρ_ P1).inv) ⊗≫ (ρ).hom ▷ P1 ⊗≫ aI ◁ (blockInterchange P (runit y₂)).hom ⊗≫
          ((aI ◁ (tensorIdRight P y₂ (unitObj B)).inv ≫ (assocNat P (𝟙 y₂) (𝟙 (unitObj B))).inv) ▷ RU ≫
            (P11 ≫ aI) ◁ (rightTwoUnitorAssocInv y₁ y₂).inv) ⊗≫ 𝟙 _ := by
        rw [← tri]
        bicategory
    _ = RX ◁ ((λ_ P1).hom ≫ (ρ_ P1).inv) ⊗≫ (ρ).hom ▷ P1 ⊗≫ aI ◁ (blockInterchange P (runit y₂)).hom ⊗≫
          ((aI ≫ Pb') ◁ (rightTwoUnitorAssocInv y₁ y₂).inv ≫
            (aI ◁ (tensorIdRight P y₂ (unitObj B)).inv ≫ (assocNat P (𝟙 y₂) (𝟙 (unitObj B))).inv) ▷ (a•I ≫ RX)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = RX ◁ ((λ_ P1).hom ≫ (ρ_ P1).inv) ⊗≫
          ((λ_ RX).inv ≫ (ηI).hom ▷ RX ≫ (α_ _ _ _).hom ≫ aI ◁ (rightTwoUnitorAssocInv y₁ y₂).hom) ▷ P1 ⊗≫
          aI ◁ (blockInterchange P (runit y₂)).hom ⊗≫ (aI ≫ Pb') ◁ (rightTwoUnitorAssocInv y₁ y₂).inv ⊗≫
          (aI ◁ (tensorIdRight P y₂ (unitObj B)).inv ≫ (assocNat P (𝟙 y₂) (𝟙 (unitObj B))).inv) ▷ (a•I ≫ RX) ⊗≫ 𝟙 _ := by
        rw [rightTwoUnitorAssocInv_mate]
        bicategory
    _ = _ := by
        simp only [rightTwoUnitorAssocInv, varTgtFirst, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
          whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc,
          whiskerLeft_comp, comp_whiskerRight]
        bicategory

/-- The unit square passing the sink's `a•` with the carried `a• ⊙ R_X`. -/
def unitSq₅ (y₁ y₂ : B) :
    (assocInv y₁ y₂ (unitObj B) ≫ runit (y₁ ⊗ y₂)) ≫ 𝟙 (y₁ ⊗ y₂) ≅ assocInv y₁ y₂ (unitObj B) ≫ runit (y₁ ⊗ y₂) :=
  ρ_ _

/-- `L_I ≅ R_I` as a square at the empty rest. -/
def lruSq : runit (unitObj B) ≫ 𝟙 (unitObj B) ≅ lunit (unitObj B) ≫ 𝟙 (unitObj B) :=
  whiskerRightIso lunitIsoRunitUnit.symm (𝟙 (unitObj B))

/-- `topSinkUnit F` as a square with the empty rest `𝟙 I` on the right. -/
def tsuSq {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    (𝟙 y₁ ⊗ₘ runit y₂) ≫ F ≅ (assocInv y₁ y₂ (unitObj B) ≫ (F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) ≫ 𝟙 (unitObj B) :=
  topSinkUnit F ≪≫ (ρ_ _).symm

theorem tsuSq_eq_compNat {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    tsuSq F = whiskerLeftIso (𝟙 y₁ ⊗ₘ runit y₂) ((λ_ F).symm ≪≫ whiskerLeftIso (𝟙 _) (ρ_ F).symm) ≪≫
      compNat (unitSq₁ y₁ y₂) (compNat (runitNat F).symm lruSq) := by
  ext
  simp only [tsuSq, topSinkUnit, unitSq₁, lruSq, compNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

theorem tsuSq_eq_compNat' {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    tsuSq F = whiskerRightIso (rightTwoUnitorAssocInv y₁ y₂).symm F ≪≫
      whiskerLeftIso (assocInv y₁ y₂ (unitObj B) ≫ runit (y₁ ⊗ y₂)) ((λ_ F).symm ≪≫ whiskerLeftIso (𝟙 _) (ρ_ F).symm) ≪≫
      compNat (unitSq₅ y₁ y₂) (compNat (runitNat F).symm lruSq) := by
  ext
  simp only [tsuSq, topSinkUnit, unitSq₅, lruSq, compNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
  bicategory

theorem sinkTopEmptyPast_eq' {y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ unitObj B) :
    sinkTopEmptyPast F E =
      whiskerRightIso (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (runit y₂)).symm F ≪≫ squarePaste (sinkBottomPast F E) (tsuSq F) ≪≫
        whiskerLeftIso (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) (ρ_ E) := by
  rw [sinkTopEmptyPast_eq]
  ext
  simp only [tsuSq, squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp]
  bicategory

theorem blockInterchange_runit_eq {y₁ y₂ : B} (P : y₁ ⟶ y₁) :
    blockInterchange P (runit y₂) =
      whiskerRightIso (rightTwoUnitorAssocInv y₁ y₂).symm (P ⊗ₘ 𝟙 y₂) ≪≫ boxUnitSq y₁ y₂ P ≪≫
        whiskerLeftIso (P ⊗ₘ 𝟙 (y₂ ⊗ unitObj B)) (rightTwoUnitorAssocInv y₁ y₂) := by
  ext
  simp [boxUnitSq]

/-- The unit squares past `a ⊙ a•` at the empty rest cancel against `assocUnit`⁻¹ (the unit twin of
`slotKappa_kappaInv_isModif`). -/
theorem unitSq_assocUnit_isModif (y₁ y₂ : B) :
    IsModif (compNat (unitSq₃ y₁ y₂) (unitSq₅ y₁ y₂)) (idNat (runit (y₁ ⊗ y₂))) (λ_ (𝟙 (y₁ ⊗ y₂))).hom
      (assocUnit y₁ y₂ (unitObj B)).inv := by
  unfold IsModif
  rw [← cancel_mono ((assocUnit y₁ y₂ (unitObj B)).hom ▷ runit (y₁ ⊗ y₂))]
  simp only [compNat_hom, idNat_hom, unitSq₃, unitSq₅, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
    inv_hom_whiskerRight, Category.comp_id]
  bicategory

omit [MonoidalBicategory B] in
theorem squarePaste_whiskerLeft_second' {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'}
    {b' b₀' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (ε : b' ≅ b₀') (σ : a ≫ w' ≅ w ≫ a')
    (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste σ (τ ≪≫ whiskerLeftIso w' ε) = squarePaste σ τ ≪≫ whiskerLeftIso w (whiskerLeftIso a' ε) := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]

theorem slotTopSinkPast_eq {y₁ y₂ R : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (E : R ⟶ unitObj B) :
    slotTopSinkPast Z E =
      whiskerRightIso (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (runit y₂)).symm Z ≪≫
        squarePaste (slotPast Z E) (slotUnitPast Z) ≪≫
        whiskerLeftIso (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (runit y₂)) := by
  rw [slotTopSinkPast_eq_compNat, slotPast_eq_compNat, slotUnitPast_eq_compNat, squarePaste_whiskerLeft_mid,
    squarePaste_whiskerLeft_second', ← compNat_squarePaste, ← compNat_squarePaste]
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]

end

section SinkFuse
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **The unit twin of the fuse law**: the right unitor of the top pair passing the fused sink `Z ⊙ (P ⊗ U) ⊙ F` (as
`topSinkUnit`) is the pasting of its passes of the three pieces (`slotUnitPast Z`, `blockInterchange P (runit y₂)`,
`topSinkUnit F`) followed by the fuse at the empty rest (stage by stage, as `slotBoxSinkFuse_isModif`: `boxUnit_isModif`,
`unitSq_assocUnit_isModif`, `runitNat_symm_isModif` twice). -/
theorem topSinkUnit_fuse_isModif {y₁ y₂ : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (P : y₁ ⟶ y₁) (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    IsModif (compNat (slotUnitPast Z) (compNat (blockInterchange P (runit y₂)) (tsuSq F)))
      (tsuSq (Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F)) (𝟙 (Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F))
      (BraidedMonoidalBicategory.slotBoxSinkFuse Z P F (unitObj B)).hom := by
  rw [slotUnitPast_eq_compNat, blockInterchange_runit_eq, tsuSq_eq_compNat' F, tsuSq_eq_compNat (Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F),
    BraidedMonoidalBicategory.slotBoxSinkFuse_eq',
    ← Iso.trans_assoc (whiskerLeftIso (𝟙 y₁ ⊗ₘ runit y₂) _) (compNat (unitSq₁ y₁ y₂) _)
      (whiskerLeftIso _ (rightTwoUnitorAssocInv y₁ y₂)),
    compNat_conj_middle, compNat_conj_first, whiskerRightIso_symm_cancel, compNat_conj_middle, whiskerRightIso_symm_cancel]
  have H₁ := ((boxUnit_isModif y₁ y₂ P).whiskerRight (compNat (unitSq₅ y₁ y₂) (compNat (runitNat F).symm lruSq))).whiskerLeft
    (compNat (unitSq₁ y₁ y₂) (runitNat Z).symm)
  have H₂ := ((unitSq_assocUnit_isModif y₁ y₂).whiskerRight (compNat (runitNat F).symm lruSq)).whiskerLeft
    (compNat (unitSq₁ y₁ y₂) (compNat (runitNat Z).symm (runitNat (P ⊗ₘ 𝟙 y₂)).symm))
  have H₃ := ((IsModif.trans (A := whiskerLeftIso Z (Iso.refl ((P ⊗ₘ 𝟙 y₂) ≫ F)))
    (A' := whiskerLeftIso (Z ⊗ₘ 𝟙 (unitObj B)) (tensorRightComp (P ⊗ₘ 𝟙 y₂) F (unitObj B)))
    (B := Iso.refl (Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F)) (B' := tensorRightComp Z ((P ⊗ₘ 𝟙 y₂) ≫ F) (unitObj B))
    ((runitNat_symm_isModif (P ⊗ₘ 𝟙 y₂) F).whiskerLeft (runitNat Z).symm)
    (runitNat_symm_isModif Z ((P ⊗ₘ 𝟙 y₂) ≫ F))).whiskerRight lruSq).whiskerLeft (unitSq₁ y₁ y₂)
  have key : IsModif
      (compNat (whiskerLeftIso (𝟙 y₁ ⊗ₘ runit y₂) ((λ_ Z).symm ≪≫ whiskerLeftIso (𝟙 _) (ρ_ Z).symm) ≪≫
          compNat (unitSq₁ y₁ y₂) (compNat (runitNat Z).symm (unitSq₃ y₁ y₂)))
        (compNat (boxUnitSq y₁ y₂ P)
          (whiskerLeftIso (assocInv y₁ y₂ (unitObj B) ≫ runit (y₁ ⊗ y₂)) ((λ_ F).symm ≪≫ whiskerLeftIso (𝟙 _) (ρ_ F).symm) ≪≫
            compNat (unitSq₅ y₁ y₂) (compNat (runitNat F).symm lruSq))))
      (whiskerLeftIso (𝟙 y₁ ⊗ₘ runit y₂)
          ((λ_ (Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F)).symm ≪≫ whiskerLeftIso (𝟙 _) (ρ_ (Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F)).symm) ≪≫
        compNat (unitSq₁ y₁ y₂) (compNat (runitNat (Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F)).symm lruSq))
      (Iso.refl _ ≪⊗≫
        whiskerLeftIso (𝟙 (y₁ ⊗ y₂) ≫ Z)
          (whiskerRightIso (λ_ (P ⊗ₘ 𝟙 y₂) ≪≫ (ρ_ (P ⊗ₘ 𝟙 y₂)).symm) (𝟙 (y₁ ⊗ y₂) ≫ F ≫ 𝟙 (unitObj B))) ≪⊗≫
        whiskerLeftIso (𝟙 (y₁ ⊗ y₂) ≫ Z ≫ (P ⊗ₘ 𝟙 y₂)) (whiskerRightIso (λ_ (𝟙 (y₁ ⊗ y₂))) (F ≫ 𝟙 (unitObj B))) ≪⊗≫
        whiskerLeftIso (𝟙 (y₁ ⊗ y₂))
          (whiskerRightIso (whiskerLeftIso Z (Iso.refl ((P ⊗ₘ 𝟙 y₂) ≫ F)) ≪≫ Iso.refl (Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F))
            (𝟙 (unitObj B))) ≪⊗≫ Iso.refl _).hom
      (Iso.refl _ ≪⊗≫
        whiskerLeftIso (assocInv y₁ y₂ (unitObj B) ≫ (Z ⊗ₘ 𝟙 (unitObj B)))
          (whiskerRightIso (stageBox y₁ y₂ P (unitObj B))
            (assocInv y₁ y₂ (unitObj B) ≫ (F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B))) ≪⊗≫
        whiskerLeftIso (assocInv y₁ y₂ (unitObj B) ≫ (Z ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 (unitObj B)))
          (whiskerRightIso (assocUnit y₁ y₂ (unitObj B)).symm ((F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B))) ≪⊗≫
        whiskerLeftIso (assocInv y₁ y₂ (unitObj B))
          (whiskerRightIso (tensorRightComp₃ Z (P ⊗ₘ 𝟙 y₂) F (unitObj B)) (lunit (unitObj B))) ≪⊗≫ Iso.refl _).hom := by
    refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp H₁ ?_
      (IsModif.bicategoricalIsoComp H₂ ?_ (IsModif.bicategoricalIsoComp H₃ ?_ (IsModif.id _))))
    all_goals
      unfold IsModif
      simp only [compNat_hom, idNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
        whiskerLeftIso_hom, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
        BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
        BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
        BicategoricalCoherence.right'_iso, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp,
        Category.comp_id]
      bicategory
  have e : (Iso.refl _ ≪⊗≫
        whiskerLeftIso (𝟙 (y₁ ⊗ y₂) ≫ Z)
          (whiskerRightIso (λ_ (P ⊗ₘ 𝟙 y₂) ≪≫ (ρ_ (P ⊗ₘ 𝟙 y₂)).symm) (𝟙 (y₁ ⊗ y₂) ≫ F ≫ 𝟙 (unitObj B))) ≪⊗≫
        whiskerLeftIso (𝟙 (y₁ ⊗ y₂) ≫ Z ≫ (P ⊗ₘ 𝟙 y₂)) (whiskerRightIso (λ_ (𝟙 (y₁ ⊗ y₂))) (F ≫ 𝟙 (unitObj B))) ≪⊗≫
        whiskerLeftIso (𝟙 (y₁ ⊗ y₂))
          (whiskerRightIso (whiskerLeftIso Z (Iso.refl ((P ⊗ₘ 𝟙 y₂) ≫ F)) ≪≫ Iso.refl (Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F))
            (𝟙 (unitObj B))) ≪⊗≫ Iso.refl _).hom = 𝟙 (Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F) := by
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
      BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id]
    bicategory
  rw [e] at key
  exact key
/-- **The top twin of `slotBoxSinkFuse_sinkBottomPast`** (side B step 29): the top-empty carry of the fused sink
`Z ⊙ (P ⊗ U) ⊙ F` past `E` is the pasting of the three carries of its pieces (`slotTopSinkPast Z E`, the box interchange
`blockInterchange P ((U ⊗ E) ⊙ R)`, `sinkTopEmptyPast F E`) and the fuse; the entering fused event is bare, so no unfuse.
Each top carry is the bottom carry pasted with the unit carry of `U_{y₁} ⊗ R_{y₂}` (`slotTopSinkPast_eq`,
`blockInterchange_comp_right`, `sinkTopEmptyPast_eq'`), the bottom layer is `slotBoxSinkFuse_isModif`, the unit layer
`topSinkUnit_fuse_isModif`, and the layers paste (`IsModif.squarePaste`, `compNat_squarePaste`). -/
theorem slotBoxSinkFuse_sinkTopEmptyPast {y₁ y₂ R : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (P : y₁ ⟶ y₁) (F : y₁ ⊗ y₂ ⟶ unitObj B)
    (E : R ⟶ unitObj B) :
    sinkTopEmptyPast (Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F) E =
      compNat (slotTopSinkPast Z E) (compNat (blockInterchange P ((𝟙 y₂ ⊗ₘ E) ≫ runit y₂)) (sinkTopEmptyPast F E)) ≪≫
        whiskerRightIso (BraidedMonoidalBicategory.slotBoxSinkFuse Z P F R) E := by
  have key := IsModif.squarePaste (BraidedMonoidalBicategory.slotBoxSinkFuse_isModif Z P F E)
    (topSinkUnit_fuse_isModif Z P F)
  unfold IsModif at key
  rw [whiskerLeft_id, Category.id_comp] at key
  rw [slotTopSinkPast_eq, blockInterchange_comp_right, sinkTopEmptyPast_eq' (Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F), sinkTopEmptyPast_eq' F,
    compNat_conj_first, compNat_conj_middle, compNat_conj_first, whiskerRightIso_symm_cancel, compNat_conj_middle,
    whiskerRightIso_symm_cancel, compNat_conj_last, compNat_conj_last, compNat_squarePaste, compNat_squarePaste]
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [key, Category.assoc, ← whisker_exchange]

end SinkFuse

section
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The split paste of side B step 29: the three opening moves read backwards (`slotTopSinkPast Z E`,
`blockInterchange P ((U ⊗ E) ⊙ R)`, `sinkTopEmptyPast F E`, each inverted), pasted along the top event. -/
abbrev topSplitPaste {y₁ y₂ R : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (P : y₁ ⟶ y₁) (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ unitObj B) :=
  squarePaste (slotTopSinkPast Z E).symm
    (squarePaste (blockInterchange P ((𝟙 y₂ ⊗ₘ E) ≫ runit y₂)).symm (sinkTopEmptyPast F E).symm)

end

section SinkFuse
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- `slotBoxSinkFuse_sinkTopEmptyPast` in the split form of `tlComp_lift_split₃` (the squares read backwards, as the generated
opening moves of side B step 29 do). -/
theorem slotBoxSinkFuse_sinkTopEmptyPast_split {y₁ y₂ R : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (P : y₁ ⟶ y₁)
    (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ unitObj B) :
    (BraidedMonoidalBicategory.slotBoxSinkFuse Z P F R).inv ▷ E ≫ (topSplitPaste Z P F E).hom =
      (sinkTopEmptyPast (Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F) E).symm.hom ≫
        (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E) ≫ runit y₂)) ◁ (Iso.refl (Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F)).inv := by
  rw [Iso.refl_inv, whiskerLeft_id, Category.comp_id, Iso.symm_hom, slotBoxSinkFuse_sinkTopEmptyPast, Iso.trans_inv,
    whiskerRightIso_inv]
  congr 1
  have e' := compNat_symm_symm (blockInterchange P ((𝟙 y₂ ⊗ₘ E) ≫ runit y₂)).symm (sinkTopEmptyPast F E).symm
  have e := compNat_symm_symm (slotTopSinkPast Z E).symm
    (squarePaste (blockInterchange P ((𝟙 y₂ ⊗ₘ E) ≫ runit y₂)).symm (sinkTopEmptyPast F E).symm)
  simp only [Iso.symm_symm_eq] at e e'
  rw [e', e, Iso.symm_inv]

end SinkFuse

section
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `tlComp_lift_split₃` for the top form: the last squares `C₃`, `C` lifted by `tlComp₂₂Top` (their vertical edges `S₃`, `A₃`,
`A` end at `I`), the merge `dd` lifted with the regrouping onto `R_X` (coherence from the plain lift). -/
theorem tlCompTop_lift_split₃ (X : B) {R R₁ R₂ R₃ P Q₁ Q₂ : B} {F : R ⟶ R₃} {F₁ : R ⟶ R₁} {F₂ : R₁ ⟶ R₂} {F₃ : R₂ ⟶ R₃}
    {S₃ : R₃ ⟶ unitObj B} {S₂ : R₂ ⟶ Q₂} {S₁ : R₁ ⟶ Q₁} {S : R ⟶ P} {A : P ⟶ unitObj B} {A₁ : P ⟶ Q₁} {A₂ : Q₁ ⟶ Q₂}
    {A₃ : Q₂ ⟶ unitObj B} {g : F₁ ≫ F₂ ≫ F₃ ≅ F} {C : F ≫ S₃ ≅ S ≫ A} {C₃ : F₃ ≫ S₃ ≅ S₂ ≫ A₃} {C₂ : F₂ ≫ S₂ ≅ S₁ ≫ A₂}
    {C₁ : F₁ ≫ S₁ ≅ S ≫ A₁} {dd : A₁ ≫ A₂ ≫ A₃ ≅ A}
    (H : g.inv ▷ S₃ ≫ (squarePaste C₁ (squarePaste C₂ C₃)).hom = C.hom ≫ S ◁ dd.inv) :
    (tlComp₃₁ X g).inv ▷ ((𝟙 X ⊗ₘ S₃) ≫ runit X) ≫
        (squarePaste (tlComp₂₂ X C₁) (squarePaste (tlComp₂₂ X C₂) (tlComp₂₂Top X C₃))).hom =
      (tlComp₂₂Top X C).hom ≫ (𝟙 X ⊗ₘ S) ◁ (whiskerLeftIso (𝟙 X ⊗ₘ A₁) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (tlComp₃₁ X dd) (runit X)).inv := by
  have h := tlComp_lift_split₃ X H
  simp only [tlComp₂₂Top, squarePaste_hom, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp] at h ⊢
  calc _ = (α_ _ _ _).inv ≫ ((tlComp₃₁ X g).inv ▷ (𝟙 X ⊗ₘ S₃) ≫ (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ F₁) ◁ (α_ _ _ _).hom ≫
            (𝟙 X ⊗ₘ F₁) ◁ (𝟙 X ⊗ₘ F₂) ◁ (tlComp₂₂ X C₃).hom ≫ (𝟙 X ⊗ₘ F₁) ◁ (α_ _ _ _).inv ≫
            (𝟙 X ⊗ₘ F₁) ◁ (tlComp₂₂ X C₂).hom ▷ (𝟙 X ⊗ₘ A₃) ≫ (𝟙 X ⊗ₘ F₁) ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
            (tlComp₂₂ X C₁).hom ▷ ((𝟙 X ⊗ₘ A₂) ≫ (𝟙 X ⊗ₘ A₃)) ≫ (α_ _ _ _).hom) ▷ runit X ⊗≫
          𝟙 ((𝟙 X ⊗ₘ S) ≫ (𝟙 X ⊗ₘ A₁) ≫ (𝟙 X ⊗ₘ A₂) ≫ (𝟙 X ⊗ₘ A₃) ≫ runit X) := by
        bicategory
    _ = (α_ _ _ _).inv ≫ ((tlComp₂₂ X C).hom ≫ (𝟙 X ⊗ₘ S) ◁ (tlComp₃₁ X dd).inv) ▷ runit X ⊗≫
          𝟙 ((𝟙 X ⊗ₘ S) ≫ (𝟙 X ⊗ₘ A₁) ≫ (𝟙 X ⊗ₘ A₂) ≫ (𝟙 X ⊗ₘ A₃) ≫ runit X) := by
        rw [h]
    _ = _ := by
        bicategory

end

section Shapes

variable {C : Type u} [Bicategory.{w, v} C]

/-- The three-fold split shape of a stage square whiskered by the rest of the word (the three-factor `split_rest_of`): from
the split identity `H` of the merge `g` of the entering event, the carry `C` past it, the carries `C₁ C₂ C₃` past the factors
and the merge `dd` of the exiting event. -/
theorem split₃_rest_of {X R₁ R₂ R₃ P Q Q₁ Q₂ T : C} {F : X ⟶ R₃} {F₁ : X ⟶ R₁} {F₂ : R₁ ⟶ R₂} {F₃ : R₂ ⟶ R₃}
    {S₃ : R₃ ⟶ Q} {S₂ : R₂ ⟶ Q₂} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A : P ⟶ Q} {A₁ : P ⟶ Q₁} {A₂ : Q₁ ⟶ Q₂} {A₃ : Q₂ ⟶ Q}
    {g : F₁ ≫ F₂ ≫ F₃ ≅ F} {C : F ≫ S₃ ≅ S ≫ A} {C₃ : F₃ ≫ S₃ ≅ S₂ ≫ A₃} {C₂ : F₂ ≫ S₂ ≅ S₁ ≫ A₂}
    {C₁ : F₁ ≫ S₁ ≅ S ≫ A₁} {dd : A₁ ≫ A₂ ≫ A₃ ≅ A}
    (H : g.inv ▷ S₃ ≫ (squarePaste C₁ (squarePaste C₂ C₃)).hom = C.hom ≫ S ◁ dd.inv) (rest : Q ⟶ T) :
    (α_ _ _ _).inv ≫ C.hom ▷ rest ≫ (α_ _ _ _).hom ≫
        S ◁ (dd.inv ▷ rest ≫ (α_ _ _ _).hom ≫ A₁ ◁ (α_ _ _ _).hom) =
      g.inv ▷ (S₃ ≫ rest) ≫ (α_ _ _ _).hom ≫ F₁ ◁ (α_ _ _ _).hom ≫
        F₁ ◁ F₂ ◁ ((α_ _ _ _).inv ≫ C₃.hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        F₁ ◁ ((α_ _ _ _).inv ≫ C₂.hom ▷ (A₃ ≫ rest) ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ C₁.hom ▷ (A₂ ≫ A₃ ≫ rest) ≫ (α_ _ _ _).hom := by
  simp only [squarePaste_hom] at H
  refine Eq.trans (b := (α_ _ _ _).inv ≫ (C.hom ≫ S ◁ dd.inv) ▷ rest ≫ (α_ _ _ _).hom ≫
    S ◁ ((α_ _ _ _).hom ≫ A₁ ◁ (α_ _ _ _).hom)) ?_ ?_
  · bicategory
  · rw [← H]
    bicategory

/-- The three-fold fuse shape of a stage square whiskered by the rest of the word: from the modification axiom `H` of the fusing
2-cells `θ` (at the target of the carried event) and `θ'` (at its source) against the carry `n'` of the fused event and the
three carries `n₁ n₂ n₃` of its factors, in the generated form `step ≫ Op_N = Op_{N-1} ≫ three swaps` with `Op = fuse⁻¹`. -/
theorem fuse₃_rest_of {P Q R S T U V W Y : C} {x : P ⟶ Q} {S₁ : Q ⟶ R} {S₂ : R ⟶ S} {S₃ : S ⟶ T} {s' : Q ⟶ T}
    {F₁ : P ⟶ U} {x' : U ⟶ R} {F₂ : U ⟶ V} {x'' : V ⟶ S} {F₃ : V ⟶ W} {y : W ⟶ T} {t' : P ⟶ W}
    {n₁ : x ≫ S₁ ≅ F₁ ≫ x'} {n₂ : x' ≫ S₂ ≅ F₂ ≫ x''} {n₃ : x'' ≫ S₃ ≅ F₃ ≫ y} {n' : x ≫ s' ≅ t' ≫ y}
    {θ : S₁ ≫ S₂ ≫ S₃ ≅ s'} {θ' : F₁ ≫ F₂ ≫ F₃ ≅ t'}
    (H : x ◁ θ.hom ≫ n'.hom = (compNat n₁ (compNat n₂ n₃)).hom ≫ θ'.hom ▷ y) (rest : T ⟶ Y) :
    (α_ _ _ _).inv ≫ n'.hom ▷ rest ≫ (α_ _ _ _).hom ≫ θ'.inv ▷ (y ≫ rest) ≫ (α_ _ _ _).hom ≫
        F₁ ◁ (α_ _ _ _).hom =
      x ◁ (θ.inv ▷ rest ≫ (α_ _ _ _).hom ≫ S₁ ◁ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        n₁.hom ▷ (S₂ ≫ S₃ ≫ rest) ≫ (α_ _ _ _).hom ≫
        F₁ ◁ ((α_ _ _ _).inv ≫ n₂.hom ▷ (S₃ ≫ rest) ≫ (α_ _ _ _).hom ≫
          F₂ ◁ ((α_ _ _ _).inv ≫ n₃.hom ▷ rest ≫ (α_ _ _ _).hom)) := by
  have H' : n'.hom ≫ θ'.inv ▷ y = x ◁ θ.inv ≫ (compNat n₁ (compNat n₂ n₃)).hom := by
    rw [← cancel_epi (x ◁ θ.hom), ← Category.assoc, H, Category.assoc, hom_inv_whiskerRight, Category.comp_id,
      ← Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  refine Eq.trans (b := (α_ _ _ _).inv ≫ (n'.hom ≫ θ'.inv ▷ y) ▷ rest ≫ (α_ _ _ _).hom ≫ (α_ _ _ _).hom ≫
    F₁ ◁ (α_ _ _ _).hom) ?_ ?_
  · bicategory
  · rw [H']
    simp only [compNat_hom]
    bicategory

/-- The unfuse square of a slot step on disjoint factors (side B step 25): a step `θ` on the rest of the word after the fused
event `F ≅ F₁ ⊙ F₂ ⊙ F₃`, then the unfuse, is the unfuse, then `θ` under the three factors (one interchange). -/
theorem fuse_disjoint_rest {X R₁ R₂ R₃ T : C} {F : X ⟶ R₃} {F₁ : X ⟶ R₁} {F₂ : R₁ ⟶ R₂} {F₃ : R₂ ⟶ R₃}
    (g : F₁ ≫ F₂ ≫ F₃ ≅ F) {rest rest' : R₃ ⟶ T} (θ : rest ⟶ rest') :
    F ◁ θ ≫ g.inv ▷ rest' ≫ (α_ _ _ _).hom ≫ F₁ ◁ (α_ _ _ _).hom =
      g.inv ▷ rest ≫ (α_ _ _ _).hom ≫ F₁ ◁ ((α_ _ _ _).hom ≫ F₂ ◁ F₃ ◁ θ) := by
  rw [whisker_exchange_assoc]
  bicategory

end Shapes

end MonoidalBicategory

end Cattrace
