import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageSquares
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Fuse
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseLift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Unnest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.WalkNormal
import Cattrace.Bicategory.Monoidal.BraidingNaturality

/-!
# The stage-square bricks of the right identity, side B (G1): the `Zt` region cores

DRAFT (G1 worker, 2026-10-26). Generic shape lemmas and the two bricks for the grouped-step cores `g1eRBStg16A/B` of
`lem_3_fold_twisting_gamma1_eq_slot_right`, side B (G4's `outRB/`): the conjugated region `c1 ⊙ Zs ⊙ c2` is fused into the
slot `Zt = b ⊙ Z ⊙ b'` by `slotConj` (cell A) and opened by `conjSlotOpen ≪≫ tlComp₁₂ (lowerTriangleOpen)` (cell B).

* `conj_split_paste`, `split_rest_of_inv'`: the B cores (a conj identity then a split identity; `split_rest_of_inv` with the
  carries in their direct orientation); `IsModif.toH_fuse₃`: a three-fold fuse modification read as the hypothesis of
  `fuse₃_stage_rest_inv`.
* `lowerTriangleOpen_split`: the lower twin of `upperTriangleOpen_split` (from `lowerTriangleOpen_slide`).
* `crossPass`: the crossing `⟦y₁ ▷ y₂⟧` passing an event on the rest, in G4's `Word.transport` form;
  `whiskerNatRight_braidNat_id_id_hom`: its middle square is the interchange of the crossing with the event conjugated by the
  unit constraints (`braidNat_id_id_hom`; `whiskerNatRight` and `blockInterchange` as `postNat` of `⊗`).
* `slotConj_isModif`: the fusion `slotConj` is a modification from the three passes (`crossPass`, `slotPast`, `crossPass`) to
  the pass of the fused slot (`slotKappa_kappaInv_isModif` twice, `tensorRightComp_isModif` twice, the `≪⊗≫` glue by
  `bicategory`; the mirror of `slotBoxSinkFuse_isModif`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- A conj identity (the opening `κ₁` of the moving edge against the carry `Cc`) followed by a split identity (the opening
`κ₂` of the opened edge into two against the pasting of the two carries) is the split identity of the composite opening
`κ₁ ≪≫ κ₂`. -/
theorem conj_split_paste {P Q Q' Q'' R R' : C} {F F' : P ⟶ Q} {F₁ : P ⟶ Q'} {F₂ : Q' ⟶ Q} {S'' : Q ⟶ R'} {S : P ⟶ R}
    {Aa Aa' : R ⟶ R'} {A₁ : R ⟶ Q''} {A₂ : Q'' ⟶ R'} {S' : Q' ⟶ Q''}
    {κ₁ : F ≅ F'} {κ₁' : Aa ≅ Aa'} {κ₂ : F' ≅ F₁ ≫ F₂} {κ₂' : Aa' ≅ A₁ ≫ A₂}
    {Cc : F ≫ S'' ≅ S ≫ Aa} {Cc' : F' ≫ S'' ≅ S ≫ Aa'} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂}
    (h₁ : Cc.hom ≫ S ◁ κ₁'.hom = κ₁.hom ▷ S'' ≫ Cc'.hom)
    (h₂ : κ₂.hom ▷ S'' ≫ (squarePaste C₁ C₂).hom = Cc'.hom ≫ S ◁ κ₂'.hom) :
    (κ₁ ≪≫ κ₂).hom ▷ S'' ≫ (squarePaste C₁ C₂).hom = Cc.hom ≫ S ◁ (κ₁' ≪≫ κ₂').hom := by
  rw [Iso.trans_hom, Iso.trans_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc, h₂, ← Category.assoc, ← h₁,
    Category.assoc]

/-- `split_rest_of_inv` with the carries in their direct orientation (the event passes the slot forward; the generated
cells `slotPast`, `srcBottomPast`, `sinkBottomPast` of the right side B). -/
theorem split_rest_of_inv' {X R' R'' P Q Q' T : C} {F : X ⟶ R''} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {S'' : R'' ⟶ Q}
    {S' : R' ⟶ Q'} {S : X ⟶ P} {Aa : P ⟶ Q} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {G : F ≅ F₁ ≫ F₂} {Cc : S ≫ Aa ≅ F ≫ S''}
    {C₂ : S' ≫ A₂ ≅ F₂ ≫ S''} {C₁ : S ≫ A₁ ≅ F₁ ≫ S'} {DD : Aa ≅ A₁ ≫ A₂}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁.symm C₂.symm).hom = Cc.inv ≫ S ◁ DD.hom) (rest : Q ⟶ T) :
    (α_ _ _ _).inv ≫ Cc.hom ▷ rest ≫ (α_ _ _ _).hom ≫ G.hom ▷ (S'' ≫ rest) ≫ (α_ _ _ _).hom =
      S ◁ (DD.hom ▷ rest ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ C₁.hom ▷ (A₂ ≫ rest) ≫ (α_ _ _ _).hom ≫
        F₁ ◁ ((α_ _ _ _).inv ≫ C₂.hom ▷ rest ≫ (α_ _ _ _).hom) :=
  split_rest_of_inv (C := Cc.symm) (C₁ := C₁.symm) (C₂ := C₂.symm) H rest

end Generic

section GenericB

variable {B : Type u} [Bicategory.{w, v} B]

/-- A three-fold fuse modification `h : IsModif (compNat n₁ (compNat n₂ n₃)) n' θ.hom θ'.hom` (the three passes of the factors
against the pass of the fused event, with the fusions `θ`, `θ'`), read as the hypothesis of `fuse₃_stage_rest_inv`: the
unfuse of the exiting event followed by the pasting of the three inverse passes is the inverse fused pass followed by the
unfuse of the entering event (`IsModif.toH`, `squarePaste_eq_compNat_symm`). -/
theorem IsModif.toH_fuse₃ {P Q R S T U V W : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {s₃ : S ⟶ T} {t₁ : P ⟶ U}
    {y₁ : U ⟶ R} {t₂ : U ⟶ V} {y₂ : V ⟶ S} {t₃ : V ⟶ W} {y : W ⟶ T} {s' : Q ⟶ T} {t' : P ⟶ W}
    {n₁ : x ≫ s₁ ≅ t₁ ≫ y₁} {n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y₂} {n₃ : y₂ ≫ s₃ ≅ t₃ ≫ y} {n' : x ≫ s' ≅ t' ≫ y}
    {θ : s₁ ≫ s₂ ≫ s₃ ≅ s'} {θ' : t₁ ≫ t₂ ≫ t₃ ≅ t'}
    (h : IsModif (MonoidalBicategory.compNat n₁ (MonoidalBicategory.compNat n₂ n₃)) n' θ.hom θ'.hom) :
    θ'.inv ▷ y ≫ (MonoidalBicategory.squarePaste n₁.symm (MonoidalBicategory.squarePaste n₂.symm n₃.symm)).hom =
      n'.symm.hom ≫ x ◁ θ.inv := by
  rw [MonoidalBicategory.squarePaste_eq_compNat_symm, MonoidalBicategory.squarePaste_eq_compNat_symm]
  simp only [Iso.symm_symm_eq, Iso.symm_hom]
  exact Cattrace.IsModif.toH h

end GenericB

namespace BraidedMonoidalBicategory

section BraidedCrossSquare

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The middle square of `crossPass`: `b_{(U,U)} ⊗ G` is the interchange of the crossing with `G` conjugated by the unit
constraints (`braidNat_id_id_hom`; `whiskerNatRight` and `blockInterchange` as `postNat` of `⊗`, `whiskerLeft_map₂_eq`,
`map₂_whiskerRight_comp_mapComp_inv`). -/
theorem whiskerNatRight_braidNat_id_id_hom (y₁ y₂ : B) {T T' : B} (G : T ⟶ T') :
    (whiskerNatRight (braidNat (𝟙 y₁) (𝟙 y₂)) G).hom =
      (tensorIdLeft y₁ y₂ G).hom ▷ (braid y₁ y₂ ⊗ₘ 𝟙 T') ≫ (blockInterchange (braid y₁ y₂) G).hom ≫
        (braid y₁ y₂ ⊗ₘ 𝟙 T) ◁ (tensorIdLeft y₂ y₁ G).inv := by
  rw [whiskerNatRight_eq_postNat, blockInterchange_eq_postNat]
  simp only [postNat_hom, tensorIdLeft, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [whiskerLeft_map₂_eq]
  simp only [← Category.assoc]
  rw [Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  refine Prod.ext ?_ ?_
  · simp [braidNat_id_id_hom]
  · simp

end BraidedCrossSquare

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The crossing `⟦y₁ ▷ y₂⟧ = a• ⊙ (b ⊗ U) ⊙ a` with the rest `T` passing an event `G` on the rest, in the form of G4's
`Word.transport G` (the naturality squares of `a•`, `b`, `a` pasted). -/
def crossPass (y₁ y₂ : B) {T T' : B} (G : T ⟶ T') :
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) ≫ (((assocInv y₁ y₂ T') ≫ ((braid y₁ y₂) ⊗ₘ 𝟙 T')) ≫ (assoc y₂ y₁ T')) ≅
      (((assocInv y₁ y₂ T) ≫ ((braid y₁ y₂) ⊗ₘ 𝟙 T)) ≫ (assoc y₂ y₁ T)) ≫ (𝟙 y₂ ⊗ₘ (𝟙 y₁ ⊗ₘ G)) :=
  compNat (compNat (assocInvNat (𝟙 y₁) (𝟙 y₂) G) (whiskerNatRight (braidNat (𝟙 y₁) (𝟙 y₂)) G))
    (assocNat (𝟙 y₂) (𝟙 y₁) G)

/-- **The fusion of the conjugated region is a modification** (stage by stage): along `G : T ⟶ T'` the two instances of
`slotConj Z` satisfy the axiom from the pasting of the three passes `crossPass y₁ y₂ G`, `slotPast Z G`, `crossPass y₂ y₁ G` to
the pass `slotPast (b ⊙ Z ⊙ b') G` of the fused slot. The stages: `slotKappa_kappaInv_isModif` twice (the two cancellations
`a ⊙ a•`), `tensorRightComp_isModif` twice (the fusion `tensorRightComp₃`); the `≪⊗≫` glue is structural (`bicategory`). The
mirror of `slotBoxSinkFuse_isModif`. -/
theorem slotConj_isModif {y₁ y₂ : B} (Z : y₂ ⊗ y₁ ⟶ y₂ ⊗ y₁) {T T' : B} (G : T ⟶ T') :
    IsModif (compNat (crossPass y₁ y₂ G) (compNat (slotPast Z G) (crossPass y₂ y₁ G)))
      (slotPast (braid y₁ y₂ ≫ Z ≫ braid y₂ y₁) G) (slotConj Z T').hom (slotConj Z T).hom := by
  rw [slotPast_eq_compNat, slotPast_eq_compNat]
  unfold crossPass slotConj
  have h₁ := ((slotKappa_kappaInv_isModif y₂ y₁ G).whiskerRight
    (compNat (blockInterchange Z G) (compNat (compNat (slotKappa y₂ y₁ G) (slotKappaInv y₂ y₁ G))
      (compNat (blockInterchange (braid y₂ y₁) G) (slotKappa y₁ y₂ G))))).whiskerLeft
    (compNat (slotKappaInv y₁ y₂ G) (blockInterchange (braid y₁ y₂) G))
  have h₂ := ((slotKappa_kappaInv_isModif y₂ y₁ G).whiskerRight
    (compNat (blockInterchange (braid y₂ y₁) G) (slotKappa y₁ y₂ G))).whiskerLeft
    (compNat (slotKappaInv y₁ y₂ G) (compNat (blockInterchange (braid y₁ y₂) G) (blockInterchange Z G)))
  have h₃ := ((IsModif.trans (A := whiskerLeftIso (braid y₁ y₂ ⊗ₘ 𝟙 T') (tensorRightComp Z (braid y₂ y₁) T'))
    (A' := whiskerLeftIso (braid y₁ y₂ ⊗ₘ 𝟙 T) (tensorRightComp Z (braid y₂ y₁) T))
    (B := tensorRightComp (braid y₁ y₂) (Z ≫ braid y₂ y₁) T') (B' := tensorRightComp (braid y₁ y₂) (Z ≫ braid y₂ y₁) T)
    ((tensorRightComp_isModif Z (braid y₂ y₁) G).whiskerLeft (blockInterchange (braid y₁ y₂) G))
    (tensorRightComp_isModif (braid y₁ y₂) (Z ≫ braid y₂ y₁) G)).whiskerRight (slotKappa y₁ y₂ G)).whiskerLeft
    (slotKappaInv y₁ y₂ G)
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp h₁ ?_
    (IsModif.bicategoricalIsoComp h₂ ?_ (IsModif.bicategoricalIsoComp h₃ ?_ (IsModif.id _))))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat_hom, slotKappa, slotKappaInv, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerRightIso_hom, whiskerLeftIso_hom, whiskerNatRight_braidNat_id_id_hom,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

end BraidedMonoidalBicategory

namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- **The opened lower triangle against an event, split form** (the lower twin of `upperTriangleOpen_split`):
`lowerTriangleOpen_slide` as the split identity — the opening `lowerTriangleOpen d R₁` whiskered by `U_A ⊗ G` followed by the
pasting of the two inverse moves (`C_5` past `G`, `E_6` past `G` under `U_A`) is the interchange backwards followed by the
opening at `R₂`. -/
theorem lowerTriangleOpen_split (d : TwoDualizableData A) {R₁ R₂ : B} (G : R₁ ⟶ R₂) :
    (d.lowerTriangleOpen R₁).hom ▷ (𝟙 A ⊗ₘ G) ≫
        (squarePaste (srcBottomPast d.coev (𝟙 A ⊗ₘ G)).symm (tlComp₂₂ A (sinkBottomPast d.ev G)).symm).hom =
      (blockInterchange d.T G).symm.hom ≫ (𝟙 A ⊗ₘ G) ◁ (d.lowerTriangleOpen R₂).hom := by
  simp only [squarePaste_hom, Iso.symm_hom]
  exact d.lowerTriangleOpen_slide G

end TwoDualizableData

end Cattrace
