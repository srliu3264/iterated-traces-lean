import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageSquares
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcAcross

/-! # The naturality of the source brick in its rest (part `SlotUnitForms.BrickNat`, v2)

The source brick `srcAcrossBare S Z W T` (the generic form of G4's `srcAcrossWBare`: the source `S` inserted at the bottom
of the rest `T` under `U_Z ⊗ (U_W ⊗ −)`, re-nested onto the bundle and carried across the crossing `⟦Z ▷ W⟧` on its three
letters, then regrouped to `U_W ⊗ srcAt S (Z ⊗ T)`) is a modification in `T`: against a box `t` on the rest, the brick and
the box squares of its two crossing words commute up to the carries of the source past the box. The walk blocks of
steps 20, 21 (`g1eBSq20Blk37`, …) are this hexagon lifted and read by `blockSquare_hom_of_squarePaste`.

* `Cattrace` (any bicategory): `conj_refl_letters'`, `blockSquare_hom_of_squarePaste`; v2: `compNat_idNat_left_conj`,
  `compNat_idNat_right_conj` (the trivial square of the box before/after a letter square, the unit letter removed),
  `compNat_eq_alpha` (`compNat` unfolded, to fold the pastings of `squarePaste_hcomp_conj`).
* `Cattrace.MonoidalBicategory`: `middleTwoUnitorRev'_isModif`, `whiskerNatRight_blockInterchange_id_conj₂`,
  `assocNat_mid_rest_isModif`, `srcRegroupR_isModif_rest` (the right-insertion regrouping is a modification in the rest);
  `srcSwapR`, `srcRegroupR_hex_src_eq`, `srcRegroupRInv_isModif_rest`, `srcRegroupR_hex'`, `srcRegroupRInv_hex'` (the
  twins of `srcSwap`, `srcRegroup_hex_src_eq`, `srcRegroupInv_isModif`, `srcRegroup_hex'`, `srcRegroup_hex_inv'`);
  `whiskerNatLeft_id_symm`, `nestedInterchangeR_srcSwapR_eq`; `srcRegroupRInv_lift_hex`, `srcRegroupR_lift_hex` (the
  hexagons of the brick's two end cells, lifted to their place in the brick).
* `Cattrace.BraidedMonoidalBicategory`: `crossL`, `crossLNat`, `crossUnit`, `srcBigCross`, `srcBigCrossNat` (the crossing
  words of the brick and their box squares as the generated words write them), `srcAcrossBare`, `crossLNat_unit_conj`,
  `srcAcrossBare_symm_eq`, `srcAcrossBare_hex` (the brick's hexagon).
* v2, `Cattrace.MonoidalBicategory`: `nestedInterchangeR_unit_conj` (`nestedInterchangeR_srcSwapR_eq` for any swap on the
  bundle), `srcRegroupR_liftW_hex` (the regrouping `srcRegroupR` under a strand `W₁`, as a letter hexagon);
  `Cattrace.BraidedMonoidalBicategory`: `crossLW`, `crossLWNat`, `srcBigCrossW`, `srcBigCrossWNat` (the five- and
  seven-letter words of G4's `srcAcrossWR` and their box squares), `srcAcrossWRg1`, `srcAcrossWRg7`, `srcAcrossWRg`
  (G4's `srcAcrossWR1`, `srcAcrossWR7`, `srcAcrossWR` with `S := d.evDual`, by rfl), `srcAcrossWRg1_inner_eq`,
  `srcRegroupRInv_assocInv_hex`, `srcAcrossWRg7_eq`, `assoc_srcRegroupR_hex` (the hexagons of the WR brick's end cells),
  `srcAcrossWRg_hex` (the WR brick's hexagon; block `g1eBSq21Blk37`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- Conjugating a square by identity letters changes nothing. -/
theorem conj_refl_letters' {X X' Y Y' : C} {a : X ⟶ X'} {w : X' ⟶ Y'} {v : X ⟶ Y} {b : Y ⟶ Y'} (ξ : a ≫ w ≅ v ≫ b) :
    whiskerLeftIso a (Iso.refl w).symm ≪≫ ξ ≪≫ whiskerRightIso (Iso.refl v) b = ξ := by
  ext
  simp

/-- `MonoidalBicategory.blockSquare_of_squarePaste` with its conclusion written as the generated walk blocks write it
after `Iso.trans_hom`, `whiskerRightIso_hom`, `Iso.symm_hom`, `Category.assoc`. -/
theorem blockSquare_hom_of_squarePaste {P P₁ P₂ P₃ Q Q₁ Q₂ Q₃ S : C} {X : P ⟶ Q} {Y₀ : P ⟶ P₁} {Y : Q ⟶ Q₁}
    {X₁ : P₁ ⟶ Q₁} {E : Q₁ ⟶ Q₂} {E₀ : P₁ ⟶ P₂} {X₁' : P₂ ⟶ Q₂} {E₀' : P ⟶ P₃} {Y₀' : P₃ ⟶ P₂} {E' : Q ⟶ Q₃}
    {Y' : Q₃ ⟶ Q₂} {X' : P₃ ⟶ Q₃}
    (τ : Y₀ ≫ X₁ ≅ X ≫ Y) (τ' : Y₀' ≫ X₁' ≅ X' ≫ Y') (br : X ≫ E' ≅ E₀' ≫ X') (br₁ : X₁ ≫ E ≅ E₀ ≫ X₁')
    (J₁ : Y₀ ≫ E₀ ≅ E₀' ≫ Y₀') (J₂ : Y ≫ E ≅ E' ≫ Y')
    (h : whiskerRightIso J₁ X₁' ≪≫ MonoidalBicategory.squarePaste br.symm τ' =
      MonoidalBicategory.squarePaste τ br₁.symm ≪≫ whiskerLeftIso X J₂)
    (r : Q₂ ⟶ S) :
    (α_ X Y (E ≫ r)).inv ≫ τ.inv ▷ (E ≫ r) ≫ (α_ Y₀ X₁ (E ≫ r)).hom ≫
        Y₀ ◁ ((α_ X₁ E r).inv ≫ br₁.hom ▷ r ≫ (α_ E₀ X₁' r).hom) ≫
        (α_ Y₀ E₀ (X₁' ≫ r)).inv ≫ J₁.hom ▷ (X₁' ≫ r) ≫ (α_ E₀' Y₀' (X₁' ≫ r)).hom =
      X ◁ ((α_ Y E r).inv ≫ J₂.hom ▷ r ≫ (α_ E' Y' r).hom) ≫
        (α_ X E' (Y' ≫ r)).inv ≫ br.hom ▷ (Y' ≫ r) ≫ (α_ E₀' X' (Y' ≫ r)).hom ≫
        E₀' ◁ ((α_ X' Y' r).inv ≫ τ'.inv ▷ r ≫ (α_ Y₀' X₁' r).hom) := by
  simpa only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] using
    MonoidalBicategory.blockSquare_of_squarePaste τ τ' br br₁ J₁ J₂ h r

/-- The trivial square of the box before a letter square, the unit letter `U ⊙ ℓ` removed by `λ`. -/
theorem compNat_idNat_left_conj {P Q R S : C} {x : P ⟶ Q} {ℓ : Q ⟶ R} {ℓ' : P ⟶ S} {y : S ⟶ R}
    (τ : x ≫ ℓ ≅ ℓ' ≫ y) :
    whiskerLeftIso x (λ_ ℓ).symm ≪≫ MonoidalBicategory.compNat (idNat x) τ ≪≫ whiskerRightIso (λ_ ℓ') y = τ := by
  ext
  simp only [MonoidalBicategory.compNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc]
  bicategory

/-- The trivial square of the box after a letter square, the unit letter `ℓ ⊙ U` removed by `ρ`. -/
theorem compNat_idNat_right_conj {P Q R S : C} {x : P ⟶ Q} {ℓ : Q ⟶ R} {ℓ' : P ⟶ S} {y : S ⟶ R}
    (τ : x ≫ ℓ ≅ ℓ' ≫ y) :
    whiskerLeftIso x (ρ_ ℓ).symm ≪≫ MonoidalBicategory.compNat τ (idNat y) ≪≫ whiskerRightIso (ρ_ ℓ') y = τ := by
  ext
  simp only [MonoidalBicategory.compNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc]
  bicategory

/-- `compNat` unfolded: the pasting of two squares as `squarePaste_hcomp_conj` writes it. -/
theorem compNat_eq_alpha {P Q R S T U : C} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    MonoidalBicategory.compNat n₁ n₂ =
      (α_ x s₁ s₂).symm ≪≫ whiskerRightIso n₁ s₂ ≪≫ α_ t₁ y₁ s₂ ≪≫ whiskerLeftIso t₁ n₂ ≪≫ (α_ t₁ t₂ y).symm :=
  rfl

end Generic

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `middleTwoUnitorRev' X : U_X ⊗ L•_Y ≅ (R•_X ⊗ U_Y) ⊙ a_{X,I,Y}` is a modification in `Y`: along `G : R ⟶ R'`, from the
square of `U_X ⊗ L•` (`whiskerNatLeft (𝟙 X) (lunitInvNaturality G)`) to the pasting of `blockInterchange (runitInv X) G`
with `κ_{X,I}` (`slotKappa`). The mate `varSrcLast` of `middleTwoUnitorRev_isModif` along the counit of `a`
(`assocCounit_isModif` in the `slotKappaInv`/`slotKappa` form). -/
theorem middleTwoUnitorRev'_isModif (X : B) {R R' : B} (G : R ⟶ R') :
    IsModif (whiskerNatLeft (𝟙 X) (lunitInvNaturality G))
      (compNat (blockInterchange (runitInv X) G) (slotKappa X (unitObj B) G))
      (middleTwoUnitorRev' X R').hom (middleTwoUnitorRev' X R).hom := by
  have hc := assocCounit_isModif (𝟙 X) (𝟙 (unitObj B)) G
  rw [← slotKappaInv_kappa] at hc
  unfold middleTwoUnitorRev'
  exact IsModif.varSrcLast hc.symm (middleTwoUnitorRev_isModif X G).symm

/-- The unit-strand conjugation of the square `(U_W ⊗ (λ_S ; ρ_S⁻¹)) ⊗ (ρ_t ; λ_t⁻¹)` of `⊗` (the pair `(U_W ⊗ S, t)` in the
source of the associator) is the block interchange of `U_W ⊗ S` with `t` (the second-slot twin of
`whiskerNatRight_blockInterchange_id_conj`). -/
theorem whiskerNatRight_blockInterchange_id_conj₂ (W : B) {Y Z : B} (S : Y ⟶ Z) {T T' : B} (t : T ⟶ T') :
    postNat (tensorFun B) (Iso.prod (postNat (tensorFun B)
          (Iso.prod (ρ_ (𝟙 W) ≪≫ (λ_ (𝟙 W)).symm) (λ_ S ≪≫ (ρ_ S).symm) :
            (𝟙 W ×ₘ 𝟙 Y) ≫ (𝟙 W ×ₘ S) ≅ (𝟙 W ×ₘ S) ≫ (𝟙 W ×ₘ 𝟙 Z))) (ρ_ t ≪≫ (λ_ t).symm) :
          ((𝟙 W ⊗ₘ 𝟙 Y) ×ₘ t) ≫ ((𝟙 W ⊗ₘ S) ×ₘ 𝟙 T') ≅ ((𝟙 W ⊗ₘ S) ×ₘ 𝟙 T) ≫ ((𝟙 W ⊗ₘ 𝟙 Z) ×ₘ t)) ≪≫
        whiskerLeftIso ((𝟙 W ⊗ₘ S) ⊗ₘ 𝟙 T) (tensorIdLeft W Z t) =
      whiskerRightIso (tensorIdLeft W Y t) ((𝟙 W ⊗ₘ S) ⊗ₘ 𝟙 T') ≪≫ blockInterchange (𝟙 W ⊗ₘ S) t := by
  have e1 : (postNat (tensorFun B) (Iso.prod (ρ_ (𝟙 W) ≪≫ (λ_ (𝟙 W)).symm) (λ_ S ≪≫ (ρ_ S).symm) :
        (𝟙 W ×ₘ 𝟙 Y) ≫ (𝟙 W ×ₘ S) ≅ (𝟙 W ×ₘ S) ≫ (𝟙 W ×ₘ 𝟙 Z))) =
      unitSwapIso (tensorIdIso W Y) (tensorIdIso W Z) (𝟙 W ⊗ₘ S) := by
    rw [← blockInterchange_id_left_symm, blockInterchange_eq_postNat, postNat_symm']
    congr 1
  rw [e1, blockInterchange_eq_postNat (𝟙 W ⊗ₘ S) t]
  unfold tensorIdLeft
  rw [postNat_whiskerLeft, postNat_whiskerRight]
  congr 1
  ext
  all_goals
    simp only [Iso.trans_hom, Iso.prod_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.refl_hom,
      unitSwapIso_hom, tensorIdIso]
    simp [← Bicategory.whiskerLeft_comp]

/-- **The square `a_{(U_W, S, U_T)}` of `a` is natural in the rest**: along `t : T ⟶ T'` its instances satisfy the
modification axiom from the pasting of `blockInterchange (U_W ⊗ S) t` with `κ_{W,Z}` to the pasting of `κ_{W,I}` with
`U_W ⊗ blockInterchange S t` (`IsModif.interchange` of `a` at the unit swaps, the unit constraints `tensorIdLeft`
moved by `whiskerNatRight_blockInterchange_id_conj₂`). -/
theorem assocNat_mid_rest_isModif (W : B) {Y Z : B} (S : Y ⟶ Z) {T T' : B} (t : T ⟶ T') :
    IsModif (compNat (blockInterchange (𝟙 W ⊗ₘ S) t) (slotKappa W Z t))
      (compNat (slotKappa W Y t) (whiskerNatLeft (𝟙 W) (blockInterchange S t)))
      (assocNat (𝟙 W) S (𝟙 T')).hom (assocNat (𝟙 W) S (𝟙 T)).hom := by
  have h := IsModif.interchange (assocEquiv B).hom
    (Iso.prod (ρ_ (𝟙 W) ≪≫ (λ_ (𝟙 W)).symm) (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (ρ_ t ≪≫ (λ_ t).symm)) :
      (𝟙 W ×ₘ (𝟙 Y ×ₘ t)) ≫ (𝟙 W ×ₘ (S ×ₘ 𝟙 T')) ≅ (𝟙 W ×ₘ (S ×ₘ 𝟙 T)) ≫ (𝟙 W ×ₘ (𝟙 Z ×ₘ t)))
  rw [postNat_assocSource, postNat_assocTarget] at h
  have h' : IsModif
      (compNat (postNat (tensorFun B) (Iso.prod (postNat (tensorFun B)
          (Iso.prod (ρ_ (𝟙 W) ≪≫ (λ_ (𝟙 W)).symm) (λ_ S ≪≫ (ρ_ S).symm) :
            (𝟙 W ×ₘ 𝟙 Y) ≫ (𝟙 W ×ₘ S) ≅ (𝟙 W ×ₘ S) ≫ (𝟙 W ×ₘ 𝟙 Z))) (ρ_ t ≪≫ (λ_ t).symm) :
          ((𝟙 W ⊗ₘ 𝟙 Y) ×ₘ t) ≫ ((𝟙 W ⊗ₘ S) ×ₘ 𝟙 T') ≅ ((𝟙 W ⊗ₘ S) ×ₘ 𝟙 T) ≫ ((𝟙 W ⊗ₘ 𝟙 Z) ×ₘ t)))
        (assocNat (𝟙 W) (𝟙 Z) t))
      (compNat (assocNat (𝟙 W) (𝟙 Y) t) (whiskerNatLeft (𝟙 W) (blockInterchange S t)))
      (assocNat (𝟙 W) S (𝟙 T')).hom (assocNat (𝟙 W) S (𝟙 T)).hom := by
    rw [blockInterchange_eq_postNat, whiskerNatLeft_eq_postNat]
    exact h
  have h2 := h'.preWhisker (tensorIdLeft W Y t).symm
  rw [compNat_whiskerRight, compNat_whiskerRight] at h2
  have e : whiskerRightIso (tensorIdLeft W Y t).symm ((𝟙 W ⊗ₘ S) ⊗ₘ 𝟙 T') ≪≫
      postNat (tensorFun B) (Iso.prod (postNat (tensorFun B)
          (Iso.prod (ρ_ (𝟙 W) ≪≫ (λ_ (𝟙 W)).symm) (λ_ S ≪≫ (ρ_ S).symm) :
            (𝟙 W ×ₘ 𝟙 Y) ≫ (𝟙 W ×ₘ S) ≅ (𝟙 W ×ₘ S) ≫ (𝟙 W ×ₘ 𝟙 Z))) (ρ_ t ≪≫ (λ_ t).symm) :
          ((𝟙 W ⊗ₘ 𝟙 Y) ×ₘ t) ≫ ((𝟙 W ⊗ₘ S) ×ₘ 𝟙 T') ≅ ((𝟙 W ⊗ₘ S) ×ₘ 𝟙 T) ≫ ((𝟙 W ⊗ₘ 𝟙 Z) ×ₘ t)) =
        blockInterchange (𝟙 W ⊗ₘ S) t ≪≫ whiskerLeftIso ((𝟙 W ⊗ₘ S) ⊗ₘ 𝟙 T) (tensorIdLeft W Z t).symm := by
    have hc := congrArg Iso.hom (whiskerNatRight_blockInterchange_id_conj₂ W S t)
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at hc
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
    rw [← cancel_mono (((𝟙 W ⊗ₘ S) ⊗ₘ 𝟙 T) ◁ (tensorIdLeft W Z t).hom)]
    simp only [Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
      Category.comp_id]
    rw [hc, inv_hom_whiskerRight_assoc]
  rw [e, compNat_conj_middle] at h2
  exact h2

/-- **The right-insertion regrouping is a modification in the rest** (the twin of `srcRegroup_isModif_rest`): along
`t : T ⟶ T'`, the instances `srcRegroupR S W T`, `srcRegroupR S W T'` satisfy the modification axiom from the carry
`U_W ⊗ srcBottomPast S t` to the pasting of `blockInterchange (R•_W ⊙ (U_W ⊗ S)) t` (the right insertion passed by the
event) with the two squares `κ_{W,z₁⊗z₂}`, `U_W ⊗ κ_{z₁,z₂}` of the re-nesting. Factor by factor: the tensorator
(`tensorLeftComp₃_isModif`), `μ` for the inverses (`middleTwoUnitorRev'_isModif`), `a` (`assocNat_mid_rest_isModif`),
the tensorator (`tensorRightComp_isModif`). -/
theorem srcRegroupR_isModif_rest {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (W : B) {T T' : B} (t : T ⟶ T') :
    IsModif (whiskerNatLeft (𝟙 W) (srcBottomPast S t))
      (compNat (blockInterchange (runitInv W ≫ (𝟙 W ⊗ₘ S)) t)
        (compNat (slotKappa W (z₁ ⊗ z₂) t) (whiskerNatLeft (𝟙 W) (slotKappa z₁ z₂ t))))
      (srcRegroupR S W T').hom (srcRegroupR S W T).hom := by
  rw [srcBottomPast_eq_compNat]
  unfold srcRegroupR
  refine IsModif.bicategoricalIsoComp
    (IsModif.symm (tensorLeftComp₃_isModif W (lunitInvNaturality t) (blockInterchange S t) (slotKappa z₁ z₂ t))) ?_
    (IsModif.bicategoricalIsoComp
    ((middleTwoUnitorRev'_isModif W t).whiskerRight
      (compNat (whiskerNatLeft (𝟙 W) (blockInterchange S t)) (whiskerNatLeft (𝟙 W) (slotKappa z₁ z₂ t)))) ?_
    (IsModif.bicategoricalIsoComp
    (IsModif.whiskerLeft (blockInterchange (runitInv W) t)
      ((assocNat_mid_rest_isModif W S t).symm.whiskerRight (whiskerNatLeft (𝟙 W) (slotKappa z₁ z₂ t)))) ?_
    ((tensorRightComp_isModif (runitInv W) (𝟙 W ⊗ₘ S) t).whiskerRight
      (compNat (slotKappa W (z₁ ⊗ z₂) t) (whiskerNatLeft (𝟙 W) (slotKappa z₁ z₂ t))))))
  all_goals
    unfold IsModif
    simp only [compNat_hom]
    bicategory

/-! ### The right-insertion regrouping in the generated direction: its hexagons against a rest event -/

/-- The swap of the right-inserted source `R•_W ⊙ (U_W ⊗ S)` with its idle companions `U_W ⊗ (U_{z₁} ⊗ U_{z₂})`
(the twin of `srcSwap`). -/
def srcSwapR {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (W : B) :
    srcAtR S W ≫ (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ≅ 𝟙 W ≫ srcAtR S W :=
  whiskerLeftIso (srcAtR S W) (tlWhisk W ((tensorFun B).mapId (z₁, z₂)) ≪≫ (tensorFun B).mapId (W, z₁ ⊗ z₂)) ≪≫
    ρ_ (srcAtR S W) ≪≫ (λ_ (srcAtR S W)).symm

/-- The swap `srcSwapR S W × (U ⊙ t ≅ t ⊙ U)` carried through `⊗`, inverted: `blockInterchange (srcAtR S W) t` with
its output event rewritten from `U_{W⊗(z₁⊗z₂)}` to `U ⊗ (U ⊗ U)` (the twin of `srcRegroup_hex_src_eq`). -/
theorem srcRegroupR_hex_src_eq {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (W : B) {T T' : B} (t : T ⟶ T') :
    (postNat (tensorFun B) (Iso.prod (srcSwapR S W) (λ_ t ≪≫ (ρ_ t).symm) :
        (srcAtR S W ×ₘ 𝟙 T) ≫ ((𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ×ₘ t) ≅ (𝟙 W ×ₘ t) ≫ (srcAtR S W ×ₘ 𝟙 T'))).symm =
      blockInterchange (srcAtR S W) t ≪≫ whiskerLeftIso (srcAtR S W ⊗ₘ 𝟙 T) ((tensorFun B).map₂Iso (Iso.prod
        (tlWhisk W ((tensorFun B).mapId (z₁, z₂)) ≪≫ (tensorFun B).mapId (W, z₁ ⊗ z₂)).symm (Iso.refl t))) := by
  rw [postNat_symm, blockInterchange_eq_postNat, postNat_whiskerLeft]
  congr 1
  ext
  all_goals
    simp only [Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.prod_inv, Iso.trans_hom, Iso.prod_hom,
      whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.refl_hom, srcSwapR, Category.assoc]
    simp

/-- **The right-insertion regrouping in the generated direction is a modification in the rest** (the twin of
`srcRegroupInv_isModif`): along `t : T ⟶ T'`, the letters `srcRegroupRInv S W T`, `srcRegroupRInv S W T'` satisfy the
modification axiom from the swap `(srcSwapR S W × (U ⊙ t ≅ t ⊙ U))⁻¹` (the square of `srcAtR S W ⊗ U`) to the pasting
of the carry `U_W ⊗ srcBottomPast S t` with the squares of `Φ•` (the right unitor, the counit `srcNestCounit_isModif`,
the associator, `srcRegroupR_isModif_rest`). -/
theorem srcRegroupRInv_isModif_rest {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (W : B) {T T' : B} (t : T ⟶ T') :
    IsModif
      (postNat (tensorFun B) (Iso.prod (srcSwapR S W) (λ_ t ≪≫ (ρ_ t).symm) :
        (srcAtR S W ×ₘ 𝟙 T) ≫ ((𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ×ₘ t) ≅ (𝟙 W ×ₘ t) ≫ (srcAtR S W ×ₘ 𝟙 T'))).symm
      (compNat (whiskerNatLeft (𝟙 W) (srcBottomPast S t))
        (compNat (whiskerNatLeft (𝟙 W) (assocInvNat (𝟙 z₁) (𝟙 z₂) t)) (assocInvNat (𝟙 W) (𝟙 z₁ ⊗ₘ 𝟙 z₂) t)))
      (srcRegroupRInv S W T').hom (srcRegroupRInv S W T).hom := by
  have hReg := srcRegroupR_isModif_rest S W t
  rw [← nestNat_conj, ← compNat_conj_middle, ← srcRegroupR_hex_src_eq] at hReg
  exact (IsModif.rightUnitor_inv _).comp
    (((srcNestCounit_isModif W z₁ z₂ t).symm.whiskerLeft _).comp
    ((IsModif.associator_inv _ _ _).comp (hReg.symm.whiskerRight _)))

/-- **The hexagon of the right-insertion regrouping against a rest event** (the twin of `srcRegroup_hex'`): the
regrouped source `srcAtR S W ⊗ U_T` and the event `t` on the rest pass the re-nesting `Φ` (grown word; nothing in the
ungrown word) in either order, up to the carry `U_W ⊗ srcBottomPast S t` before and the swap
`srcSwapR S W × (U ⊙ t ≅ t ⊙ U)` after. -/
theorem srcRegroupR_hex' {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (W : B) {T T' : B} (t : T ⟶ T') :
    whiskerRightIso (postNat (tensorFun B) (Iso.prod (srcSwapR S W) (λ_ t ≪≫ (ρ_ t).symm) :
          (srcAtR S W ×ₘ 𝟙 T) ≫ ((𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ×ₘ t) ≅ (𝟙 W ×ₘ t) ≫ (srcAtR S W ×ₘ 𝟙 T'))).symm
        (srcNest W z₁ z₂ T') ≪≫
        squarePaste ((srcRegroupR S W T).symm ≪≫ (λ_ _).symm)
          (compNat (assocNat (𝟙 W) (𝟙 z₁ ⊗ₘ 𝟙 z₂) t) (whiskerNatLeft (𝟙 W) (assocNat (𝟙 z₁) (𝟙 z₂) t))) =
      squarePaste (idNat (𝟙 W ⊗ₘ t)) ((srcRegroupR S W T').symm ≪≫ (λ_ _).symm) ≪≫
        whiskerLeftIso (𝟙 (W ⊗ T)) (whiskerNatLeft (𝟙 W) (srcBottomPast S t)) := by
  have h := srcRegroupR_isModif_rest S W t
  rw [← nestNat_conj, ← compNat_conj_middle, ← srcRegroupR_hex_src_eq] at h
  exact IsModif.letter_hex' (srcRegroupR S W T) (srcRegroupR S W T') h

/-- **The hexagon of `srcRegroupRInv` against a rest event** (the twin of `srcRegroup_hex_inv'`): across the
re-nesting `Φ•` the source `U_W ⊗ srcAt S T` regroups onto `W` and the event `t` passes by the naturality of `a•`
twice; the two orders agree up to the carry `U_W ⊗ srcBottomPast S t` before and the swap
`srcSwapR S W × (U ⊙ t ≅ t ⊙ U)` after. -/
theorem srcRegroupRInv_hex' {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (W : B) {T T' : B} (t : T ⟶ T') :
    whiskerRightIso (whiskerNatLeft (𝟙 W) (srcBottomPast S t)) (srcNestInv W z₁ z₂ T') ≪≫
        squarePaste ((srcRegroupRInv S W T).symm ≪≫ (λ_ _).symm)
          (compNat (whiskerNatLeft (𝟙 W) (assocInvNat (𝟙 z₁) (𝟙 z₂) t)) (assocInvNat (𝟙 W) (𝟙 z₁ ⊗ₘ 𝟙 z₂) t)) =
      squarePaste (idNat (𝟙 W ⊗ₘ t)) ((srcRegroupRInv S W T').symm ≪≫ (λ_ _).symm) ≪≫
        whiskerLeftIso (𝟙 (W ⊗ T))
          (postNat (tensorFun B) (Iso.prod (srcSwapR S W) (λ_ t ≪≫ (ρ_ t).symm) :
            (srcAtR S W ×ₘ 𝟙 T) ≫ ((𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ×ₘ t) ≅ (𝟙 W ×ₘ t) ≫ (srcAtR S W ×ₘ 𝟙 T'))).symm :=
  IsModif.letter_hex' (N₁ := (whiskerNatLeft (𝟙 W) (srcBottomPast S t)).symm) (srcRegroupRInv S W T)
    (srcRegroupRInv S W T') (srcRegroupRInv_isModif_rest S W t)

/-! ### Unit constraints for the lifted end cells -/

/-- The strand-wise interchange of the right-inserted source on `W` with a rest event `t` on `Z ⊗ T` (the junction
cell of the crossing letters, `nestedInterchangeR`) is the swap `srcSwapR S W × (U ⊙ (U_Z ⊗ t) ≅ (U_Z ⊗ t) ⊙ U)` carried
through `⊗`, conjugated by the unit constraint `tensorIdRight` on the idle rest. -/
theorem nestedInterchangeR_srcSwapR_eq {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (W Z : B) {T T' : B} (t : T ⟶ T') :
    nestedInterchangeR (srcSwapR S W) (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm) (λ_ t ≪≫ (ρ_ t).symm) =
      whiskerRightIso (tensorIdRight (srcAtR S W) Z T) ((𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ⊗ₘ (𝟙 Z ⊗ₘ t)) ≪≫
        postNat (tensorFun B) (Iso.prod (srcSwapR S W) (λ_ (𝟙 Z ⊗ₘ t) ≪≫ (ρ_ (𝟙 Z ⊗ₘ t)).symm) :
          (srcAtR S W ×ₘ 𝟙 (Z ⊗ T)) ≫ ((𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ×ₘ (𝟙 Z ⊗ₘ t)) ≅
            (𝟙 W ×ₘ (𝟙 Z ⊗ₘ t)) ≫ (srcAtR S W ×ₘ 𝟙 (Z ⊗ T'))) ≪≫
        whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ t)) (tensorIdRight (srcAtR S W) Z T').symm := by
  have e : (postNat (tensorFun B) (Iso.prod (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm) (λ_ t ≪≫ (ρ_ t).symm) :
        (𝟙 Z ×ₘ 𝟙 T) ≫ (𝟙 Z ×ₘ t) ≅ (𝟙 Z ×ₘ t) ≫ (𝟙 Z ×ₘ 𝟙 T'))) =
      unitSwapIso (tensorIdIso Z T) (tensorIdIso Z T') (𝟙 Z ⊗ₘ t) := by
    rw [← blockInterchange_id_left_symm, blockInterchange_eq_postNat, postNat_symm']
    congr 1
  unfold nestedInterchangeR
  rw [e]
  have e2 : (tensorIdRight (srcAtR S W) Z T').symm =
      (tensorFun B).map₂Iso ((Iso.prod (Iso.refl (srcAtR S W)) ((tensorFun B).mapId (Z, T')) :
        (srcAtR S W ×ₘ (𝟙 Z ⊗ₘ 𝟙 T')) ≅ (srcAtR S W ×ₘ 𝟙 (Z ⊗ T'))).symm) := Iso.ext rfl
  rw [e2, ← Iso.trans_assoc]
  unfold tensorIdRight
  rw [postNat_whiskerRight, postNat_whiskerLeft]
  congr 1
  ext
  all_goals
    simp only [Iso.trans_hom, Iso.prod_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.refl_hom,
      unitSwapIso_hom, tensorIdIso, Iso.prod_inv]
    simp

/-- `U_X ⊗ −` on the inverse of a square is the inverse of `U_X ⊗ −` on the square (the two unit swaps of `U_X` agree,
`unitors_equal`). -/
theorem whiskerNatLeft_id_symm (X : B) {Y Y' Z Z' : B} {x : Y ⟶ Y'} {s' : Y' ⟶ Z'} {s : Y ⟶ Z} {y : Z ⟶ Z'}
    (n : x ≫ s' ≅ s ≫ y) : whiskerNatLeft (𝟙 X) n.symm = (whiskerNatLeft (𝟙 X) n).symm := by
  ext
  simp only [whiskerNatLeft, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc, unitors_equal, unitors_inv_equal]

/-! ### The hexagons of the two end cells of the source brick, lifted to their place in the brick -/

/-- **The hexagon of the brick's first end cell** `tlComp₂₁ Z (srcRegroupRInv S W T).symm` (the source inserted under
`U_Z ⊗ (U_W ⊗ −)` and re-nested onto the bundle) against a rest event `t`: the lift of `srcRegroupRInv_isModif_rest`
by `U_Z ⊗ −` (`IsModif.map₂`, the tensorator `tensorLeftComp_isModif`), read as a letter hexagon
(`IsModif.letter_hex'`); the junction cell is the strand-wise interchange `nestedInterchangeR`. -/
theorem srcRegroupRInv_lift_hex {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z W : B) {T T' : B} (t : T ⟶ T') :
    whiskerRightIso (tlComp₂₂ Z (tlComp₂₂ W (srcBottomPast S t))) (𝟙 Z ⊗ₘ srcNestInv W z₁ z₂ T') ≪≫
        squarePaste (tlComp₂₁ Z (srcRegroupRInv S W T).symm ≪≫ (λ_ _).symm)
          (whiskerNatLeft (𝟙 Z) (compNat (whiskerNatLeft (𝟙 W) (assocInvNat (𝟙 z₁) (𝟙 z₂) t))
            (assocInvNat (𝟙 W) (𝟙 z₁ ⊗ₘ 𝟙 z₂) t))) =
      squarePaste (idNat (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ t))) (tlComp₂₁ Z (srcRegroupRInv S W T').symm ≪≫ (λ_ _).symm) ≪≫
        whiskerLeftIso (𝟙 (Z ⊗ (W ⊗ T)))
          (whiskerNatLeft (𝟙 Z) (postNat (tensorFun B) (Iso.prod (srcSwapR S W) (λ_ t ≪≫ (ρ_ t).symm) :
            (srcAtR S W ×ₘ 𝟙 T) ≫ ((𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ×ₘ t) ≅ (𝟙 W ×ₘ t) ≫ (srcAtR S W ×ₘ 𝟙 T')))).symm := by
  have hL : IsModif
      (whiskerNatLeft (𝟙 Z) (postNat (tensorFun B) (Iso.prod (srcSwapR S W) (λ_ t ≪≫ (ρ_ t).symm) :
        (srcAtR S W ×ₘ 𝟙 T) ≫ ((𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ×ₘ t) ≅ (𝟙 W ×ₘ t) ≫ (srcAtR S W ×ₘ 𝟙 T')))).symm
      (compNat (tlComp₂₂ Z (tlComp₂₂ W (srcBottomPast S t)))
        (whiskerNatLeft (𝟙 Z) (compNat (whiskerNatLeft (𝟙 W) (assocInvNat (𝟙 z₁) (𝟙 z₂) t))
          (assocInvNat (𝟙 W) (𝟙 z₁ ⊗ₘ 𝟙 z₂) t))))
      (tlComp₂₁ Z (srcRegroupRInv S W T').symm).inv (tlComp₂₁ Z (srcRegroupRInv S W T).symm).inv := by
    have h1 := IsModif.map₂ (tensorFun B)
      ((IsModif.id (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm)).prod (srcRegroupRInv_isModif_rest S W t))
    have h2 := (tensorLeftComp_isModif Z (whiskerNatLeft (𝟙 W) (srcBottomPast S t))
      (compNat (whiskerNatLeft (𝟙 W) (assocInvNat (𝟙 z₁) (𝟙 z₂) t)) (assocInvNat (𝟙 W) (𝟙 z₁ ⊗ₘ 𝟙 z₂) t))).symm
    rw [← whiskerNatLeft_id_symm, ← whiskerNatLeft_id_eq, ← whiskerNatLeft_id_eq]
    exact h1.comp h2
  exact IsModif.letter_hex' (N₁ := (tlComp₂₂ Z (tlComp₂₂ W (srcBottomPast S t))).symm)
    (tlComp₂₁ Z (srcRegroupRInv S W T).symm).symm (tlComp₂₁ Z (srcRegroupRInv S W T').symm).symm hL

/-- **The hexagon of the brick's last end cell** (the carried source regrouped to `U_W ⊗ srcAt S (Z ⊗ T)`,
`srcRegroupR` with the unit constraint `tensorIdRight` on the idle rest) against a rest event `t`:
`srcRegroupR_isModif_rest` at the event `U_Z ⊗ t`, the unit constraint moved by `nestedInterchangeR_srcSwapR_eq`,
read as a letter hexagon (`IsModif.letter_hex'`). -/
theorem srcRegroupR_lift_hex {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z W : B) {T T' : B} (t : T ⟶ T') :
    whiskerRightIso (nestedInterchangeR (srcSwapR S W) (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm) (λ_ t ≪≫ (ρ_ t).symm)).symm
          (srcNest W z₁ z₂ (Z ⊗ T')) ≪≫
        squarePaste ((whiskerRightIso (tensorIdRight (srcAtR S W) Z T) (srcNest W z₁ z₂ (Z ⊗ T)) ≪≫
            (srcRegroupR S W (Z ⊗ T)).symm) ≪≫ (λ_ _).symm)
          (compNat (assocNat (𝟙 W) (𝟙 z₁ ⊗ₘ 𝟙 z₂) (𝟙 Z ⊗ₘ t))
            (whiskerNatLeft (𝟙 W) (assocNat (𝟙 z₁) (𝟙 z₂) (𝟙 Z ⊗ₘ t)))) =
      squarePaste (idNat (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ t)))
          ((whiskerRightIso (tensorIdRight (srcAtR S W) Z T') (srcNest W z₁ z₂ (Z ⊗ T')) ≪≫
            (srcRegroupR S W (Z ⊗ T')).symm) ≪≫ (λ_ _).symm) ≪≫
        whiskerLeftIso (𝟙 (W ⊗ (Z ⊗ T))) (tlComp₂₂ W (srcBottomPast S (𝟙 Z ⊗ₘ t))) := by
  have hReg := srcRegroupR_isModif_rest S W (𝟙 Z ⊗ₘ t)
  rw [← nestNat_conj, ← compNat_conj_middle, ← srcRegroupR_hex_src_eq] at hReg
  have hTid : IsModif
      (postNat (tensorFun B) (Iso.prod (srcSwapR S W) (λ_ (𝟙 Z ⊗ₘ t) ≪≫ (ρ_ (𝟙 Z ⊗ₘ t)).symm) :
        (srcAtR S W ×ₘ 𝟙 (Z ⊗ T)) ≫ ((𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ×ₘ (𝟙 Z ⊗ₘ t)) ≅
          (𝟙 W ×ₘ (𝟙 Z ⊗ₘ t)) ≫ (srcAtR S W ×ₘ 𝟙 (Z ⊗ T')))).symm
      (nestedInterchangeR (srcSwapR S W) (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm) (λ_ t ≪≫ (ρ_ t).symm)).symm
      (tensorIdRight (srcAtR S W) Z T').inv (tensorIdRight (srcAtR S W) Z T).inv := by
    unfold IsModif
    rw [nestedInterchangeR_srcSwapR_eq]
    simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_hom, Category.assoc,
      ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Bicategory.whiskerLeft_id, Category.id_comp]
  have hL := hReg.comp (hTid.whiskerRight (compNat (assocNat (𝟙 W) (𝟙 z₁ ⊗ₘ 𝟙 z₂) (𝟙 Z ⊗ₘ t))
    (whiskerNatLeft (𝟙 W) (assocNat (𝟙 z₁) (𝟙 z₂) (𝟙 Z ⊗ₘ t)))))
  rw [whiskerNatLeft_id_eq W (srcBottomPast S (𝟙 Z ⊗ₘ t))] at hL
  exact IsModif.letter_hex'
    (N₁ := nestedInterchangeR (srcSwapR S W) (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm) (λ_ t ≪≫ (ρ_ t).symm))
    (whiskerRightIso (tensorIdRight (srcAtR S W) Z T) _ ≪≫ (srcRegroupR S W (Z ⊗ T)).symm).symm
    (whiskerRightIso (tensorIdRight (srcAtR S W) Z T') _ ≪≫ (srcRegroupR S W (Z ⊗ T')).symm).symm hL

/-! ### v2: the WR brick (the bundle `W₁ ⊗ W₂`, the source inserted on `W₂`) -/

/-- `nestedInterchangeR_srcSwapR_eq` for any swap `θw` on the bundle strand: the junction cell of the crossing letters
with an idle `Z`-strand and the box `t` on the rest is the swap `θw × (U ⊙ (U_Z ⊗ t) ≅ (U_Z ⊗ t) ⊙ U)` carried through `⊗`,
conjugated by the unit constraint `tensorIdRight` on the idle rest. -/
theorem nestedInterchangeR_unit_conj {W W' : B} {w₁ : W ⟶ W'} {w₂ : W' ⟶ W'} {w₂' : W ⟶ W} {w₁' : W ⟶ W'}
    (θw : w₁ ≫ w₂ ≅ w₂' ≫ w₁') (Z : B) {T T' : B} (t : T ⟶ T') :
    nestedInterchangeR θw (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm) (λ_ t ≪≫ (ρ_ t).symm) =
      whiskerRightIso (tensorIdRight w₁ Z T) (w₂ ⊗ₘ (𝟙 Z ⊗ₘ t)) ≪≫
        postNat (tensorFun B) (Iso.prod θw (λ_ (𝟙 Z ⊗ₘ t) ≪≫ (ρ_ (𝟙 Z ⊗ₘ t)).symm) :
          (w₁ ×ₘ 𝟙 (Z ⊗ T)) ≫ (w₂ ×ₘ (𝟙 Z ⊗ₘ t)) ≅ (w₂' ×ₘ (𝟙 Z ⊗ₘ t)) ≫ (w₁' ×ₘ 𝟙 (Z ⊗ T'))) ≪≫
        whiskerLeftIso (w₂' ⊗ₘ (𝟙 Z ⊗ₘ t)) (tensorIdRight w₁' Z T').symm := by
  have e : (postNat (tensorFun B) (Iso.prod (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm) (λ_ t ≪≫ (ρ_ t).symm) :
        (𝟙 Z ×ₘ 𝟙 T) ≫ (𝟙 Z ×ₘ t) ≅ (𝟙 Z ×ₘ t) ≫ (𝟙 Z ×ₘ 𝟙 T'))) =
      unitSwapIso (tensorIdIso Z T) (tensorIdIso Z T') (𝟙 Z ⊗ₘ t) := by
    rw [← blockInterchange_id_left_symm, blockInterchange_eq_postNat, postNat_symm']
    congr 1
  unfold nestedInterchangeR
  rw [e]
  have e2 : (tensorIdRight w₁' Z T').symm =
      (tensorFun B).map₂Iso ((Iso.prod (Iso.refl w₁') ((tensorFun B).mapId (Z, T')) :
        (w₁' ×ₘ (𝟙 Z ⊗ₘ 𝟙 T')) ≅ (w₁' ×ₘ 𝟙 (Z ⊗ T'))).symm) := Iso.ext rfl
  rw [e2, ← Iso.trans_assoc]
  unfold tensorIdRight
  rw [postNat_whiskerRight, postNat_whiskerLeft]
  congr 1
  ext
  all_goals
    simp only [Iso.trans_hom, Iso.prod_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.refl_hom,
      unitSwapIso_hom, tensorIdIso, Iso.prod_inv]
    simp

/-- **The hexagon of `tlComp₂₁ W₁ (srcRegroupR S W₂ Y).symm`** (the carried source regrouped to
`U_{W₁} ⊗ (U_{W₂} ⊗ srcAt S Y)` under the strand `W₁`) against a rest event `t`: the lift of `srcRegroupR_isModif_rest`
by `U_{W₁} ⊗ −`, read as a letter hexagon (the twin of `srcRegroupRInv_lift_hex` for the other end). -/
theorem srcRegroupR_liftW_hex {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (W₁ W₂ : B) {Y Y' : B} (t : Y ⟶ Y') :
    whiskerRightIso (whiskerNatLeft (𝟙 W₁) (postNat (tensorFun B) (Iso.prod (srcSwapR S W₂) (λ_ t ≪≫ (ρ_ t).symm) :
          (srcAtR S W₂ ×ₘ 𝟙 Y) ≫ ((𝟙 W₂ ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ×ₘ t) ≅ (𝟙 W₂ ×ₘ t) ≫ (srcAtR S W₂ ×ₘ 𝟙 Y')))).symm
          (𝟙 W₁ ⊗ₘ srcNest W₂ z₁ z₂ Y') ≪≫
        squarePaste (tlComp₂₁ W₁ (srcRegroupR S W₂ Y).symm ≪≫ (λ_ _).symm)
          (whiskerNatLeft (𝟙 W₁) (compNat (assocNat (𝟙 W₂) (𝟙 z₁ ⊗ₘ 𝟙 z₂) t)
            (whiskerNatLeft (𝟙 W₂) (assocNat (𝟙 z₁) (𝟙 z₂) t)))) =
      squarePaste (idNat (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ t))) (tlComp₂₁ W₁ (srcRegroupR S W₂ Y').symm ≪≫ (λ_ _).symm) ≪≫
        whiskerLeftIso (𝟙 (W₁ ⊗ (W₂ ⊗ Y))) (tlComp₂₂ W₁ (tlComp₂₂ W₂ (srcBottomPast S t))) := by
  have hReg := srcRegroupR_isModif_rest S W₂ t
  rw [← nestNat_conj, ← compNat_conj_middle, ← srcRegroupR_hex_src_eq] at hReg
  have hL : IsModif (tlComp₂₂ W₁ (tlComp₂₂ W₂ (srcBottomPast S t)))
      (compNat (whiskerNatLeft (𝟙 W₁) (postNat (tensorFun B) (Iso.prod (srcSwapR S W₂) (λ_ t ≪≫ (ρ_ t).symm) :
          (srcAtR S W₂ ×ₘ 𝟙 Y) ≫ ((𝟙 W₂ ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ×ₘ t) ≅ (𝟙 W₂ ×ₘ t) ≫ (srcAtR S W₂ ×ₘ 𝟙 Y')))).symm
        (whiskerNatLeft (𝟙 W₁) (compNat (assocNat (𝟙 W₂) (𝟙 z₁ ⊗ₘ 𝟙 z₂) t)
          (whiskerNatLeft (𝟙 W₂) (assocNat (𝟙 z₁) (𝟙 z₂) t)))))
      (tlComp₂₁ W₁ (srcRegroupR S W₂ Y').symm).inv (tlComp₂₁ W₁ (srcRegroupR S W₂ Y).symm).inv := by
    have h1 := IsModif.map₂ (tensorFun B) ((IsModif.id (ρ_ (𝟙 W₁) ≪≫ (λ_ (𝟙 W₁)).symm)).prod hReg)
    have h2 := (tensorLeftComp_isModif W₁ (postNat (tensorFun B) (Iso.prod (srcSwapR S W₂) (λ_ t ≪≫ (ρ_ t).symm) :
          (srcAtR S W₂ ×ₘ 𝟙 Y) ≫ ((𝟙 W₂ ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ×ₘ t) ≅ (𝟙 W₂ ×ₘ t) ≫ (srcAtR S W₂ ×ₘ 𝟙 Y'))).symm
      (compNat (assocNat (𝟙 W₂) (𝟙 z₁ ⊗ₘ 𝟙 z₂) t) (whiskerNatLeft (𝟙 W₂) (assocNat (𝟙 z₁) (𝟙 z₂) t)))).symm
    rw [← whiskerNatLeft_id_symm, ← whiskerNatLeft_id_eq, ← whiskerNatLeft_id_eq]
    exact h1.comp h2
  exact IsModif.letter_hex'
    (N₁ := whiskerNatLeft (𝟙 W₁) (postNat (tensorFun B) (Iso.prod (srcSwapR S W₂) (λ_ t ≪≫ (ρ_ t).symm) :
      (srcAtR S W₂ ×ₘ 𝟙 Y) ≫ ((𝟙 W₂ ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ×ₘ t) ≅ (𝟙 W₂ ×ₘ t) ≫ (srcAtR S W₂ ×ₘ 𝟙 Y'))))
    (tlComp₂₁ W₁ (srcRegroupR S W₂ Y).symm).symm (tlComp₂₁ W₁ (srcRegroupR S W₂ Y').symm).symm hL

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-! ### The crossing words of the source brick and their squares, as the generated words write them -/

/-- The crossing `a• ⊙ (b ⊗ U_T) ⊙ a` of `Z` over `W` on the rest `T`, associated as the generated words write it (the
word of `srcAcrossCoreBare`). -/
abbrev crossL (Z W T : B) : Z ⊗ (W ⊗ T) ⟶ W ⊗ (Z ⊗ T) :=
  (assocInv Z W T ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T

/-- The pseudonaturality square of `crossL` at the 1-cells `z`, `w`, `t` on its strands: the three letter squares pasted
from the left (`Word.transport` of the generated crossing word). -/
def crossLNat {Z Z' W W' T T' : B} (z : Z ⟶ Z') (w : W ⟶ W') (t : T ⟶ T') :
    (z ⊗ₘ (w ⊗ₘ t)) ≫ crossL Z' W' T' ≅ crossL Z W T ≫ (w ⊗ₘ (z ⊗ₘ t)) :=
  compNat (compNat (assocInvNat z w t) (whiskerNatRight (braidNat z w) t)) (assocNat w z t)

/-- The unit letters of `srcAcrossCoreBare`'s ungrown word. -/
abbrev crossUnit (Z W T : B) :
    crossL Z W T ≅ ((𝟙 _ ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ (assoc W Z T ≫ 𝟙 _) :=
  whiskerRightIso (whiskerRightIso (λ_ (assocInv Z W T)).symm (braid Z W ⊗ₘ 𝟙 T)) (assoc W Z T) ≪≫
    whiskerLeftIso _ (ρ_ (assoc W Z T)).symm

/-- The grown crossing word of the source brick: `U_Z ⊗ Φ•`, the crossing of `Z` over `W ⊗ (z₁ ⊗ z₂)`, then `Φ`. -/
abbrev srcBigCross (z₁ z₂ Z W T : B) : Z ⊗ (W ⊗ (z₁ ⊗ (z₂ ⊗ T))) ⟶ W ⊗ (z₁ ⊗ (z₂ ⊗ (Z ⊗ T))) :=
  (((𝟙 Z ⊗ₘ srcNestInv W z₁ z₂ T) ≫ assocInv Z (W ⊗ (z₁ ⊗ z₂)) T) ≫ (braid Z (W ⊗ (z₁ ⊗ z₂)) ⊗ₘ 𝟙 T)) ≫
    (assoc (W ⊗ (z₁ ⊗ z₂)) Z T ≫ srcNest W z₁ z₂ (Z ⊗ T))

/-- The pseudonaturality square of `srcBigCross` at a rest event `t`, letter by letter, as `Word.transport` pastes it
(the idle inserted bundle written `U_W ⊗ (U_{z₁} ⊗ U_{z₂})`). -/
def srcBigCrossNat (z₁ z₂ Z W : B) {T T' : B} (t : T ⟶ T') :
    (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ t)))) ≫ srcBigCross z₁ z₂ Z W T' ≅
      srcBigCross z₁ z₂ Z W T ≫ (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 Z ⊗ₘ t)))) :=
  compNat (compNat (compNat
    (whiskerNatLeft (𝟙 Z) (compNat (whiskerNatLeft (𝟙 W) (assocInvNat (𝟙 z₁) (𝟙 z₂) t))
      (assocInvNat (𝟙 W) (𝟙 z₁ ⊗ₘ 𝟙 z₂) t)))
    (assocInvNat (𝟙 Z) (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) t))
    (whiskerNatRight (braidNat (𝟙 Z) (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂))) t))
    (compNat (assocNat (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) (𝟙 Z) t)
      (compNat (assocNat (𝟙 W) (𝟙 z₁ ⊗ₘ 𝟙 z₂) (𝟙 Z ⊗ₘ t))
        (whiskerNatLeft (𝟙 W) (assocNat (𝟙 z₁) (𝟙 z₂) (𝟙 Z ⊗ₘ t)))))

/-- **The source brick on the bundle, bare** (the generic form of G4's `srcAcrossWBare`): the source `S` inserted at the
bottom of the rest `T` under `U_Z ⊗ (U_W ⊗ −)` and re-nested onto the bundle (`srcRegroupRInv`), carried across the
crossing `⟦Z ▷ W⟧` on the three letters, and regrouped to `U_W ⊗ srcAt S (Z ⊗ T)` (`srcRegroupR`). -/
def srcAcrossBare {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z W T : B) :
    crossL Z W T ≫ (𝟙 W ⊗ₘ srcAt S (Z ⊗ T)) ≅ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ srcAt S T)) ≫ srcBigCross z₁ z₂ Z W T :=
  srcAcrossCoreBare (tlComp₂₁ Z (srcRegroupRInv S W T).symm)
    (whiskerRightIso (tensorIdRight (srcAtR S W) Z T) _ ≪≫ (srcRegroupR S W (Z ⊗ T)).symm)

/-- The ungrown box squares of the brick's word, with the unit letters, are `crossLNat` conjugated by `crossUnit`. -/
theorem crossLNat_unit_conj (Z W : B) {T T' : B} (t : T ⟶ T') :
    whiskerLeftIso (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ t)) (crossUnit Z W T') ≪≫
        compNat (compNat (compNat (idNat (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ t))) (assocInvNat (𝟙 Z) (𝟙 W) t))
            (whiskerNatRight (braidNat (𝟙 Z) (𝟙 W)) t))
          (compNat (assocNat (𝟙 W) (𝟙 Z) t) (idNat (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ t)))) ≪≫
        whiskerRightIso (crossUnit Z W T).symm (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ t)) =
      crossLNat (𝟙 Z) (𝟙 W) t := by
  ext
  simp only [crossUnit, crossLNat, compNat, idNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  bicategory

/-- The brick read from the grown word: its five factors pasted (`compNat`), with the unit letters of the ungrown word
conjugated away (`crossUnit`). -/
theorem srcAcrossBare_symm_eq {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z W T : B) :
    (srcAcrossBare S Z W T).symm =
      whiskerLeftIso (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ srcAt S T)) (Iso.refl (srcBigCross z₁ z₂ Z W T)).symm ≪≫
        compNat (compNat (compNat (tlComp₂₁ Z (srcRegroupRInv S W T).symm ≪≫ (λ_ _).symm)
            (assocInvNat (𝟙 Z) (srcAtR S W) (𝟙 T))) (whiskerNatRight (braidNat (𝟙 Z) (srcAtR S W)) (𝟙 T)))
          (compNat (assocNat (srcAtR S W) (𝟙 Z) (𝟙 T))
            ((whiskerRightIso (tensorIdRight (srcAtR S W) Z T) _ ≪≫ (srcRegroupR S W (Z ⊗ T)).symm) ≪≫
              (λ_ _).symm)) ≪≫
        whiskerRightIso (crossUnit Z W T).symm (𝟙 W ⊗ₘ srcAt S (Z ⊗ T)) := by
  ext
  simp only [srcAcrossBare, srcAcrossCoreBare, crossUnit, Iso.symm_hom, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.refl_symm, Iso.refl_hom,
    Bicategory.whiskerLeft_id, Category.id_comp]

/-- **The source brick is a modification in the rest** (the hexagon the walk blocks of steps 20, 21 reduce to by
`blockSquare_of_squarePaste`): against a rest event `t`, the brick `srcAcrossBare S Z W T` and the box squares of
its two crossing words (`crossLNat`, `srcBigCrossNat`) commute up to the carries of the source past the event before
(`U_Z ⊗ (U_W ⊗ srcBottomPast S t)`) and after (`U_W ⊗ srcBottomPast S (U_Z ⊗ t)`). The five factors' hexagons
(`srcRegroupRInv_lift_hex`, `crossLetter_assocInv`, `crossLetter_braid`, `crossLetter_assoc`, `srcRegroupR_lift_hex`)
pasted by `squarePaste_hcomp_conj`, the unit letters removed by `hex_conj_letters`. -/
theorem srcAcrossBare_hex {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z W : B) {T T' : B} (t : T ⟶ T') :
    whiskerRightIso (tlComp₂₂ Z (tlComp₂₂ W (srcBottomPast S t))) (srcBigCross z₁ z₂ Z W T') ≪≫
        squarePaste (srcAcrossBare S Z W T).symm (srcBigCrossNat z₁ z₂ Z W t) =
      squarePaste (crossLNat (𝟙 Z) (𝟙 W) t) (srcAcrossBare S Z W T').symm ≪≫
        whiskerLeftIso (crossL Z W T) (tlComp₂₂ W (srcBottomPast S (𝟙 Z ⊗ₘ t))) := by
  have hex₁ := srcRegroupRInv_lift_hex S Z W t
  have hex₂ := crossLetter_assocInv (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm) (srcSwapR S W) (λ_ t ≪≫ (ρ_ t).symm)
  have hex₃ := crossLetter_braid (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm) (srcSwapR S W) (λ_ t ≪≫ (ρ_ t).symm)
  have hex₄ := crossLetter_assoc (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm) (srcSwapR S W) (λ_ t ≪≫ (ρ_ t).symm)
  have hex₅ := srcRegroupR_lift_hex S Z W t
  have p12 := squarePaste_hcomp_conj (I₁ := (tlComp₂₂ Z (tlComp₂₂ W (srcBottomPast S t))).symm)
    _ _ _ _ _ _ _ _ _ _ hex₁ hex₂
  have p123 := squarePaste_hcomp_conj _ _ _ _ _ _ _ _ _ _ _ p12 hex₃
  have p45 := squarePaste_hcomp_conj (I₃ := (tlComp₂₂ W (srcBottomPast S (𝟙 Z ⊗ₘ t))).symm)
    _ _ _ _ _ _ _ _ _ _ hex₄ hex₅
  have pAll := squarePaste_hcomp_conj _ _ _ _ _ _ _ _ _ _ _ p123 p45
  have hc := hex_conj_letters (crossUnit Z W T).symm (Iso.refl _) (crossUnit Z W T').symm (Iso.refl _) pAll
  rw [srcAcrossBare_symm_eq, srcAcrossBare_symm_eq, ← crossLNat_unit_conj,
    ← conj_refl_letters' (srcBigCrossNat z₁ z₂ Z W t)]
  exact hc

/-! ### v2: the WR brick (the bundle `W₁ ⊗ W₂` with the source inserted on `W₂`, the nesting letters `E`, `E'`) -/

/-- The five-letter crossing word of the WR brick: `U_Z ⊗ a•_{W₁,W₂,T}`, `a•`, `b ⊗ U_T`, `a`, `a_{W₁,W₂,Z⊗T}` (the word
of G4's `srcAcrossWR`). -/
abbrev crossLW (Z W₁ W₂ T : B) : Z ⊗ (W₁ ⊗ (W₂ ⊗ T)) ⟶ W₁ ⊗ (W₂ ⊗ (Z ⊗ T)) :=
  (((𝟙 Z ⊗ₘ assocInv W₁ W₂ T) ≫ assocInv Z (W₁ ⊗ W₂) T) ≫ (braid Z (W₁ ⊗ W₂) ⊗ₘ 𝟙 T)) ≫
    (assoc (W₁ ⊗ W₂) Z T ≫ assoc W₁ W₂ (Z ⊗ T))

/-- The box squares of `crossLW` at a rest event `t`, as `Word.transport` pastes them. -/
def crossLWNat (Z W₁ W₂ : B) {T T' : B} (t : T ⟶ T') :
    (𝟙 Z ⊗ₘ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ t))) ≫ crossLW Z W₁ W₂ T' ≅ crossLW Z W₁ W₂ T ≫ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z ⊗ₘ t))) :=
  compNat (compNat (compNat (whiskerNatLeft (𝟙 Z) (assocInvNat (𝟙 W₁) (𝟙 W₂) t))
      (assocInvNat (𝟙 Z) (𝟙 W₁ ⊗ₘ 𝟙 W₂) t))
    (whiskerNatRight (braidNat (𝟙 Z) (𝟙 W₁ ⊗ₘ 𝟙 W₂)) t))
    (compNat (assocNat (𝟙 W₁ ⊗ₘ 𝟙 W₂) (𝟙 Z) t) (assocNat (𝟙 W₁) (𝟙 W₂) (𝟙 Z ⊗ₘ t)))

/-- The grown crossing word of the WR brick. -/
abbrev srcBigCrossW (z₁ z₂ Z W₁ W₂ T : B) : Z ⊗ (W₁ ⊗ (W₂ ⊗ (z₁ ⊗ (z₂ ⊗ T)))) ⟶ W₁ ⊗ (W₂ ⊗ (z₁ ⊗ (z₂ ⊗ (Z ⊗ T)))) :=
  (((𝟙 Z ⊗ₘ ((𝟙 W₁ ⊗ₘ srcNestInv W₂ z₁ z₂ T) ≫ assocInv W₁ (W₂ ⊗ (z₁ ⊗ z₂)) T)) ≫
      assocInv Z (W₁ ⊗ (W₂ ⊗ (z₁ ⊗ z₂))) T) ≫ (braid Z (W₁ ⊗ (W₂ ⊗ (z₁ ⊗ z₂))) ⊗ₘ 𝟙 T)) ≫
    (assoc (W₁ ⊗ (W₂ ⊗ (z₁ ⊗ z₂))) Z T ≫
      (assoc W₁ (W₂ ⊗ (z₁ ⊗ z₂)) (Z ⊗ T) ≫ (𝟙 W₁ ⊗ₘ srcNest W₂ z₁ z₂ (Z ⊗ T))))

/-- The box squares of `srcBigCrossW` at a rest event `t`, as `Word.transport` pastes them. -/
def srcBigCrossWNat (z₁ z₂ Z W₁ W₂ : B) {T T' : B} (t : T ⟶ T') :
    (𝟙 Z ⊗ₘ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ t))))) ≫ srcBigCrossW z₁ z₂ Z W₁ W₂ T' ≅
      srcBigCrossW z₁ z₂ Z W₁ W₂ T ≫ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 Z ⊗ₘ t))))) :=
  compNat (compNat (compNat
    (whiskerNatLeft (𝟙 Z) (compNat
      (whiskerNatLeft (𝟙 W₁) (compNat (whiskerNatLeft (𝟙 W₂) (assocInvNat (𝟙 z₁) (𝟙 z₂) t))
        (assocInvNat (𝟙 W₂) (𝟙 z₁ ⊗ₘ 𝟙 z₂) t)))
      (assocInvNat (𝟙 W₁) (𝟙 W₂ ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) t)))
    (assocInvNat (𝟙 Z) (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂))) t))
    (whiskerNatRight (braidNat (𝟙 Z) (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)))) t))
    (compNat (assocNat (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂))) (𝟙 Z) t)
      (compNat (assocNat (𝟙 W₁) (𝟙 W₂ ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) (𝟙 Z ⊗ₘ t))
        (whiskerNatLeft (𝟙 W₁) (compNat (assocNat (𝟙 W₂) (𝟙 z₁ ⊗ₘ 𝟙 z₂) (𝟙 Z ⊗ₘ t))
          (whiskerNatLeft (𝟙 W₂) (assocNat (𝟙 z₁) (𝟙 z₂) (𝟙 Z ⊗ₘ t)))))))

/-- The first end cell of the WR brick (G4's `srcAcrossWR1`): the source regrouped onto `W₂` and carried across
`U_Z ⊗ a•_{W₁,W₂,T}`. -/
def srcAcrossWRg1 {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z W₁ W₂ T : B) :
    (𝟙 Z ⊗ₘ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ srcAt S T))) ≫
        (𝟙 Z ⊗ₘ ((𝟙 W₁ ⊗ₘ srcNestInv W₂ z₁ z₂ T) ≫ assocInv W₁ (W₂ ⊗ (z₁ ⊗ z₂)) T)) ≅
      (𝟙 Z ⊗ₘ assocInv W₁ W₂ T) ≫ (𝟙 Z ⊗ₘ ((𝟙 W₁ ⊗ₘ srcAtR S W₂) ⊗ₘ 𝟙 T)) :=
  tlComp₂₂ Z
    ((α_ _ _ _).symm ≪≫
      whiskerRightIso (tlComp₂₁ W₁ (srcRegroupRInv S W₂ T).symm) (assocInv W₁ (W₂ ⊗ (z₁ ⊗ z₂)) T) ≪≫
      assocInvNat (𝟙 W₁) (srcAtR S W₂) (𝟙 T))

/-- The last end cell of the WR brick (G4's `srcAcrossWR7`): the carried source across `a_{W₁,W₂,Z⊗T}` and regrouped
to `U_{W₁} ⊗ (U_{W₂} ⊗ srcAt S (Z ⊗ T))`. -/
def srcAcrossWRg7 {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z W₁ W₂ T : B) :
    ((𝟙 W₁ ⊗ₘ srcAtR S W₂) ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ≫
        (assoc W₁ (W₂ ⊗ (z₁ ⊗ z₂)) (Z ⊗ T) ≫ (𝟙 W₁ ⊗ₘ srcNest W₂ z₁ z₂ (Z ⊗ T))) ≅
      assoc W₁ W₂ (Z ⊗ T) ≫ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ srcAt S (Z ⊗ T))) :=
  whiskerRightIso (tensorIdRight (𝟙 W₁ ⊗ₘ srcAtR S W₂) Z T) _ ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocNat (𝟙 W₁) (srcAtR S W₂) (𝟙 (Z ⊗ T))) _ ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (assoc W₁ W₂ (Z ⊗ T)) (tlComp₂₁ W₁ (srcRegroupR S W₂ (Z ⊗ T)).symm)

/-- **The WR brick** (the generic form of G4's `srcAcrossWR`): `srcAcrossCore` at the end cells `srcAcrossWRg1`,
`srcAcrossWRg7`. -/
def srcAcrossWRg {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z W₁ W₂ T : B) :
    crossLW Z W₁ W₂ T ≫ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ srcAt S (Z ⊗ T))) ≅
      (𝟙 Z ⊗ₘ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ srcAt S T))) ≫ srcBigCrossW z₁ z₂ Z W₁ W₂ T :=
  srcAcrossCore (srcAcrossWRg1 S Z W₁ W₂ T) (srcAcrossWRg7 S Z W₁ W₂ T)

/-- The inner cell of `srcAcrossWRg1` is the pasting of the regrouping letter (over nothing) with the naturality
square of `a•_{W₁,W₂,T}`, the unit letter removed by `λ`. -/
theorem srcAcrossWRg1_inner_eq {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (W₁ W₂ T : B) :
    whiskerLeftIso (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ srcAt S T))
          (Iso.refl ((𝟙 W₁ ⊗ₘ srcNestInv W₂ z₁ z₂ T) ≫ assocInv W₁ (W₂ ⊗ (z₁ ⊗ z₂)) T)).symm ≪≫
        compNat (tlComp₂₁ W₁ (srcRegroupRInv S W₂ T).symm ≪≫ (λ_ _).symm)
          (assocInvNat (𝟙 W₁) (srcAtR S W₂) (𝟙 T)) ≪≫
        whiskerRightIso (λ_ (assocInv W₁ W₂ T)) ((𝟙 W₁ ⊗ₘ srcAtR S W₂) ⊗ₘ 𝟙 T) =
      (α_ _ _ _).symm ≪≫
        whiskerRightIso (tlComp₂₁ W₁ (srcRegroupRInv S W₂ T).symm) (assocInv W₁ (W₂ ⊗ (z₁ ⊗ z₂)) T) ≪≫
        assocInvNat (𝟙 W₁) (srcAtR S W₂) (𝟙 T) := by
  ext
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, Iso.refl_symm, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  bicategory

/-- **The hexagon of the WR brick's first end cell** `srcAcrossWRg1` against a rest event `t`: the regrouping letter's
hexagon (`srcRegroupRInv_lift_hex` on `W₁ ⊗ (W₂ ⊗ T)`) pasted with the hexagon of `a•_{W₁,W₂,T}` (`crossLetter_assocInv`),
the unit letter removed by `λ`, the whole lifted by `U_Z ⊗ −`. -/
theorem srcRegroupRInv_assocInv_hex {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z W₁ W₂ : B) {T T' : B} (t : T ⟶ T') :
    whiskerRightIso (tlComp₂₂ Z (tlComp₂₂ W₁ (tlComp₂₂ W₂ (srcBottomPast S t))))
          (𝟙 Z ⊗ₘ ((𝟙 W₁ ⊗ₘ srcNestInv W₂ z₁ z₂ T') ≫ assocInv W₁ (W₂ ⊗ (z₁ ⊗ z₂)) T')) ≪≫
        squarePaste (srcAcrossWRg1 S Z W₁ W₂ T)
          (whiskerNatLeft (𝟙 Z) (compNat
            (whiskerNatLeft (𝟙 W₁) (compNat (whiskerNatLeft (𝟙 W₂) (assocInvNat (𝟙 z₁) (𝟙 z₂) t))
              (assocInvNat (𝟙 W₂) (𝟙 z₁ ⊗ₘ 𝟙 z₂) t)))
            (assocInvNat (𝟙 W₁) (𝟙 W₂ ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) t))) =
      squarePaste (whiskerNatLeft (𝟙 Z) (assocInvNat (𝟙 W₁) (𝟙 W₂) t)) (srcAcrossWRg1 S Z W₁ W₂ T') ≪≫
        whiskerLeftIso (𝟙 Z ⊗ₘ assocInv W₁ W₂ T)
          (nestedInterchangeR (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm) (whiskerNatLeft (𝟙 W₁) (srcSwapR S W₂))
            (λ_ t ≪≫ (ρ_ t).symm)).symm := by
  have hA := srcRegroupRInv_lift_hex S W₁ W₂ t
  have hB := crossLetter_assocInv (ρ_ (𝟙 W₁) ≪≫ (λ_ (𝟙 W₁)).symm) (srcSwapR S W₂) (λ_ t ≪≫ (ρ_ t).symm)
  have p := squarePaste_hcomp_conj (I₁ := (tlComp₂₂ W₁ (tlComp₂₂ W₂ (srcBottomPast S t))).symm)
    _ _ _ _ _ _ _ _ _ _ hA hB
  have pc := hex_conj_letters (λ_ (assocInv W₁ W₂ T)) (Iso.refl _) (λ_ (assocInv W₁ W₂ T')) (Iso.refl _) p
  simp only [← compNat_eq_alpha] at pc
  rw [compNat_idNat_left_conj, conj_refl_letters', srcAcrossWRg1_inner_eq, srcAcrossWRg1_inner_eq] at pc
  have hl := tlComp₂₂_squarePaste_comm Z pc
  rw [tlComp₂₂_symm, Iso.symm_symm_eq, ← whiskerNatLeft_id_eq Z
    (nestedInterchangeL (ρ_ (𝟙 W₁) ≪≫ (λ_ (𝟙 W₁)).symm) (srcSwapR S W₂) (λ_ t ≪≫ (ρ_ t).symm))] at hl
  exact hl

/-- `srcAcrossWRg7` is the pasting of the naturality square of `a_{W₁,W₂,Z⊗T}` with the regrouping letter (over
nothing), the event conjugated by `tensorIdRight` and the unit letter removed by `ρ`. -/
theorem srcAcrossWRg7_eq {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z W₁ W₂ T : B) :
    whiskerLeftIso ((𝟙 W₁ ⊗ₘ srcAtR S W₂) ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T))
          (Iso.refl (assoc W₁ (W₂ ⊗ (z₁ ⊗ z₂)) (Z ⊗ T) ≫ (𝟙 W₁ ⊗ₘ srcNest W₂ z₁ z₂ (Z ⊗ T)))).symm ≪≫
        (whiskerRightIso (tensorIdRight (𝟙 W₁ ⊗ₘ srcAtR S W₂) Z T)
            (assoc W₁ (W₂ ⊗ (z₁ ⊗ z₂)) (Z ⊗ T) ≫ (𝟙 W₁ ⊗ₘ srcNest W₂ z₁ z₂ (Z ⊗ T))) ≪≫
          compNat (assocNat (𝟙 W₁) (srcAtR S W₂) (𝟙 (Z ⊗ T)))
            (tlComp₂₁ W₁ (srcRegroupR S W₂ (Z ⊗ T)).symm ≪≫ (λ_ _).symm)) ≪≫
        whiskerRightIso (ρ_ (assoc W₁ W₂ (Z ⊗ T))) (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ srcAt S (Z ⊗ T))) =
      srcAcrossWRg7 S Z W₁ W₂ T := by
  ext
  simp only [srcAcrossWRg7, compNat, Iso.trans_hom, Iso.symm_hom, Iso.refl_symm, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  bicategory

/-- **The hexagon of the WR brick's last end cell** `srcAcrossWRg7` against a rest event `t`: the hexagon of
`a_{W₁,W₂,Z⊗T}` (`crossLetter_assoc`) pasted with the regrouping letter's hexagon (`srcRegroupR_liftW_hex`), the event
conjugated by `tensorIdRight` (`hex_conj_events`, `nestedInterchangeR_unit_conj`), the unit letter removed by `ρ`. -/
theorem assoc_srcRegroupR_hex {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z W₁ W₂ : B) {T T' : B} (t : T ⟶ T') :
    whiskerRightIso (nestedInterchangeR (whiskerNatLeft (𝟙 W₁) (srcSwapR S W₂)) (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm)
            (λ_ t ≪≫ (ρ_ t).symm)).symm
          (assoc W₁ (W₂ ⊗ (z₁ ⊗ z₂)) (Z ⊗ T') ≫ (𝟙 W₁ ⊗ₘ srcNest W₂ z₁ z₂ (Z ⊗ T'))) ≪≫
        squarePaste (srcAcrossWRg7 S Z W₁ W₂ T)
          (compNat (assocNat (𝟙 W₁) (𝟙 W₂ ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) (𝟙 Z ⊗ₘ t))
            (whiskerNatLeft (𝟙 W₁) (compNat (assocNat (𝟙 W₂) (𝟙 z₁ ⊗ₘ 𝟙 z₂) (𝟙 Z ⊗ₘ t))
              (whiskerNatLeft (𝟙 W₂) (assocNat (𝟙 z₁) (𝟙 z₂) (𝟙 Z ⊗ₘ t)))))) =
      squarePaste (assocNat (𝟙 W₁) (𝟙 W₂) (𝟙 Z ⊗ₘ t)) (srcAcrossWRg7 S Z W₁ W₂ T') ≪≫
        whiskerLeftIso (assoc W₁ W₂ (Z ⊗ T)) (tlComp₂₂ W₁ (tlComp₂₂ W₂ (srcBottomPast S (𝟙 Z ⊗ₘ t)))) := by
  have hA := crossLetter_assoc (srcSwapR S W₂) (ρ_ (𝟙 W₁) ≪≫ (λ_ (𝟙 W₁)).symm)
    (λ_ (𝟙 Z ⊗ₘ t) ≪≫ (ρ_ (𝟙 Z ⊗ₘ t)).symm)
  have hB := srcRegroupR_liftW_hex S W₁ W₂ (𝟙 Z ⊗ₘ t)
  have p := squarePaste_hcomp_conj (I₃ := (tlComp₂₂ W₁ (tlComp₂₂ W₂ (srcBottomPast S (𝟙 Z ⊗ₘ t)))).symm)
    _ _ _ _ _ _ _ _ _ _ hA hB
  have pe := hex_conj_events (tensorIdRight (𝟙 W₁ ⊗ₘ srcAtR S W₂) Z T) (tensorIdRight (𝟙 W₁ ⊗ₘ srcAtR S W₂) Z T') p
  have pc := hex_conj_letters (ρ_ (assoc W₁ W₂ (Z ⊗ T))) (Iso.refl _) (ρ_ (assoc W₁ W₂ (Z ⊗ T'))) (Iso.refl _) pe
  have eJ : whiskerRightIso (tensorIdRight (𝟙 W₁ ⊗ₘ srcAtR S W₂) Z T) _ ≪≫
        nestedInterchangeL (ρ_ (𝟙 W₁) ≪≫ (λ_ (𝟙 W₁)).symm) (srcSwapR S W₂)
          (λ_ (𝟙 Z ⊗ₘ t) ≪≫ (ρ_ (𝟙 Z ⊗ₘ t)).symm) ≪≫
        whiskerLeftIso _ (tensorIdRight (𝟙 W₁ ⊗ₘ srcAtR S W₂) Z T').symm =
      nestedInterchangeR (whiskerNatLeft (𝟙 W₁) (srcSwapR S W₂)) (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm)
        (λ_ t ≪≫ (ρ_ t).symm) :=
    (nestedInterchangeR_unit_conj _ Z t).symm
  simp only [← compNat_eq_alpha] at pc
  rw [compNat_idNat_right_conj, conj_refl_letters', eJ, srcAcrossWRg7_eq, srcAcrossWRg7_eq, Iso.symm_symm_eq] at pc
  exact pc

/-- **The WR brick is a modification in the rest** (the hexagon the walk block of step 21 reduces to): the five factor
hexagons `srcRegroupRInv_assocInv_hex`, `crossLetter_assocInv/braid/assoc` (at θz = ρ≪≫λ⁻¹ on `U_Z`, θw =
`U_{W₁} ⊗ srcSwapR S W₂`, θt = λ≪≫ρ⁻¹ on `t`), `assoc_srcRegroupR_hex`, pasted by `squarePaste_hcomp_conj`. -/
theorem srcAcrossWRg_hex {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z W₁ W₂ : B) {T T' : B} (t : T ⟶ T') :
    whiskerRightIso (tlComp₂₂ Z (tlComp₂₂ W₁ (tlComp₂₂ W₂ (srcBottomPast S t)))) (srcBigCrossW z₁ z₂ Z W₁ W₂ T') ≪≫
        squarePaste (srcAcrossWRg S Z W₁ W₂ T).symm (srcBigCrossWNat z₁ z₂ Z W₁ W₂ t) =
      squarePaste (crossLWNat Z W₁ W₂ t) (srcAcrossWRg S Z W₁ W₂ T').symm ≪≫
        whiskerLeftIso (crossLW Z W₁ W₂ T) (tlComp₂₂ W₁ (tlComp₂₂ W₂ (srcBottomPast S (𝟙 Z ⊗ₘ t)))) := by
  have hex₁ := srcRegroupRInv_assocInv_hex S Z W₁ W₂ t
  have hex₂ := crossLetter_assocInv (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm) (whiskerNatLeft (𝟙 W₁) (srcSwapR S W₂))
    (λ_ t ≪≫ (ρ_ t).symm)
  have hex₃ := crossLetter_braid (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm) (whiskerNatLeft (𝟙 W₁) (srcSwapR S W₂))
    (λ_ t ≪≫ (ρ_ t).symm)
  have hex₄ := crossLetter_assoc (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm) (whiskerNatLeft (𝟙 W₁) (srcSwapR S W₂))
    (λ_ t ≪≫ (ρ_ t).symm)
  have hex₅ := assoc_srcRegroupR_hex S Z W₁ W₂ t
  have p12 := squarePaste_hcomp_conj (I₁ := (tlComp₂₂ Z (tlComp₂₂ W₁ (tlComp₂₂ W₂ (srcBottomPast S t)))).symm)
    _ _ _ _ _ _ _ _ _ _ hex₁ hex₂
  have p123 := squarePaste_hcomp_conj _ _ _ _ _ _ _ _ _ _ _ p12 hex₃
  have p45 := squarePaste_hcomp_conj (I₃ := (tlComp₂₂ W₁ (tlComp₂₂ W₂ (srcBottomPast S (𝟙 Z ⊗ₘ t)))).symm)
    _ _ _ _ _ _ _ _ _ _ hex₄ hex₅
  exact squarePaste_hcomp_conj _ _ _ _ _ _ _ _ _ _ _ p123 p45

end BraidedMonoidalBicategory

end Cattrace
