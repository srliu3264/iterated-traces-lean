import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit

/-!
# The opening of a creation is natural in the block (`lem_right_composite_opening_creation_natural`)

For a source `E : I ⟶ Y ⊗ X` (`E*_y` of the right opening bridge, `X = A`, `Y = A*`) the creation half of the upper triangle on the
strand `X`, under `U_Y ⊗ −`, is `(U_Y ⊗ R•_X) ⊙ (U_Y ⊗ (U_X ⊗ E))`; `κ°` opens it into `R•_{Y⊗X} ⊙ (U_{Y⊗X} ⊗ E) ⊙ a_{Y,X,Y⊗X}` by
`creationOpen` ((k4°) Stay's `ρ` for `R•`, `runitInvTensor Y X`; (k6°) the naturality of `a` at `(U, U, E)` with the unit constraint
`tensorIdLeft`). A block `N : X ⟶ X` before the creation (`U_Y ⊗ N`) passes it either before the opening — (k2°) the naturality of
`R•` at `N` under `U_Y ⊗ −`, (k3°) the interchange of `N` with `E` under `U_Y ⊗ −`, then after the opening (k8°) the naturality of `a` at
`(U_Y, N, U_{Y⊗X})` — or after it — `conn'`'s (s6°)⁻¹ the naturality of `R•_{Y⊗X}` at `U_Y ⊗ N`, (s4°)⁻¹ the interchange of `U_Y ⊗ N` with
`E`. The two agree (`creationOpen_natural`): the opening is natural in the block.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] (X Y : B) (E : unitObj B ⟶ Y ⊗ X) (N : X ⟶ X)

/-- The opening of the creation under `U_Y ⊗ −`: (k4°) `runitInvTensor Y X : U_Y ⊗ R•_X ≅ R•_{Y⊗X} ⊙ a_{Y,X,I}`, (k6°) the naturality
of `a` at `(U_Y, U_X, E)` with the unit constraint: `a_{Y,X,I} ⊙ (U_Y ⊗ (U_X ⊗ E)) ≅ (U_{Y⊗X} ⊗ E) ⊙ a_{Y,X,Y⊗X}`. -/
def creationOpen :
    (𝟙 Y ⊗ₘ runitInv X) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≅ runitInv (Y ⊗ X) ≫ (𝟙 (Y ⊗ X) ⊗ₘ E) ≫ assoc Y X (Y ⊗ X) :=
  whiskerRightIso (runitInvTensor Y X) (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≪⊗≫
    whiskerLeftIso (runitInv (Y ⊗ X))
      ((assocNat (𝟙 Y) (𝟙 X) E).symm ≪≫ whiskerRightIso (tensorIdLeft Y X E) (assoc Y X (Y ⊗ X))) ≪⊗≫
    Iso.refl _

/-- (k2°) the naturality of `R•` at `N` under `U_Y ⊗ −`. -/
def blockPassRunitInv : (𝟙 Y ⊗ₘ N) ≫ (𝟙 Y ⊗ₘ runitInv X) ≅ (𝟙 Y ⊗ₘ runitInv X) ≫ (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (unitObj B))) :=
  tensorLeftComp Y N (runitInv X) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Y)) (runitInvNaturality N)) ≪≫
    (tensorLeftComp Y (runitInv X) (N ⊗ₘ 𝟙 (unitObj B))).symm

/-- (k3°) the interchange of `N` with `E` under `U_Y ⊗ −`. -/
def blockPassSource :
    (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≅ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X))) :=
  tensorLeftComp Y _ _ ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Y)) (blockInterchange N E).symm) ≪≫
    (tensorLeftComp Y _ _).symm

/-- The word before: `(U_Y ⊗ N) ⊙ (U_Y ⊗ R•_X) ⊙ (U_Y ⊗ (U_X ⊗ E))`. -/
abbrev creationSrc : Y ⊗ X ⟶ Y ⊗ (X ⊗ (Y ⊗ X)) :=
  (𝟙 Y ⊗ₘ N) ≫ (𝟙 Y ⊗ₘ runitInv X) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))

/-- The word after: `R•_{Y⊗X} ⊙ (U_{Y⊗X} ⊗ E) ⊙ ((U_Y ⊗ N) ⊗ U_{Y⊗X}) ⊙ a_{Y,X,Y⊗X}`. -/
abbrev creationTgt : Y ⊗ X ⟶ Y ⊗ (X ⊗ (Y ⊗ X)) :=
  runitInv (Y ⊗ X) ≫ (𝟙 (Y ⊗ X) ⊗ₘ E) ≫ ((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assoc Y X (Y ⊗ X)

/-- `κ°`'s route: (k2°), (k3°), the opening, (k8°) the naturality of `a` at `(U_Y, N, U_{Y⊗X})`. -/
noncomputable def creationPassL : creationSrc X Y E N ⟶ creationTgt X Y E N :=
  𝟙 (creationSrc X Y E N) ⊗≫ ((blockPassRunitInv X Y N).hom ▷ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))) ⊗≫
    ((𝟙 Y ⊗ₘ runitInv X) ◁ (blockPassSource X Y E N).hom) ⊗≫
    ((creationOpen X Y E).hom ▷ (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X)))) ⊗≫
    (runitInv (Y ⊗ X) ◁ ((𝟙 (Y ⊗ X) ⊗ₘ E) ◁ (assocNat (𝟙 Y) N (𝟙 (Y ⊗ X))).inv)) ⊗≫
    𝟙 (creationTgt X Y E N)

/-- `conn'`'s route: the opening under `(U_Y ⊗ N) ◁`, then (s6°)⁻¹ the naturality of `R•_{Y⊗X}` at `U_Y ⊗ N`, (s4°)⁻¹ the interchange
of `U_Y ⊗ N` with `E`. -/
noncomputable def creationPassR : creationSrc X Y E N ⟶ creationTgt X Y E N :=
  𝟙 (creationSrc X Y E N) ⊗≫ ((𝟙 Y ⊗ₘ N) ◁ (creationOpen X Y E).hom) ⊗≫
    ((runitInvNaturality (𝟙 Y ⊗ₘ N)).hom ▷ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ assoc Y X (Y ⊗ X))) ⊗≫
    (runitInv (Y ⊗ X) ◁ ((blockInterchange (𝟙 Y ⊗ₘ N) E).inv ▷ assoc Y X (Y ⊗ X))) ⊗≫
    𝟙 (creationTgt X Y E N)


/-! ### Helpers -/

omit [MonoidalBicategory B] in
/-- `λ ; ρ⁻¹` and `ρ ; λ⁻¹` at an identity 1-cell agree (`unitors_equal`). -/
theorem unitSwap_id_eq (W : B) :
    (λ_ (𝟙 W) ≪≫ (ρ_ (𝟙 W)).symm) = (ρ_ (𝟙 W) ≪≫ (λ_ (𝟙 W)).symm) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, unitors_equal, unitors_inv_equal]

/-- (k2°) is the naturality square of `R•` at `N` whiskered by `U_Y` on the left (`tlComp₂₂_eq_postNat`,
`whiskerNatLeft_eq_postNat`). -/
theorem blockPassRunitInv_eq : blockPassRunitInv X Y N = whiskerNatLeft (𝟙 Y) (runitInvNaturality N) := by
  show tlComp₂₂ Y (runitInvNaturality N) = _
  rw [tlComp₂₂_eq_postNat, whiskerNatLeft_eq_postNat, unitSwap_id_eq]

/-- (k3°) is the inverse interchange of `N` and `E` whiskered by `U_Y` on the left. -/
theorem blockPassSource_eq : blockPassSource X Y E N = whiskerNatLeft (𝟙 Y) (blockInterchange N E).symm := by
  show tlComp₂₂ Y (blockInterchange N E).symm = _
  rw [tlComp₂₂_eq_postNat, whiskerNatLeft_eq_postNat, unitSwap_id_eq]

/-- The opening with its `≪⊗≫` written as the associator of `B`. -/
theorem creationOpen_hom :
    (creationOpen X Y E).hom =
      (runitInvTensor Y X).hom ▷ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ (α_ _ _ _).hom ≫
        runitInv (Y ⊗ X) ◁
          ((assocNat (𝟙 Y) (𝟙 X) E).symm ≪≫ whiskerRightIso (tensorIdLeft Y X E) (assoc Y X (Y ⊗ X))).hom := by
  simp only [creationOpen, bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Category.comp_id, Category.assoc]
  bicategory

omit [MonoidalBicategory B] in
/-- `compNat n₁ n₂` followed by a 2-cell under `t₁`: the associators of `compNat` absorbed. -/
theorem compNat_hom_comp_whiskerLeft {P Q R S T U U' : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T}
    {y₁ : T ⟶ R} {t₂ : T ⟶ U} {y : U ⟶ S} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) {t₂' : T ⟶ U'}
    {y' : U' ⟶ S} (Z : t₂ ≫ y ⟶ t₂' ≫ y') :
    (compNat n₁ n₂).hom ≫ (α_ t₁ t₂ y).hom ≫ t₁ ◁ Z =
      (α_ x s₁ s₂).inv ≫ n₁.hom ▷ s₂ ≫ (α_ t₁ y₁ s₂).hom ≫ t₁ ◁ (n₂.hom ≫ Z) := by
  simp [compNat_hom]

omit [MonoidalBicategory B] in
/-- `compNat n₁ n₂` followed by the undoing of `n₂`. -/
theorem compNat_hom_undo_last {P Q R S T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T}
    {y₁ : T ⟶ R} {t₂ : T ⟶ U} {y : U ⟶ S} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    (compNat n₁ n₂).hom ≫ (α_ t₁ t₂ y).hom ≫ t₁ ◁ n₂.inv =
      (α_ x s₁ s₂).inv ≫ n₁.hom ▷ s₂ ≫ (α_ t₁ y₁ s₂).hom := by
  simp [compNat_hom]

/-- **The opening of the creation is natural in the block.** Proof (DAG node
`lem_right_composite_opening_creation_natural`): the opening is `runitInvTensor Y X ▷ _ ; α ; R• ◁ ((assocNat U U E)⁻¹ ;
tensorIdLeft ▷ a)` (`creationOpen_hom`), and both of its cells satisfy the modification axiom along the block `N`: (k4°)
`runitInvTensor Y X` is Stay's `ρ` for `R•`, natural in the unitored strand (`runitInvTensor_block_isModif'` of
`Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit`: from `whiskerNatLeft (𝟙 Y) (runitInvNaturality N)` to
`compNat (runitInvNaturality (U_Y ⊗ N)) (assocNat U_Y N U_I)`), and (k6°) the naturality of `a` at `(U, U, E)` with
`tensorIdLeft` is compatible with the interchange of `N` and `E` (`assocNat_interchange_isModif` there: from
`compNat (assocNat U_Y N U_I) (whiskerNatLeft (𝟙 Y) (blockInterchange N E)⁻¹)` to
`compNat (blockInterchange (U_Y ⊗ N) E)⁻¹ (assocNat U_Y N U_{Y⊗X})`); `IsModif.whiskerRight`, `IsModif.associator`,
`IsModif.whiskerLeft`, `IsModif.comp` paste them into one axiom for the opening (`h`). Its two sides are the two routes:
(k2°) and (k3°) are `whiskerNatLeft (𝟙 Y)` of the naturality of `R•` at `N` and of the interchange
(`blockPassRunitInv_eq`, `blockPassSource_eq`: the tensorators `tensorLeftComp` of `tlComp₂₂` are the pseudofunctor
axioms of `⊗`, `tlComp₂₂_eq_postNat`, `whiskerNatLeft_eq_postNat`, `unitors_equal`), so `κ°`'s route is the source
square, the opening on the right and (k8°)⁻¹ (`eL`); `conn'`'s route is the opening on the left and the target square
whose last cell `assocNat U_Y N U_{Y⊗X}` is undone by (k8°)⁻¹ (`eR`, `compNat_hom_comp_whiskerLeft`,
`compNat_hom_undo_last`); the associators of `B` by `bicategory`. -/
theorem creationOpen_natural : creationPassL X Y E N = creationPassR X Y E N := by
  -- the modification axiom of the opening along `N`: (k4°) along the unitored strand (`runitInvTensor_block_isModif'`),
  -- the associator of `compNat`, then (k6°) against the interchange of `N` and `E` (`assocNat_interchange_isModif`)
  have h : IsModif
      (compNat (whiskerNatLeft (𝟙 Y) (runitInvNaturality N)) (whiskerNatLeft (𝟙 Y) (blockInterchange N E).symm))
      (compNat (runitInvNaturality (𝟙 Y ⊗ₘ N))
        (compNat (blockInterchange (𝟙 Y ⊗ₘ N) E).symm (assocNat (𝟙 Y) N (𝟙 (Y ⊗ X)))))
      (creationOpen X Y E).hom (creationOpen X Y E).hom := by
    rw [creationOpen_hom]
    exact ((runitInvTensor_block_isModif' Y N).whiskerRight _).comp
      ((IsModif.associator _ _ _).comp ((assocNat_interchange_isModif Y N E).whiskerLeft _))
  have e := h.eq
  -- `κ°`'s route is the source square, the opening on the right, then `N` passing `a` backwards
  have eL : creationPassL X Y E N =
      (compNat (whiskerNatLeft (𝟙 Y) (runitInvNaturality N))
        (whiskerNatLeft (𝟙 Y) (blockInterchange N E).symm)).hom ≫
      (creationOpen X Y E).hom ▷ (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X))) ≫ (α_ _ _ _).hom ≫
      runitInv (Y ⊗ X) ◁ ((α_ _ _ _).hom ≫ (𝟙 (Y ⊗ X) ⊗ₘ E) ◁ (assocNat (𝟙 Y) N (𝟙 (Y ⊗ X))).inv) := by
    rw [creationPassL, blockPassRunitInv_eq, blockPassSource_eq]
    simp only [creationSrc, creationTgt, compNat_hom, bicategoricalComp, Category.comp_id, Category.id_comp,
      Category.assoc]
    bicategory
  -- `conn'`'s route is the opening on the left, the target square, then `N` passing `a` backwards (which undoes the
  -- square's last cell)
  have eR : creationPassR X Y E N =
      (𝟙 Y ⊗ₘ N) ◁ (creationOpen X Y E).hom ≫
      (compNat (runitInvNaturality (𝟙 Y ⊗ₘ N))
        (compNat (blockInterchange (𝟙 Y ⊗ₘ N) E).symm (assocNat (𝟙 Y) N (𝟙 (Y ⊗ X))))).hom ≫
      (α_ _ _ _).hom ≫
      runitInv (Y ⊗ X) ◁ ((α_ _ _ _).hom ≫ (𝟙 (Y ⊗ X) ⊗ₘ E) ◁ (assocNat (𝟙 Y) N (𝟙 (Y ⊗ X))).inv) := by
    rw [compNat_hom_comp_whiskerLeft, compNat_hom_undo_last, creationPassR]
    simp only [creationSrc, creationTgt, bicategoricalComp, Iso.symm_hom, Category.comp_id, Category.id_comp]
    bicategory
  rw [eL, eR, reassoc_of% e]

end MonoidalBicategory

end Cattrace
