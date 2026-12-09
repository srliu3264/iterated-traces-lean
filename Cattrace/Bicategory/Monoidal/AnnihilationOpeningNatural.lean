import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNatSink

/-!
# The opening of an annihilation is natural in the block (`lem_right_composite_opening_annihilation_natural`)

For a sink `F : X ⊗ Y ⟶ I` (`C*_7` of the right opening bridge, `X = A`, `Y = A*`) the annihilation half of the upper triangle on the
strand `X` is `f := a•_{X,Y,X} ⊙ (F ⊗ U_X) ⊙ L_X : X ⊗ (Y ⊗ X) ⟶ X` (`annihilation`); opened on the stacking `Y` it is the event
`CA := a•_{X,Y,X⊗Y} ⊙ (F ⊗ U_{X⊗Y}) ⊙ L_{X⊗Y}` (`annihilationEvent`), by `annihilationOpen : a•_{X,Y⊗X,Y} ⊙ (f ⊗ U_Y) ≅ (U_X ⊗ a_{Y,X,Y}) ⊙
CA` (the tensorators splitting `f ⊗ U`, `pentRevShift`, the naturality of `a•` at `(F, U, U)` with the unit constraint, Stay's `λ`
(`leftTwoUnitorAssocInv`): the annihilation half of `upperTriangleOpen`). A block `P : X ⟶ X` passes `f` on the strand by
`sinkBottomPast F P : (U_X ⊗ (U_Y ⊗ P)) ⊙ f ≅ f ⊙ P` (the naturality of `a•`, the interchange with `F`, the naturality of `L`: in `κ°`
these are (k9°)-(k11°) under `U_{A*} ⊗ −`), and `P ⊗ U_Y` passes `CA` by `sinkBottomPast F (P ⊗ U_Y)` (the generator's
`pentRPreStep1`). The two are compatible with the opening (`annihilationOpen_natural`): the opening is natural in the block.
The proof is `annihilationOpen_isModif`, the modification axiom of the opening along the block in the `IsModif` calculus of
`Cattrace.Bicategory.ComponentModification`, assembled stage by stage from the slot bricks of
`Cattrace.Bicategory.Monoidal.SlotUnitForms` as `sinkRegroup_isModif_strand` is.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] (X Y : B) (F : X ⊗ Y ⟶ unitObj B) (P : X ⟶ X)

/-- The annihilation `f = a•_{X,Y,X} ⊙ (F ⊗ U_X) ⊙ L_X` on the strand `X`. -/
abbrev annihilation : X ⊗ (Y ⊗ X) ⟶ X := assocInv X Y X ≫ (F ⊗ₘ 𝟙 X) ≫ lunit X

/-- The annihilation opened on the stacking `Y`: the event `CA = a•_{X,Y,X⊗Y} ⊙ (F ⊗ U_{X⊗Y}) ⊙ L_{X⊗Y}`. -/
abbrev annihilationEvent : X ⊗ (Y ⊗ (X ⊗ Y)) ⟶ X ⊗ Y :=
  assocInv X Y (X ⊗ Y) ≫ (F ⊗ₘ 𝟙 (X ⊗ Y)) ≫ lunit (X ⊗ Y)

/-- The opening of `f ⊗ U_Y` into the event `CA` after `a•_{X,Y⊗X,Y}`: the tensorators splitting `f ⊗ U_Y`, `pentRevShift`, the
naturality of `a•` at `(F, U_X, U_Y)` with the unit constraint `tensorIdRight`, Stay's `λ` (`leftTwoUnitorAssocInv`); the
annihilation half of `upperTriangleOpen`. -/
def annihilationOpen :
    assocInv X (Y ⊗ X) Y ≫ (annihilation X Y F ⊗ₘ 𝟙 Y) ≅ (𝟙 X ⊗ₘ assoc Y X Y) ≫ annihilationEvent X Y F :=
  whiskerLeftIso (assocInv X (Y ⊗ X) Y) (tensorRightComp₃ (assocInv X Y X) (F ⊗ₘ 𝟙 X) (lunit X) Y).symm ≪⊗≫
    whiskerRightIso (pentRevShift X Y X Y) (((F ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (lunit X ⊗ₘ 𝟙 Y)) ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ assoc Y X Y) (whiskerLeftIso (assocInv X Y (X ⊗ Y))
      (whiskerRightIso ((assocInvNat F (𝟙 X) (𝟙 Y)).symm ≪≫ whiskerRightIso (tensorIdRight F X Y) (assocInv (unitObj B) X Y))
        (lunit X ⊗ₘ 𝟙 Y))) ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ assoc Y X Y) (whiskerLeftIso (assocInv X Y (X ⊗ Y))
      (whiskerLeftIso (F ⊗ₘ 𝟙 (X ⊗ Y)) (leftTwoUnitorAssocInv X Y))) ≪⊗≫
    Iso.refl _

/-- The word before: `a•_{X,Y⊗X,Y} ⊙ (f ⊗ U_Y) ⊙ (P ⊗ U_Y)`. -/
abbrev annihilationSrc : X ⊗ ((Y ⊗ X) ⊗ Y) ⟶ X ⊗ Y :=
  assocInv X (Y ⊗ X) Y ≫ (annihilation X Y F ⊗ₘ 𝟙 Y) ≫ (P ⊗ₘ 𝟙 Y)

/-- The word after: `(U_X ⊗ a_{Y,X,Y}) ⊙ (U_X ⊗ (U_Y ⊗ (P ⊗ U_Y))) ⊙ CA`. -/
abbrev annihilationTgt : X ⊗ ((Y ⊗ X) ⊗ Y) ⟶ X ⊗ Y :=
  (𝟙 X ⊗ₘ assoc Y X Y) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y))) ≫ annihilationEvent X Y F

/-- `κ°`'s route: `P` passes `f` on the strand (`sinkBottomPast F P ⁻¹`, i.e. (k9°)-(k11°) with the tensorators of `− ⊗ U_Y`), then
`a•` by its naturality, then the opening, then `a_{Y,X,Y}` under `U_X ⊗ −` by the naturality of `a`. -/
noncomputable def annihilationPassL : annihilationSrc X Y F P ⟶ annihilationTgt X Y F P :=
  𝟙 (annihilationSrc X Y F P) ⊗≫
    (assocInv X (Y ⊗ X) Y ◁ (tensorRightComp (annihilation X Y F) P Y).hom) ⊗≫
    (assocInv X (Y ⊗ X) Y ◁ (tensorFun B).map₂ ((sinkBottomPast F P).inv ×ₘ 𝟙 (𝟙 Y))) ⊗≫
    (assocInv X (Y ⊗ X) Y ◁ (tensorRightComp (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) (annihilation X Y F) Y).inv) ⊗≫
    ((assocInvNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y)).inv ▷ (annihilation X Y F ⊗ₘ 𝟙 Y)) ⊗≫
    ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ◁ (annihilationOpen X Y F).hom) ⊗≫
    (((tensorLeftComp X ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y) (assoc Y X Y)).hom ≫
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (assocNat (𝟙 Y) P (𝟙 Y)).hom) ≫
      (tensorLeftComp X (assoc Y X Y) (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y))).inv) ▷ annihilationEvent X Y F) ⊗≫
    𝟙 (annihilationTgt X Y F P)

/-- The generator's route: the opening, then `P ⊗ U_Y` passes the event `CA` (`sinkBottomPast F (P ⊗ U_Y) ⁻¹`). -/
noncomputable def annihilationPassR : annihilationSrc X Y F P ⟶ annihilationTgt X Y F P :=
  𝟙 (annihilationSrc X Y F P) ⊗≫ ((annihilationOpen X Y F).hom ▷ (P ⊗ₘ 𝟙 Y)) ⊗≫
    ((𝟙 X ⊗ₘ assoc Y X Y) ◁ (sinkBottomPast F (P ⊗ₘ 𝟙 Y)).inv) ⊗≫ 𝟙 (annihilationTgt X Y F P)

/-- **The opening of the annihilation is a modification in the block.** Along `P : X ⟶ X`, the opening
`annihilationOpen X Y F : a•_{X,Y⊗X,Y} ⊙ (f ⊗ U_Y) ≅ (U_X ⊗ a_{Y,X,Y}) ⊙ CA` satisfies the modification axiom
(`IsModif`, `Cattrace.Bicategory.ComponentModification`) from the square carrying `U_X ⊗ ((U_Y ⊗ P) ⊗ U_Y)` through
the word before (the naturality of `a•` at `(U, U_Y ⊗ P, U)` pasted with `sinkBottomPast F P` whiskered by `U_Y`,
`trComp₂₂`) to the square carrying it through the word after (`U_X ⊗ a_{(U,P,U)}` pasted with
`sinkBottomPast F (P ⊗ U_Y)`). Stage by stage, as `sinkRegroup_isModif_strand` for the sink regrouping: the tensorator
`tensorRightComp₃` (`tensorRightComp₃_whiskerNatRight_isModif`), `pentRevShift` (`pentRevShift_isModif` at
`(U_Y, P, U_Y)`, the unit constraint of `κ⁻` carried across by `assocInvNat_tensorIdLeft_strand`), the naturality of
`a•` at `(F, U, U)` (`IsModif.interchange` of `a•` at the square `(l;r⁻¹ at F, r;l⁻¹ at P, r;l⁻¹ at U_Y)`), the unit
constraint `tensorIdRight F X Y` (`IsModif.mapId` of `⊗` at `P ⊗ U_Y`), Stay's `λ`
(`leftTwoUnitorAssocInv_isModif_strand P (𝟙 Y)`); the `≪⊗≫` junctions are coherence (`bicategory`). -/
theorem annihilationOpen_isModif :
    IsModif (compNat (assocInvNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y)) (trComp₂₂ (sinkBottomPast F P) Y))
      (compNat (tlComp₂₂ X (assocNat (𝟙 Y) P (𝟙 Y))) (sinkBottomPast F (P ⊗ₘ 𝟙 Y)))
      (annihilationOpen X Y F).hom (annihilationOpen X Y F).hom := by
  rw [trComp₂₂_eq_whiskerNatRight, tlComp₂₂_eq_whiskerNatLeft]
  simp only [sinkBottomPast_eq_compNat]
  -- stage (1): the tensorator splitting `f ⊗ U_Y`, under `a•_{X,Y⊗X,Y}`
  have hA := (IsModif.symm (θ := tensorRightComp₃ (assocInv X Y X) (F ⊗ₘ 𝟙 X) (lunit X) Y)
      (θ' := tensorRightComp₃ (assocInv X Y X) (F ⊗ₘ 𝟙 X) (lunit X) Y)
      (tensorRightComp₃_whiskerNatRight_isModif (slotKappaInv X Y P) (blockInterchange F P) (lunitNat P)
        Y)).whiskerLeft (assocInvNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y))
  -- stage (2): `pentRevShift`, the unit constraint of `κ⁻` carried across it
  have hB₀ := (pentRevShift_isModif X (𝟙 Y) P (𝟙 Y)).postWhisker
    ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft X Y P) (Iso.refl (𝟙 Y))))
  rw [compNat_whiskerLeft, compNat_whiskerLeft, compNat_whiskerLeft, ← whiskerNatRight_whiskerLeftIso,
    assocInvNat_tensorIdLeft_strand, ← compNat_conj_middle] at hB₀
  have hB := hB₀.whiskerRight
    (compNat (whiskerNatRight (blockInterchange F P) (𝟙 Y)) (whiskerNatRight (lunitNat P) (𝟙 Y)))
  -- stage (3): the naturality of `a•` at `(F, U_X, U_Y)` along `(U, P, U_Y)`
  have hC : IsModif
      (compNat (postNat (tensorFun B) (Iso.prod (λ_ F ≪≫ (ρ_ F).symm)
          (postNat (tensorFun B) (Iso.prod (ρ_ P ≪≫ (λ_ P).symm) (ρ_ (𝟙 Y) ≪≫ (λ_ (𝟙 Y)).symm)))))
        (assocInvNat (𝟙 (unitObj B)) P (𝟙 Y)))
      (compNat (assocInvNat (𝟙 (X ⊗ Y)) P (𝟙 Y)) (whiskerNatRight (blockInterchange F P) (𝟙 Y)))
      (assocInvNat F (𝟙 X) (𝟙 Y)).hom (assocInvNat F (𝟙 X) (𝟙 Y)).hom := by
    have h := IsModif.interchange (assocEquiv B).inv
      (Iso.prod (λ_ F ≪≫ (ρ_ F).symm) (Iso.prod (ρ_ P ≪≫ (λ_ P).symm) (ρ_ (𝟙 Y) ≪≫ (λ_ (𝟙 Y)).symm)) :
        (𝟙 (X ⊗ Y) ×ₘ (P ×ₘ 𝟙 Y)) ≫ (F ×ₘ (𝟙 X ×ₘ 𝟙 Y)) ≅ (F ×ₘ (𝟙 X ×ₘ 𝟙 Y)) ≫ (𝟙 (unitObj B) ×ₘ (P ×ₘ 𝟙 Y)))
    rw [postNat_assocSource, postNat_assocTarget] at h
    rw [whiskerNatRight_eq_postNat, blockInterchange_eq_postNat]
    exact h
  -- the unit constraint `F ⊗ (U_X ⊗ U_Y) ≅ F ⊗ U_{X⊗Y}` along `(P, U_Y)`
  have hD : IsModif
      (postNat (tensorFun B) (Iso.prod (λ_ F ≪≫ (ρ_ F).symm)
        (postNat (tensorFun B) (Iso.prod (ρ_ P ≪≫ (λ_ P).symm) (ρ_ (𝟙 Y) ≪≫ (λ_ (𝟙 Y)).symm)))))
      (blockInterchange F (P ⊗ₘ 𝟙 Y)) (tensorIdRight F X Y).hom (tensorIdRight F X Y).hom := by
    have h := IsModif.map₂ (tensorFun B)
      ((IsModif.id (λ_ F ≪≫ (ρ_ F).symm)).prod (IsModif.mapId (tensorFun B) (P ×ₘ 𝟙 Y)))
    rw [idNat_prod] at h
    rw [blockInterchange_eq_postNat]
    exact h
  have hCD := IsModif.trans (A := (assocInvNat F (𝟙 X) (𝟙 Y)).symm) (A' := (assocInvNat F (𝟙 X) (𝟙 Y)).symm)
    (B := whiskerRightIso (tensorIdRight F X Y) (assocInv (unitObj B) X Y))
    (B' := whiskerRightIso (tensorIdRight F X Y) (assocInv (unitObj B) X Y))
    (IsModif.symm (θ := assocInvNat F (𝟙 X) (𝟙 Y)) (θ' := assocInvNat F (𝟙 X) (𝟙 Y)) hC)
    (hD.whiskerRight (assocInvNat (𝟙 (unitObj B)) P (𝟙 Y)))
  have hC' := ((hCD.whiskerRight (whiskerNatRight (lunitNat P) (𝟙 Y))).whiskerLeft
    (slotKappaInv X Y (P ⊗ₘ 𝟙 Y))).whiskerLeft (whiskerNatLeft (𝟙 X) (assocNat (𝟙 Y) P (𝟙 Y)))
  -- stage (4): Stay's `λ` for `a•`
  have hE := (((leftTwoUnitorAssocInv_isModif_strand P (𝟙 Y)).whiskerLeft
    (blockInterchange F (P ⊗ₘ 𝟙 Y))).whiskerLeft (slotKappaInv X Y (P ⊗ₘ 𝟙 Y))).whiskerLeft
    (whiskerNatLeft (𝟙 X) (assocNat (𝟙 Y) P (𝟙 Y)))
  unfold annihilationOpen
  refine IsModif.bicategoricalIsoComp hA ?_ (IsModif.bicategoricalIsoComp hB ?_
    (IsModif.bicategoricalIsoComp hC' ?_ (IsModif.bicategoricalIsoComp hE ?_ (IsModif.id _))))
  all_goals
    unfold IsModif
    simp only [compNat_hom, slotKappaInv, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

/-- **The opening of the annihilation is natural in the block.** Proof (DAG node
`lem_right_composite_opening_annihilation_natural`): `annihilationOpen_isModif` is the modification axiom
`x ◁ θ ≫ n'.hom = n.hom ≫ θ ▷ y` of the opening `θ` between the square `n` through the word before (`a•_{(U,U⊗P,U)}`
and `sinkBottomPast F P ⊗ U_Y`) and the square `n'` through the word after (`U_X ⊗ a_{(U,P,U)}` and
`sinkBottomPast F (P ⊗ U_Y)`); `κ°`'s route is `n⁻¹ ; (x ◁ θ) ; (U_X ⊗ a_{(U,P,U)}) ▷ CA` and the generator's route is
`(θ ▷ (P ⊗ U_Y)) ; (U_X ⊗ a) ◁ sinkBottomPast⁻¹`, so the two agree once the second half of `n'` is cancelled against
`sinkBottomPast⁻¹`. -/
theorem annihilationOpen_natural : annihilationPassL X Y F P = annihilationPassR X Y F P := by
  have H := (annihilationOpen_isModif X Y F P).eq
  have hK : (α_ _ _ _).inv ≫ (tlComp₂₂ X (assocNat (𝟙 Y) P (𝟙 Y))).hom ▷ annihilationEvent X Y F ≫
        (α_ _ _ _).hom =
      (compNat (tlComp₂₂ X (assocNat (𝟙 Y) P (𝟙 Y))) (sinkBottomPast F (P ⊗ₘ 𝟙 Y))).hom ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ assoc Y X Y) ◁ (sinkBottomPast F (P ⊗ₘ 𝟙 Y)).inv := by
    simp only [compNat_hom, annihilationEvent, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv,
      Category.comp_id]
  have hL : annihilationPassL X Y F P =
      (α_ _ _ _).inv ≫
        (compNat (assocInvNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y)) (trComp₂₂ (sinkBottomPast F P) Y)).inv ≫
        (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ◁ (annihilationOpen X Y F).hom ≫
        ((α_ _ _ _).inv ≫ (tlComp₂₂ X (assocNat (𝟙 Y) P (𝟙 Y))).hom ▷ annihilationEvent X Y F ≫
          (α_ _ _ _).hom) := by
    simp only [annihilationPassL, compNat, trComp₂₂, trWhisk, tlComp₂₂, tlWhisk, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom,
      PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
    bicategory
  have hR : annihilationPassR X Y F P =
      (α_ _ _ _).inv ≫ (annihilationOpen X Y F).hom ▷ (P ⊗ₘ 𝟙 Y) ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ assoc Y X Y) ◁ (sinkBottomPast F (P ⊗ₘ 𝟙 Y)).inv := by
    simp only [annihilationPassR]
    bicategory
  rw [hL, hR, hK, reassoc_of% H, Iso.inv_hom_id_assoc]

end MonoidalBicategory

end Cattrace
