import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCore
import Cattrace.Bicategory.ComponentModification
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Cattrace.Bicategory.StrongTransWhisker

/-!
# A pseudofunctor carries a passenger route to the passenger route of the images (abstract, any pseudofunctor)

Proved, no `sorry`, for an ARBITRARY pseudofunctor `F : C ⥤ᵖ D` of bicategories (proved by SHEAF G4 hand PS, 2026-12-02). Companion
of `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCore`. A ROUTE in `C` is an isomorphism `χ : r_z ≅ b_z ⊙ r` (the word `r_z`
gives up the passenger letter `b_z`). `F` carries it to `F r_z ≅ F b_z ⊙ F r` (`F` on the 2-cell, then the composition constraint);
when the words `r_z`, `r` are composites, their images are SPLIT into letters by composition constraints `σ_z : F r_z ≅ r_z'`,
`σ : F r ≅ r'`, and the route between the split words is `splitRoute F χ σ_z σ`. It is compatible with the three ways a route is built:

* `splitRoute_passCross`: one more crossing — `Passenger.passCross a' k_z χ` goes to `Passenger.passCross (F a') (postNat F k_z) …`
  (the crossing cell carried through `F`: the landed `Cattrace.postNat`, `Cattrace/Bicategory/ComponentModification.lean`);
* `splitRoute_whiskerRight`, `splitRoute_whiskerRight₀`: a route followed by a letter `n` that it does not touch;
* `map₂_passTail_split`: the merge with a box letter `b_N` when the merged letter is the composite `b_N ⊙ b_z` itself.

**Proof.** The pseudofunctor's compatibility with whiskering and the associator (Mathlib's `map₂_whisker_left`,
`map₂_whisker_right`, `map₂_associator`), cancellation of the composition constraints, and one interchange.

**Source.** No document states it; it is the agents' bookkeeping. **Use.** `F = − ⊗ U_W`
(`Cattrace.MonoidalBicategory.tensorRight W`), in later modules of G4's direct route for the weak big square.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace Cattrace.Passenger

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : C ⥤ᵖ D)

/-- The image of a route `χ : r_z ≅ b_z ⊙ r` under `F`, between given splittings `σ_z`, `σ` of the images of the two words. -/
def splitRoute {W Y : C} {bz : W ⟶ W} {r rz : W ⟶ Y} (χ : rz ≅ bz ≫ r) {rz' r' : F.obj W ⟶ F.obj Y}
    (σz : F.map rz ≅ rz') (σ : F.map r ≅ r') : rz' ≅ F.map bz ≫ r' :=
  σz.symm ≪≫ F.map₂Iso χ ≪≫ F.mapComp bz r ≪≫ whiskerLeftIso (F.map bz) σ

/-- `F` on a crossing, unsplit: cancellation of the composition constraints. -/
theorem map₂_passCross {V' W Y : C} (a' : V' ⟶ W) {bz : W ⟶ W} {bz' : V' ⟶ V'} (kz : a' ≫ bz ≅ bz' ≫ a')
    {r rz : W ⟶ Y} (χ : rz ≅ bz ≫ r) :
    F.map₂ (passCross a' kz χ).hom ≫ (F.mapComp bz' (a' ≫ r)).hom ≫ F.map bz' ◁ (F.mapComp a' r).hom =
      (F.mapComp a' rz).hom ≫ F.map a' ◁ (F.map₂ χ.hom ≫ (F.mapComp bz r).hom) ≫ (α_ _ _ _).inv ≫
        (postNat F kz).hom ▷ F.map r ≫ (α_ _ _ _).hom := by
  simp only [passCross, postNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, Pseudofunctor.map₂_associator_inv, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_comp, comp_whiskerRight, whiskerLeft_inv_hom, Category.comp_id]

/-- **A pseudofunctor carries a crossing to the crossing of the images**, between the split words. -/
theorem splitRoute_passCross {V' W Y : C} (a' : V' ⟶ W) {bz : W ⟶ W} {bz' : V' ⟶ V'} (kz : a' ≫ bz ≅ bz' ≫ a')
    {r rz : W ⟶ Y} (χ : rz ≅ bz ≫ r) {rz' r' : F.obj W ⟶ F.obj Y} (σz : F.map rz ≅ rz') (σ : F.map r ≅ r') :
    splitRoute F (passCross a' kz χ) (F.mapComp a' rz ≪≫ whiskerLeftIso (F.map a') σz)
        (F.mapComp a' r ≪≫ whiskerLeftIso (F.map a') σ) =
      passCross (F.map a') (postNat F kz) (splitRoute F χ σz σ) := by
  have h := map₂_passCross F a' kz χ
  ext
  simp only [splitRoute, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    PrelaxFunctor.map₂Iso_hom]
  calc _ = 𝟙 _ ⊗≫ F.map a' ◁ σz.inv ⊗≫ ((F.mapComp a' rz).inv ≫ (F.map₂ (passCross a' kz χ).hom ≫
            (F.mapComp bz' (a' ≫ r)).hom ≫ F.map bz' ◁ (F.mapComp a' r).hom)) ⊗≫ F.map bz' ◁ (F.map a' ◁ σ.hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ F.map a' ◁ σz.inv ⊗≫ F.map a' ◁ (F.map₂ χ.hom ≫ (F.mapComp bz r).hom) ⊗≫
          ((postNat F kz).hom ▷ F.map r ≫ (F.map bz' ≫ F.map a') ◁ σ.hom) ⊗≫ 𝟙 _ := by
        rw [h, Iso.inv_hom_id_assoc]
        bicategory
    _ = 𝟙 _ ⊗≫ F.map a' ◁ σz.inv ⊗≫ F.map a' ◁ (F.map₂ χ.hom ≫ (F.mapComp bz r).hom) ⊗≫
          ((F.map a' ≫ F.map bz) ◁ σ.hom ≫ (postNat F kz).hom ▷ r') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        simp only [passCross, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
          PrelaxFunctor.map₂Iso_hom]
        bicategory

/-- `F` on a route followed by an untouched letter, unsplit. -/
theorem map₂_route_whiskerRight {W Y Y' : C} {bz : W ⟶ W} {r rz : W ⟶ Y} (χ : rz ≅ bz ≫ r) (n : Y ⟶ Y') :
    F.map₂ (χ.hom ▷ n ≫ (α_ bz r n).hom) ≫ (F.mapComp bz (r ≫ n)).hom ≫ F.map bz ◁ (F.mapComp r n).hom =
      (F.mapComp rz n).hom ≫ (F.map₂ χ.hom ≫ (F.mapComp bz r).hom) ▷ F.map n ≫ (α_ _ _ _).hom := by
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator, Category.assoc,
    Iso.inv_hom_id_assoc, comp_whiskerRight, whiskerLeft_inv_hom, Category.comp_id]

/-- **A route followed by a letter `n` it does not touch**, between the split words. -/
theorem splitRoute_whiskerRight {W Y Y' : C} {bz : W ⟶ W} {r rz : W ⟶ Y} (χ : rz ≅ bz ≫ r) (n : Y ⟶ Y')
    {rz' r' : F.obj W ⟶ F.obj Y} (σz : F.map rz ≅ rz') (σ : F.map r ≅ r') :
    splitRoute F (whiskerRightIso χ n ≪≫ α_ bz r n) (F.mapComp rz n ≪≫ whiskerRightIso σz (F.map n))
        (F.mapComp r n ≪≫ whiskerRightIso σ (F.map n)) =
      whiskerRightIso (splitRoute F χ σz σ) (F.map n) ≪≫ α_ (F.map bz) r' (F.map n) := by
  have h := map₂_route_whiskerRight F χ n
  ext
  simp only [splitRoute, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom]
  calc _ = 𝟙 _ ⊗≫ σz.inv ▷ F.map n ⊗≫ ((F.mapComp rz n).inv ≫ (F.map₂ (χ.hom ▷ n ≫ (α_ bz r n).hom) ≫
            (F.mapComp bz (r ≫ n)).hom ≫ F.map bz ◁ (F.mapComp r n).hom)) ⊗≫ F.map bz ◁ (σ.hom ▷ F.map n) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [h, Iso.inv_hom_id_assoc]
        bicategory

/-- `splitRoute_whiskerRight` when the two words are single letters (no splitting below). -/
theorem splitRoute_whiskerRight₀ {W Y Y' : C} {bz : W ⟶ W} {r rz : W ⟶ Y} (χ : rz ≅ bz ≫ r) (n : Y ⟶ Y') :
    splitRoute F (whiskerRightIso χ n ≪≫ α_ bz r n) (F.mapComp rz n) (F.mapComp r n) =
      whiskerRightIso (F.map₂Iso χ ≪≫ F.mapComp bz r) (F.map n) ≪≫ α_ (F.map bz) (F.map r) (F.map n) := by
  have h := map₂_route_whiskerRight F χ n
  ext
  simp only [splitRoute, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom]
  rw [h, Iso.inv_hom_id_assoc]

/-- `F` on the merge with the box letter, unsplit. -/
theorem map₂_passTail_refl {V W Y : C} (bN : V ⟶ W) {bz : W ⟶ W} {r rz : W ⟶ Y} (χ : rz ≅ bz ≫ r) :
    F.map₂ (bN ◁ χ.hom ≫ (α_ bN bz r).inv) ≫ (F.mapComp (bN ≫ bz) r).hom =
      (F.mapComp bN rz).hom ≫ F.map bN ◁ (F.map₂ χ.hom ≫ (F.mapComp bz r).hom) ≫ (α_ _ _ _).inv ≫
        (F.mapComp bN bz).inv ▷ F.map r := by
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_associator_inv, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, whiskerLeft_comp, Category.comp_id]

/-- **`F` on the merge of the passenger with the box letter `b_N`** (the merged letter being `b_N ⊙ b_z`), between the split words:
the 2-cell `b_N ◁ χ ; a⁻¹ : b_N ⊙ r_z ≅ (b_N ⊙ b_z) ⊙ r` goes to `Passenger.passTail (F b_N) (F_{b_N,b_z})⁻¹` of the split route. -/
theorem map₂_passTail_split {V W Y : C} (bN : V ⟶ W) {bz : W ⟶ W} {r rz : W ⟶ Y} (χ : rz ≅ bz ≫ r)
    {rz' r' : F.obj W ⟶ F.obj Y} (σz : F.map rz ≅ rz') (σ : F.map r ≅ r') :
    F.map₂ (whiskerLeftIso bN χ ≪≫ (α_ bN bz r).symm).hom ≫
        (F.mapComp (bN ≫ bz) r ≪≫ whiskerLeftIso (F.map (bN ≫ bz)) σ).hom =
      (F.mapComp bN rz ≪≫ whiskerLeftIso (F.map bN) σz).hom ≫
        (passTail (F.map bN) (F.mapComp bN bz).symm (splitRoute F χ σz σ)).hom := by
  have h := map₂_passTail_refl F bN χ
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  calc _ = (F.map₂ (bN ◁ χ.hom ≫ (α_ bN bz r).inv) ≫ (F.mapComp (bN ≫ bz) r).hom) ≫ F.map (bN ≫ bz) ◁ σ.hom := by
        rw [Category.assoc]
    _ = 𝟙 _ ⊗≫ (F.mapComp bN rz).hom ⊗≫ F.map bN ◁ (F.map₂ χ.hom ≫ (F.mapComp bz r).hom) ⊗≫
          ((F.mapComp bN bz).inv ▷ F.map r ≫ F.map (bN ≫ bz) ◁ σ.hom) ⊗≫ 𝟙 _ := by
        rw [h]
        bicategory
    _ = 𝟙 _ ⊗≫ (F.mapComp bN rz).hom ⊗≫ F.map bN ◁ (F.map₂ χ.hom ≫ (F.mapComp bz r).hom) ⊗≫
          ((F.map bN ≫ F.map bz) ◁ σ.hom ≫ (F.mapComp bN bz).inv ▷ r') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (F.mapComp bN rz).hom ⊗≫ F.map bN ◁ (σz.hom ≫ σz.inv) ⊗≫
          F.map bN ◁ (F.map₂ χ.hom ≫ (F.mapComp bz r).hom) ⊗≫
          ((F.map bN ≫ F.map bz) ◁ σ.hom ≫ (F.mapComp bN bz).inv ▷ r') ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = _ := by
        simp only [passTail, splitRoute, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
          PrelaxFunctor.map₂Iso_hom]
        bicategory

end Cattrace.Passenger
