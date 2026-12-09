import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22ATriv

/-!
# The associator's naturality cell at a trivialised letter, the other slots — region B3c, part 2b (generic lemmas, II)

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`, step 5 (B3c). `Shuffle22ATriv` treats the first slot of `a`
(face R4). Here the remaining shapes of the six `a`-naturality faces of Stay's axiom (5) at `I⁴`:

* `assocNat_triv_thd`: `f` in the third slot of `a`, inverse direction (face R5);
* `assocNat_triv_snd`: `f` in the second slot of `a` (faces R9, R10);
* `assocInvNat_triv_thd`: `f` in the third slot of `a•`, inverse direction (face R11);
* `assocInvNat_triv_fst`: `f` in the first slot of `a•` (face R12).

Each says: the pseudonaturality cell of `a` (or `a•`) at `f` and two identities, with the unit constraint of `⊗`, read between
the trivialisations of its two words (`⊗(…φ…) ; ι` composites, exactly the forms of `Shuffle22AtUnit`'s `trivUbU`, `trivUUb`,
`trivU₂b`, `trivbU₂`, `trivUUb'`, `trivbUU`), is the unitor glue of the associator letter. Proof as in `assocNat_triv_fst`:
Mathlib's `naturality_naturality` at `φ` and the unit laws `assocNat_id_id_id_hom`, `assocInvNat_id_id_id_hom`
(`Shuffle22ANat`), with the functoriality of `⊗` on 2-cells (`map₂_fst_comp_mapId`, `map₂_snd_comp_mapId`, …).

Conventions as in `Shuffle22AtUnit`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-! ### Functoriality of `⊗` on 2-cells against the unit constraints -/

/-- `⊗((A ; ι_{X,Y}), 𝟙) = ⊗(A, 𝟙) ; tensorIdLeft X Y 𝟙`. -/
theorem map₂_fst_comp_mapId {X Y Z : B} {s : X ⊗ Y ⟶ X ⊗ Y} (A : s ⟶ 𝟙 X ⊗ₘ 𝟙 Y) :
    (tensorFun B).map₂ ((A ≫ ((tensorFun B).mapId (X, Y)).hom) ×ₘ 𝟙 (𝟙 Z)) =
      (tensorFun B).map₂ (A ×ₘ 𝟙 (𝟙 Z)) ≫ (tensorIdLeft X Y (𝟙 Z)).hom := by
  simp only [tensorIdLeft, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- `⊗(𝟙, (A ; ι_{Y,Z})) = ⊗(𝟙, A) ; tensorIdRight 𝟙 Y Z`. -/
theorem map₂_snd_comp_mapId {X Y Z : B} {s : Y ⊗ Z ⟶ Y ⊗ Z} (A : s ⟶ 𝟙 Y ⊗ₘ 𝟙 Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (A ≫ ((tensorFun B).mapId (Y, Z)).hom)) =
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ A) ≫ (tensorIdRight (𝟙 X) Y Z).hom := by
  simp only [tensorIdRight, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- Naturality of `tensorIdLeft X Y s` in `s`. -/
theorem tensorIdLeft_hom_map₂_thd {X Y Z W : B} {s s' : Z ⟶ W} (η : s ⟶ s') :
    (tensorIdLeft X Y s).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (X ⊗ Y)) ×ₘ η) =
      (tensorFun B).map₂ (𝟙 (𝟙 X ⊗ₘ 𝟙 Y) ×ₘ η) ≫ (tensorIdLeft X Y s').hom := by
  simp only [tensorIdLeft, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- Naturality of `(tensorIdLeft X Y s)⁻¹` in `s`. -/
theorem tensorIdLeft_inv_map₂_thd {X Y Z W : B} {s s' : Z ⟶ W} (η : s ⟶ s') :
    (tensorIdLeft X Y s).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 X ⊗ₘ 𝟙 Y) ×ₘ η) =
      (tensorFun B).map₂ (𝟙 (𝟙 (X ⊗ Y)) ×ₘ η) ≫ (tensorIdLeft X Y s').inv := by
  simp only [tensorIdLeft, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
  rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- `(tensorIdRight f Y Z)⁻¹ ; ⊗(φ, 𝟙) ; tensorIdRight 𝟙 Y Z = ⊗(φ, 𝟙)` (the second factor's `ι` cancels). -/
theorem tensorIdRight_inv_map₂_hom_fst {X Y Z : B} {f : X ⟶ X} (φ : f ≅ 𝟙 X) :
    (tensorIdRight f Y Z).inv ≫ (tensorFun B).map₂ (φ.hom ×ₘ 𝟙 (𝟙 Y ⊗ₘ 𝟙 Z)) ≫ (tensorIdRight (𝟙 X) Y Z).hom =
      (tensorFun B).map₂ (φ.hom ×ₘ 𝟙 (𝟙 (Y ⊗ Z))) := by
  simp only [tensorIdRight, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv]
  rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-! ### The four shapes -/

/-- **Third slot of `a`, inverse direction (face R5):**
`(a_{(U,U,f)}⁻¹ ; (tensorIdLeft X Y f ▷ a)) ; ((⊗(𝟙,φ) ; ι_{X⊗Y,Z}) ▷ a) = (a ◁ (⊗(𝟙, ⊗(𝟙,φ) ; ι_{Y,Z}) ; ι_{X,Y⊗Z})) ; r° ; l°⁻¹`. -/
theorem assocNat_triv_thd {X Y Z : B} {f : Z ⟶ Z} (φ : f ≅ 𝟙 Z) :
    ((assocNat (𝟙 X) (𝟙 Y) f).inv ≫ (tensorIdLeft X Y f).hom ▷ assoc X Y Z) ≫
        ((tensorFun B).map₂ (𝟙 (𝟙 (X ⊗ Y)) ×ₘ φ.hom) ≫ ((tensorFun B).mapId (X ⊗ Y, Z)).hom) ▷ assoc X Y Z =
      assoc X Y Z ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ
            ((tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ φ.hom) ≫ ((tensorFun B).mapId (Y, Z)).hom)) ≫
          ((tensorFun B).mapId (X, Y ⊗ Z)).hom) ≫
        (ρ_ (assoc X Y Z)).hom ≫ (λ_ (assoc X Y Z)).inv := by
  have h := (assocEquiv B).hom.naturality_naturality (a := (X, Y, Z)) (b := (X, Y, Z))
    (f := 𝟙 X ×ₘ (𝟙 Y ×ₘ f)) (g := 𝟙 X ×ₘ (𝟙 Y ×ₘ 𝟙 Z)) (𝟙 (𝟙 X) ×ₘ (𝟙 (𝟙 Y) ×ₘ φ.hom))
  change (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ 𝟙 (𝟙 Y)) ×ₘ φ.hom) ▷ assoc X Y Z ≫
      (assocNat (𝟙 X) (𝟙 Y) (𝟙 Z)).hom =
    (assocNat (𝟙 X) (𝟙 Y) f).hom ≫
      assoc X Y Z ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ φ.hom)) at h
  rw [map₂_id_id, assocNat_id_id_id_hom] at h
  have h2 := (Iso.inv_comp_eq (assocNat (𝟙 X) (𝟙 Y) f)).mpr h
  rw [map₂_snd_comp_mapId]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [← h2]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  slice_rhs 8 9 => rw [whiskerLeft_inv_hom]
  simp only [Category.id_comp]
  slice_rhs 7 8 => rw [whiskerLeft_inv_hom]
  simp only [Category.id_comp]
  slice_rhs 6 7 => rw [Iso.inv_hom_id]
  simp only [Category.id_comp]
  slice_rhs 5 6 => rw [Iso.hom_inv_id]
  simp only [Category.comp_id]
  slice_lhs 2 3 => rw [← comp_whiskerRight, tensorIdLeft_hom_map₂_thd, comp_whiskerRight]
  simp only [Category.assoc]

/-- **Second slot of `a` (faces R9, R10):**
`a_{(U,f,U)} ; (a ◁ (⊗(𝟙, ⊗(φ,𝟙) ; ι_{Y,Z}) ; ι_{X,Y⊗Z})) = ((⊗(⊗(𝟙,φ) ; ι_{X,Y}, 𝟙) ; ι_{X⊗Y,Z}) ▷ a) ; l° ; r°⁻¹`. -/
theorem assocNat_triv_snd {X Y Z : B} {f : Y ⟶ Y} (φ : f ≅ 𝟙 Y) :
    (assocNat (𝟙 X) f (𝟙 Z)).hom ≫
        assoc X Y Z ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ
            ((tensorFun B).map₂ (φ.hom ×ₘ 𝟙 (𝟙 Z)) ≫ ((tensorFun B).mapId (Y, Z)).hom)) ≫
          ((tensorFun B).mapId (X, Y ⊗ Z)).hom) =
      ((tensorFun B).map₂ (((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ φ.hom) ≫ ((tensorFun B).mapId (X, Y)).hom) ×ₘ 𝟙 (𝟙 Z)) ≫
          ((tensorFun B).mapId (X ⊗ Y, Z)).hom) ▷ assoc X Y Z ≫
        (λ_ (assoc X Y Z)).hom ≫ (ρ_ (assoc X Y Z)).inv := by
  have h := (assocEquiv B).hom.naturality_naturality (a := (X, Y, Z)) (b := (X, Y, Z))
    (f := 𝟙 X ×ₘ (f ×ₘ 𝟙 Z)) (g := 𝟙 X ×ₘ (𝟙 Y ×ₘ 𝟙 Z)) (𝟙 (𝟙 X) ×ₘ (φ.hom ×ₘ 𝟙 (𝟙 Z)))
  change (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ φ.hom) ×ₘ 𝟙 (𝟙 Z)) ▷ assoc X Y Z ≫
      (assocNat (𝟙 X) (𝟙 Y) (𝟙 Z)).hom =
    (assocNat (𝟙 X) f (𝟙 Z)).hom ≫
      assoc X Y Z ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorFun B).map₂ (φ.hom ×ₘ 𝟙 (𝟙 Z))) at h
  rw [assocNat_id_id_id_hom] at h
  rw [map₂_snd_comp_mapId, map₂_fst_comp_mapId]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  slice_lhs 1 2 => rw [← h]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  slice_lhs 7 8 => rw [whiskerLeft_inv_hom]
  simp only [Category.id_comp]
  slice_lhs 6 7 => rw [whiskerLeft_inv_hom]
  simp only [Category.comp_id]

/-- **Third slot of `a•`, inverse direction (face R11):**
`((a• ◁ (tensorIdLeft X Y f)⁻¹) ; a•_{(U,U,f)}⁻¹) ; ((⊗(𝟙, ⊗(𝟙,φ) ; ι_{Y,Z}) ; ι_{X,Y⊗Z}) ▷ a•) = (a• ◁ (⊗(𝟙,φ) ; ι_{X⊗Y,Z})) ; r° ; l°⁻¹`. -/
theorem assocInvNat_triv_thd {X Y Z : B} {f : Z ⟶ Z} (φ : f ≅ 𝟙 Z) :
    (assocInv X Y Z ◁ (tensorIdLeft X Y f).inv ≫ (assocInvNat (𝟙 X) (𝟙 Y) f).inv) ≫
        ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ
            ((tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ φ.hom) ≫ ((tensorFun B).mapId (Y, Z)).hom)) ≫
          ((tensorFun B).mapId (X, Y ⊗ Z)).hom) ▷ assocInv X Y Z =
      assocInv X Y Z ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (X ⊗ Y)) ×ₘ φ.hom) ≫ ((tensorFun B).mapId (X ⊗ Y, Z)).hom) ≫
        (ρ_ (assocInv X Y Z)).hom ≫ (λ_ (assocInv X Y Z)).inv := by
  have h := (assocEquiv B).inv.naturality_naturality (a := (X, Y, Z)) (b := (X, Y, Z))
    (f := 𝟙 X ×ₘ (𝟙 Y ×ₘ f)) (g := 𝟙 X ×ₘ (𝟙 Y ×ₘ 𝟙 Z)) (𝟙 (𝟙 X) ×ₘ (𝟙 (𝟙 Y) ×ₘ φ.hom))
  change (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ φ.hom)) ▷ assocInv X Y Z ≫
      (assocInvNat (𝟙 X) (𝟙 Y) (𝟙 Z)).hom =
    (assocInvNat (𝟙 X) (𝟙 Y) f).hom ≫
      assocInv X Y Z ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ 𝟙 (𝟙 Y)) ×ₘ φ.hom) at h
  rw [map₂_id_id, assocInvNat_id_id_id_hom] at h
  have h2 := (Iso.inv_comp_eq (assocInvNat (𝟙 X) (𝟙 Y) f)).mpr h
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight] at h2
  rw [← cancel_mono ((λ_ (assocInv X Y Z)).hom ≫ (ρ_ (assocInv X Y Z)).inv ≫
    assocInv X Y Z ◁ ((tensorFun B).mapId (X ⊗ Y, Z)).inv ≫ assocInv X Y Z ◁ (tensorIdLeft X Y (𝟙 Z)).inv)]
  rw [map₂_snd_comp_mapId]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  slice_lhs 2 9 => rw [h2]
  slice_rhs 4 5 => rw [Iso.inv_hom_id]
  simp only [Category.id_comp]
  slice_rhs 3 4 => rw [Iso.hom_inv_id]
  simp only [Category.id_comp]
  slice_rhs 2 3 => rw [whiskerLeft_hom_inv]
  simp only [Category.id_comp]
  slice_lhs 1 2 => rw [← whiskerLeft_comp, tensorIdLeft_inv_map₂_thd, whiskerLeft_comp]

/-- **First slot of `a•` (face R12):**
`(((tensorIdRight f Y Z)⁻¹ ▷ a•) ; a•_{(f,U,U)}) ; (a• ◁ (⊗(⊗(φ,𝟙) ; ι_{X,Y}, 𝟙) ; ι_{X⊗Y,Z})) = ((⊗(φ,𝟙) ; ι_{X,Y⊗Z}) ▷ a•) ; l° ; r°⁻¹`. -/
theorem assocInvNat_triv_fst {X Y Z : B} {f : X ⟶ X} (φ : f ≅ 𝟙 X) :
    ((tensorIdRight f Y Z).inv ▷ assocInv X Y Z ≫ (assocInvNat f (𝟙 Y) (𝟙 Z)).hom) ≫
        assocInv X Y Z ◁ ((tensorFun B).map₂
            (((tensorFun B).map₂ (φ.hom ×ₘ 𝟙 (𝟙 Y)) ≫ ((tensorFun B).mapId (X, Y)).hom) ×ₘ 𝟙 (𝟙 Z)) ≫
          ((tensorFun B).mapId (X ⊗ Y, Z)).hom) =
      ((tensorFun B).map₂ (φ.hom ×ₘ 𝟙 (𝟙 (Y ⊗ Z))) ≫ ((tensorFun B).mapId (X, Y ⊗ Z)).hom) ▷ assocInv X Y Z ≫
        (λ_ (assocInv X Y Z)).hom ≫ (ρ_ (assocInv X Y Z)).inv := by
  have h := (assocEquiv B).inv.naturality_naturality (a := (X, Y, Z)) (b := (X, Y, Z))
    (f := f ×ₘ (𝟙 Y ×ₘ 𝟙 Z)) (g := 𝟙 X ×ₘ (𝟙 Y ×ₘ 𝟙 Z)) (φ.hom ×ₘ (𝟙 (𝟙 Y) ×ₘ 𝟙 (𝟙 Z)))
  change (tensorFun B).map₂ (φ.hom ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ 𝟙 (𝟙 Z))) ▷ assocInv X Y Z ≫
      (assocInvNat (𝟙 X) (𝟙 Y) (𝟙 Z)).hom =
    (assocInvNat f (𝟙 Y) (𝟙 Z)).hom ≫
      assocInv X Y Z ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (φ.hom ×ₘ 𝟙 (𝟙 Y)) ×ₘ 𝟙 (𝟙 Z)) at h
  rw [map₂_id_id, assocInvNat_id_id_id_hom] at h
  rw [map₂_fst_comp_mapId]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  slice_lhs 2 3 => rw [← h]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  slice_lhs 8 9 => rw [whiskerLeft_inv_hom]
  simp only [Category.id_comp]
  slice_lhs 7 8 => rw [whiskerLeft_inv_hom]
  simp only [Category.comp_id]
  slice_lhs 1 3 => rw [← comp_whiskerRight, ← comp_whiskerRight, tensorIdRight_inv_map₂_hom_fst]
  simp only [Category.assoc]

end Cattrace.MonoidalBicategory
