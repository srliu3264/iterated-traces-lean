import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22ANat

/-!
# The associator's naturality cell at a trivialised letter — region B3c, part 2b (generic lemmas)

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`, step 5 (B3c). For an endo-1-cell `f : X ⟶ X` with a trivialisation
`φ : f ≅ U_X` (for the faces of (5) at `I⁴`: `f = b_{I,I}`, `φ = β`), the pseudonaturality cell of the associator at a triple with `f` in
one slot and identities in the others, followed by the unit constraint `tensorIdLeft/Right` of `⊗` as in the faces R4, R5, R9–R12, and
read between the `φ`-trivialisations of the two words (`⊗(⊗(φ,𝟙),𝟙) ; tensorIdLeft ; ι` before, `⊗(φ,𝟙) ; ι` after, etc.), is the
unitor glue `l° ; r°⁻¹` of `a`: Mathlib's `naturality_naturality` of `a` at `φ` moves the cell to the identity triple, where
`assocNat_id_id_id_hom` identifies it with the unit constraints of `⊗∘(⊗×1)` and `⊗∘(1×⊗)`, which are exactly the `ι`'s of the
trivialisations. Hence (part 2c) the classes of the six `a`-naturality faces are zero w.r.t. the β-references of `Shuffle22Refs`.

Conventions as in `Shuffle22AtUnit`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `⊗` on 2-cells of `B × B`: `⊗(𝟙,𝟙) = 𝟙`. -/
theorem map₂_id_id (Y Z : B) : (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ 𝟙 (𝟙 Z)) = 𝟙 (𝟙 Y ⊗ₘ 𝟙 Z) :=
  (tensorFun B).map₂_id (𝟙 Y ×ₘ 𝟙 Z)

/-- The three middle cells on the target side of the first-slot face: `⊗(φ⁻¹,𝟙) ; tensorIdRight f Y Z ; ⊗(φ,𝟙) = tensorIdRight U_X Y Z`
(functoriality of `⊗` on 2-cells, componentwise). -/
theorem map₂_inv_tensorIdRight_hom_fst {X Y Z : B} {f : X ⟶ X} (φ : f ≅ 𝟙 X) :
    (tensorFun B).map₂ (φ.inv ×ₘ 𝟙 (𝟙 Y ⊗ₘ 𝟙 Z)) ≫ (tensorIdRight f Y Z).hom ≫
        (tensorFun B).map₂ (φ.hom ×ₘ 𝟙 (𝟙 (Y ⊗ Z))) =
      (tensorIdRight (𝟙 X) Y Z).hom := by
  simp only [tensorIdRight, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- **The `a`-naturality cell at `(f, U_Y, U_Z)` with `tensorIdRight`, read between the `φ`-trivialisations, is `l° ; r°⁻¹`:**
`(a_{(f,U,U)} ; (a ◁ tensorIdRight f Y Z)) ; (a ◁ (⊗(φ,𝟙) ; ι_{X,Y⊗Z})) = ((⊗(⊗(φ,𝟙),𝟙) ; tensorIdLeft X Y U_Z ; ι_{X⊗Y,Z}) ▷ a) ; l° ; r°⁻¹`.
The shape of face R4 of Stay's axiom (5) at `I⁴` (`f = b_{I,I}`, `φ = β`, `X = I⊗I`, `Y = Z = I`). -/
theorem assocNat_triv_fst {X Y Z : B} {f : X ⟶ X} (φ : f ≅ 𝟙 X) :
    ((assocNat f (𝟙 Y) (𝟙 Z)).hom ≫ assoc X Y Z ◁ (tensorIdRight f Y Z).hom) ≫
        assoc X Y Z ◁ ((tensorFun B).map₂ (φ.hom ×ₘ 𝟙 (𝟙 (Y ⊗ Z))) ≫ ((tensorFun B).mapId (X, Y ⊗ Z)).hom) =
      ((tensorFun B).map₂ ((tensorFun B).map₂ (φ.hom ×ₘ 𝟙 (𝟙 Y)) ×ₘ 𝟙 (𝟙 Z)) ≫
          (tensorIdLeft X Y (𝟙 Z)).hom ≫ ((tensorFun B).mapId (X ⊗ Y, Z)).hom) ▷ assoc X Y Z ≫
        (λ_ (assoc X Y Z)).hom ≫ (ρ_ (assoc X Y Z)).inv := by
  have h := (assocEquiv B).hom.naturality_naturality (a := (X, Y, Z)) (b := (X, Y, Z))
    (f := f ×ₘ (𝟙 Y ×ₘ 𝟙 Z)) (g := 𝟙 X ×ₘ (𝟙 Y ×ₘ 𝟙 Z)) (φ.hom ×ₘ (𝟙 (𝟙 Y) ×ₘ 𝟙 (𝟙 Z)))
  change (tensorFun B).map₂ ((tensorFun B).map₂ (φ.hom ×ₘ 𝟙 (𝟙 Y)) ×ₘ 𝟙 (𝟙 Z)) ▷ assoc X Y Z ≫
      (assocNat (𝟙 X) (𝟙 Y) (𝟙 Z)).hom =
    (assocNat f (𝟙 Y) (𝟙 Z)).hom ≫
      assoc X Y Z ◁ (tensorFun B).map₂ (φ.hom ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ 𝟙 (𝟙 Z))) at h
  rw [map₂_id_id, assocNat_id_id_id_hom] at h
  have h2 : (assocNat f (𝟙 Y) (𝟙 Z)).hom =
      ((tensorFun B).map₂ ((tensorFun B).map₂ (φ.hom ×ₘ 𝟙 (𝟙 Y)) ×ₘ 𝟙 (𝟙 Z)) ▷ assoc X Y Z ≫
        ((tensorIdLeft X Y (𝟙 Z)).hom ≫ ((tensorFun B).mapId (X ⊗ Y, Z)).hom) ▷ assoc X Y Z ≫
          (λ_ (assoc X Y Z)).hom ≫ (ρ_ (assoc X Y Z)).inv ≫
          assoc X Y Z ◁ (((tensorFun B).mapId (X, Y ⊗ Z)).inv ≫ (tensorIdRight (𝟙 X) Y Z).inv)) ≫
        (whiskerLeftIso (assoc X Y Z)
          ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (𝟙 Y ⊗ₘ 𝟙 Z))))).inv := by
    rw [Iso.eq_comp_inv]
    simpa only [whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom] using h.symm
  rw [h2]
  simp only [whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  slice_lhs 8 10 => rw [← whiskerLeft_comp, ← whiskerLeft_comp, map₂_inv_tensorIdRight_hom_fst]
  slice_lhs 7 8 => rw [whiskerLeft_inv_hom]
  simp only [Category.id_comp]
  slice_lhs 6 7 => rw [whiskerLeft_inv_hom]
  simp only [Category.comp_id]

end Cattrace.MonoidalBicategory
