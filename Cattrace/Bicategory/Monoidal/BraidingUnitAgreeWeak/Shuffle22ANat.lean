import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22Refs
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.AutClassTransportRel

/-!
# The associator's naturality cells at identity 1-cells, and the `a`-naturality faces of (5) at `I⁴` — region B3c, part 2b

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`, step 5 (B3c), second part (b). The faces R4, R5, R9–R12 of Stay's axiom
(5) at `I⁴` are the pseudonaturality cells `a_{(b,U,U)}`, `a_{(U,U,b)}⁻¹`, `a_{(U,b,U)}`, `a_{(U,b,U)}⁻¹`, `a^•_{(U,U,b)}⁻¹`, `a^•_{(b,U,U)}` of the
associator at triples with one braiding letter `b = b_{I,I}` and the unit constraints `tensorIdLeft/Right` of `⊗`. Read with the
β-references of `Shuffle22Refs` (the braiding letters trivialised by `β : b ≅ U`) their classes are classes of PURE unit constraints:
by Mathlib's `StrongTrans.naturality_naturality` of `a` at the 2-cell `β`, the cell at `(b,U,U)` is the cell at `(U₂,U,U)` conjugated by
`(β⊗U)⊗U` and `β⊗(U⊗U)`, and by `StrongTrans.naturality_id` the cell at a triple of identities is the unit constraint of the source
pseudofunctor `⊗∘(⊗×1)` against that of the target `⊗∘(1×⊗)` — `tensorIdLeft X Y U_Z ; ι_{X⊗Y,Z}` against `tensorIdRight U_X Y Z ; ι_{X,Y⊗Z}`
(`assocNat_id_id_id_hom`, `assocInvNat_id_id_id_hom`, over `MonoidalBicategoryStruct`: the weak twins of the quasistrict
`assocInvNat_id_id_id` of `SlotUnitForms`). Those constraints are exactly the `ι`'s inside the references `trivbUU`, `trivbU₂`, …, so the
face classes vanish — the "(J)-type" prediction of PLAN.md §9.0.3/§11.5 verified face by face.

Conventions as in `Shuffle22AtUnit`; `F := assocSource`, `G := assocTarget` (`Cattrace.Bicategory.Monoidal.Struct`).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The unit constraint of the source pseudofunctor `⊗∘(⊗×1)` of the associator at `(X, Y, Z)` is
`tensorIdLeft X Y U_Z ; ι_{X⊗Y,Z}` (`Pseudofunctor.comp_mapId` twice; the strict rebracketing contributes `⊗(eqToHom rfl) = 𝟙`). -/
theorem assocSource_mapId_hom (X Y Z : B) :
    ((assocSource B (tensorFun B)).mapId (X, Y, Z)).hom =
      (tensorIdLeft X Y (𝟙 Z)).hom ≫ ((tensorFun B).mapId (X ⊗ Y, Z)).hom := by
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapId (X, Y, Z)) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    rfl
  simp only [Pseudofunctor.comp_mapId]
  rw [e]
  erw [Iso.trans_hom, Iso.trans_hom, Iso.refl_hom, Category.id_comp]
  rfl

/-- The unit constraint of the target pseudofunctor `⊗∘(1×⊗)` of the associator at `(X, Y, Z)` is
`tensorIdRight U_X Y Z ; ι_{X,Y⊗Z}` (as the same term). -/
theorem assocTarget_mapId_hom (X Y Z : B) :
    ((assocTarget B (tensorFun B)).mapId (X, Y, Z)).hom =
      (tensorIdRight (𝟙 X) Y Z).hom ≫ ((tensorFun B).mapId (X, Y ⊗ Z)).hom :=
  rfl

/-- The inverse of the target's unit constraint, as the same term. -/
theorem assocTarget_mapId_inv (X Y Z : B) :
    ((assocTarget B (tensorFun B)).mapId (X, Y, Z)).inv =
      ((tensorFun B).mapId (X, Y ⊗ Z)).inv ≫ (tensorIdRight (𝟙 X) Y Z).inv :=
  rfl

/-- The source's unit constraint as an isomorphism: `tensorIdLeft X Y U_Z ≪≫ ι_{X⊗Y,Z}`. -/
theorem assocSource_mapId_eq (X Y Z : B) :
    (assocSource B (tensorFun B)).mapId (X, Y, Z) = tensorIdLeft X Y (𝟙 Z) ≪≫ (tensorFun B).mapId (X ⊗ Y, Z) :=
  Iso.ext (assocSource_mapId_hom X Y Z)

/-- The inverse of the source's unit constraint: `ι_{X⊗Y,Z}⁻¹ ; tensorIdLeft X Y U_Z⁻¹`. -/
theorem assocSource_mapId_inv (X Y Z : B) :
    ((assocSource B (tensorFun B)).mapId (X, Y, Z)).inv =
      ((tensorFun B).mapId (X ⊗ Y, Z)).inv ≫ (tensorIdLeft X Y (𝟙 Z)).inv := by
  rw [assocSource_mapId_eq, Iso.trans_inv]

/-- **The associator's naturality cell at a triple of identity 1-cells** (Mathlib's `StrongTrans.naturality_id_hom` of `a`, the
constraints of its source and target written out): `a_{(U_X,U_Y,U_Z)} = (ι^F ▷ a) ; l° ; r°⁻¹ ; (a ◁ ι^G⁻¹)` with
`ι^F = tensorIdLeft X Y U_Z ; ι_{X⊗Y,Z}` and `ι^G = tensorIdRight U_X Y Z ; ι_{X,Y⊗Z}`. -/
theorem assocNat_id_id_id_hom (X Y Z : B) :
    (assocNat (𝟙 X) (𝟙 Y) (𝟙 Z)).hom =
      ((tensorIdLeft X Y (𝟙 Z)).hom ≫ ((tensorFun B).mapId (X ⊗ Y, Z)).hom) ▷ assoc X Y Z ≫
        (λ_ (assoc X Y Z)).hom ≫ (ρ_ (assoc X Y Z)).inv ≫
        assoc X Y Z ◁ (((tensorFun B).mapId (X, Y ⊗ Z)).inv ≫ (tensorIdRight (𝟙 X) Y Z).inv) := by
  have h := (assocEquiv B).hom.naturality_id_hom (X, Y, Z)
  rw [assocSource_mapId_hom, assocTarget_mapId_inv] at h
  exact h

/-- **The naturality cell of the adjoint inverse `a^•` at a triple of identity 1-cells** (`naturality_id_hom` of `(assocEquiv B).inv`,
whose source is `⊗∘(1×⊗)` and target `⊗∘(⊗×1)`): `a^•_{(U_X,U_Y,U_Z)} = (ι^G ▷ a^•) ; l° ; r°⁻¹ ; (a^• ◁ ι^F⁻¹)`. -/
theorem assocInvNat_id_id_id_hom (X Y Z : B) :
    (assocInvNat (𝟙 X) (𝟙 Y) (𝟙 Z)).hom =
      ((tensorIdRight (𝟙 X) Y Z).hom ≫ ((tensorFun B).mapId (X, Y ⊗ Z)).hom) ▷ assocInv X Y Z ≫
        (λ_ (assocInv X Y Z)).hom ≫ (ρ_ (assocInv X Y Z)).inv ≫
        assocInv X Y Z ◁ (((tensorFun B).mapId (X ⊗ Y, Z)).inv ≫ (tensorIdLeft X Y (𝟙 Z)).inv) := by
  have h := (assocEquiv B).inv.naturality_id_hom (X, Y, Z)
  rw [assocTarget_mapId_hom, assocSource_mapId_inv] at h
  exact h

end Cattrace.MonoidalBicategory
