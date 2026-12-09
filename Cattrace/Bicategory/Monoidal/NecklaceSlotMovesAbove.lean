import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves

/-!
# The sink move (B5) across a bare crossing, one strand between

`sinkAcrossCrossAbove₀`, the companion of `sinkAcrossCrossBottom₀` of `NecklaceSlotMoves`: a sink `F` on the two strands
above the single strand `w` of the braided bundle `w ⊗ (y₁ ⊗ y₂)`, with nothing stacked above the crossing (the crossing is
`b_{z,w}` itself), fires after the crossing `b_{z, w ⊗ (y₁ ⊗ y₂)}` instead, where it is the necklace sink on the pair nested
under `w` with the rest `z`. It is `sinkAcrossCrossAbove` of `NecklaceSinkMoves` with an empty rest: the pseudonaturality of
`b` at `(U_z, (U_w ⊗ F) ⊙ R_w)` and the regrouping `topPairSinkUnregroup` of the top-pair sink with one strand appended on the
right (the tensorator, Stay's `μ_{w,z}`, the naturality of `a` at `(U, F, U)`, the unit of `a`). The left core of the right
identity of `lem_gamma1_slot_R_eq` (`ThreeFoldTwistingGamma1SlotREq`) uses it.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- A top-pair sink `(U_w ⊗ F) ⊙ R_w` on `w ⊗ (y₁ ⊗ y₂)` with the strand `z` appended on the right is the necklace sink on
the pair nested under `w` with the rest `z`, after the associators `a_{w,y₁⊗y₂,z} ⊙ (U_w ⊗ a_{y₁,y₂,z})`:
`((U_w ⊗ F) ⊙ R_w) ⊗ U_z ≅ (a ⊙ (U_w ⊗ a)) ⊙ (U_w ⊗ (a• ⊙ (F ⊗ U_z) ⊙ L_z))` (the tensorator, Stay's `μ_{w,z}`
(`middleTwoUnitor`), the naturality of `a` at `(U_w, F, U_z)`, the unit of `a_{y₁,y₂,z}`). -/
def topPairSinkUnregroup {y₁ y₂ : B} (w : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) (z : B) :
    ((𝟙 w ⊗ₘ F) ≫ runit w) ⊗ₘ 𝟙 z ≅
      (assoc w (y₁ ⊗ y₂) z ≫ (𝟙 w ⊗ₘ assoc y₁ y₂ z)) ≫ (𝟙 w ⊗ₘ (assocInv y₁ y₂ z ≫ (F ⊗ₘ 𝟙 z) ≫ lunit z)) :=
  (tensorRightComp (𝟙 w ⊗ₘ F) (runit w) z).symm ≪⊗≫
    whiskerLeftIso ((𝟙 w ⊗ₘ F) ⊗ₘ 𝟙 z) (middleTwoUnitor w z) ≪⊗≫
    whiskerRightIso (assocNat (𝟙 w) F (𝟙 z)) (𝟙 w ⊗ₘ lunit z) ≪⊗≫
    whiskerLeftIso (assoc w (y₁ ⊗ y₂) z) (tensorLeftComp w (F ⊗ₘ 𝟙 z) (lunit z) ≪≫
      tlWhisk w ((λ_ ((F ⊗ₘ 𝟙 z) ≫ lunit z)).symm ≪≫
        whiskerRightIso (assocUnit y₁ y₂ z) ((F ⊗ₘ 𝟙 z) ≫ lunit z) ≪≫ α_ _ _ _) ≪≫
      (tensorLeftComp w (assoc y₁ y₂ z) (assocInv y₁ y₂ z ≫ (F ⊗ₘ 𝟙 z) ≫ lunit z)).symm) ≪⊗≫ Iso.refl _

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- (B5) with no rest above the crossing and one strand `w` between `z` and the pair: a sink `F` on the two strands above
`w`, firing before the crossing `b_{z,w}`, fires after the crossing `b_{z, w ⊗ (y₁ ⊗ y₂)}` instead, regrouped by
`a ⊙ (U_w ⊗ a)` onto the pair nested under `w` with the rest `z` (the pseudonaturality of `b` at `(U_z, (U_w ⊗ F) ⊙ R_w)`,
`topPairSinkUnregroup`); the mirror of `sinkAcrossCrossBottom₀`. -/
noncomputable def sinkAcrossCrossAbove₀ {y₁ y₂ : B} (z w : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    (𝟙 z ⊗ₘ ((𝟙 w ⊗ₘ F) ≫ runit w)) ≫ braid z w ≅
      (braid z (w ⊗ (y₁ ⊗ y₂)) ≫ (assoc w (y₁ ⊗ y₂) z ≫ (𝟙 w ⊗ₘ assoc y₁ y₂ z))) ≫
        (𝟙 w ⊗ₘ (assocInv y₁ y₂ z ≫ (F ⊗ₘ 𝟙 z) ≫ lunit z)) :=
  braidNat (𝟙 z) ((𝟙 w ⊗ₘ F) ≫ runit w) ≪⊗≫
    whiskerLeftIso (braid z (w ⊗ (y₁ ⊗ y₂))) (topPairSinkUnregroup w F z) ≪⊗≫ Iso.refl _

end BraidedMonoidalBicategory

end Cattrace
