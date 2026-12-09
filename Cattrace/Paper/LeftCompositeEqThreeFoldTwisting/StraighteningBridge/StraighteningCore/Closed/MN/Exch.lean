import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.DualTriangle1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words

/-!
# The exchange and inversion lemmas of the generated squares (G4 emitter, `core_emit.EXCH_EXTRA`)
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The inverse of `tlIso` is `tlIso` of the inverse. -/
theorem dtTlSymm (W : B) {X Y : B} {f g : X ⟶ Y} (η : f ≅ g) : tlIso W η.symm = (tlIso W η).symm := by
  ext; rfl

/-- The inverse of `trIso` is `trIso` of the inverse. -/
theorem dtTrSymm {X Y : B} {f g : X ⟶ Y} (η : f ≅ g) (W : B) : trIso η.symm W = (trIso η W).symm := by
  ext; rfl

omit [SymmetricMonoidalBicategory B] in
/-- The interchange law in the shape of a step creating two events from the identity (`splice_general` kind "02"). -/
theorem dtExch02 {a c e : B} {g₁ : a ⟶ e} {g₂ : e ⟶ a} {S S' : a ⟶ c} (η : 𝟙 a ⟶ g₁ ≫ g₂) (θ : S ⟶ S') :
    ((λ_ S).inv ≫ η ▷ S ≫ (α_ g₁ g₂ S).hom) ≫ g₁ ◁ (g₂ ◁ θ) = θ ≫ ((λ_ S').inv ≫ η ▷ S' ≫ (α_ g₁ g₂ S').hom) := by
  calc _ = (λ_ S).inv ≫ (η ▷ S ≫ (g₁ ≫ g₂) ◁ θ) ≫ (α_ g₁ g₂ S').hom := by bicategory
    _ = (λ_ S).inv ≫ (𝟙 a ◁ θ ≫ η ▷ S') ≫ (α_ g₁ g₂ S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

omit [SymmetricMonoidalBicategory B] in
/-- Interchange of a one-factor insertion (`(λ_ _).symm ≪≫ whiskerRightIso η _`, e.g. a box inserted from the identity) with a
cell on the later factors. -/
theorem dtExch01 {a c : B} {g : a ⟶ a} {S S' : a ⟶ c} (η : 𝟙 a ⟶ g) (θ : S ⟶ S') :
    ((λ_ S).inv ≫ η ▷ S) ≫ g ◁ θ = θ ≫ ((λ_ S').inv ≫ η ▷ S') := by
  calc _ = (λ_ S).inv ≫ (η ▷ S ≫ g ◁ θ) := by bicategory
    _ = (λ_ S).inv ≫ (𝟙 a ◁ θ ≫ η ▷ S') := by rw [whisker_exchange]
    _ = _ := by bicategory

omit [SymmetricMonoidalBicategory B] in
/-- The inverse of a left-whiskered iso is the left-whiskered inverse. -/
theorem dtWlSymm {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ≅ h) : whiskerLeftIso f η.symm = (whiskerLeftIso f η).symm := by
  ext; rfl

omit [SymmetricMonoidalBicategory B] in
/-- The inverse of a right-whiskered iso is the right-whiskered inverse. -/
theorem dtWrSymm {a b c : B} {f g : a ⟶ b} (η : f ≅ g) (h : b ⟶ c) : whiskerRightIso η.symm h = (whiskerRightIso η h).symm := by
  ext; rfl

omit [SymmetricMonoidalBicategory B] in
/-- A two-event cell followed by the same cell backwards, in the `splice_iso` kind "22" wrapping, is the identity. -/
theorem dtCancelInv22 {a b c e e' : B} {f₁ : a ⟶ e} {f₂ : e ⟶ b} {g₁ : a ⟶ e'} {g₂ : e' ⟶ b} {S : b ⟶ c}
    (η : f₁ ≫ f₂ ≅ g₁ ≫ g₂) :
    ((α_ g₁ g₂ S).inv ≫ η.inv ▷ S ≫ (α_ f₁ f₂ S).hom) ≫ ((α_ f₁ f₂ S).inv ≫ η.hom ▷ S ≫ (α_ g₁ g₂ S).hom) = 𝟙 _ := by
  simp

omit [SymmetricMonoidalBicategory B] in
/-- The interchange law in the shape of a step fusing two events into one (`splice_iso` kind "21"). -/
theorem dtExch21 {a b c e : B} {f₁ : a ⟶ e} {f₂ : e ⟶ b} {g : a ⟶ b} {S S' : b ⟶ c} (η : f₁ ≫ f₂ ⟶ g) (θ : S ⟶ S') :
    ((α_ f₁ f₂ S).inv ≫ η ▷ S) ≫ g ◁ θ = f₁ ◁ (f₂ ◁ θ) ≫ ((α_ f₁ f₂ S').inv ≫ η ▷ S') := by
  calc _ = (α_ f₁ f₂ S).inv ≫ (η ▷ S ≫ g ◁ θ) := by bicategory
    _ = (α_ f₁ f₂ S).inv ≫ ((f₁ ≫ f₂) ◁ θ ≫ η ▷ S') := by rw [whisker_exchange]
    _ = _ := by bicategory


end

end TwoDualizableData

end Cattrace
