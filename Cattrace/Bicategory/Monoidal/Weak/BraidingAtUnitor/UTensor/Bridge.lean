import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeakBricks
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorLunit
import Cattrace.Bicategory.VerticalMate

/-!
# The bridge of the second probe of the unit family: a candidate for `u` at a tensor makes the leaf `lunitFirst` true

Hand GR (G3). The architecture of (Ξ₂) `BraidUnitUTensorWeak` from the leaf `BraidNatLunitFirstWeak` (hand KT's of the first probe): a
proposition `UnitTensorBridge Y Z W v` on a CANDIDATE `v` for `u_{Z⊗W}` — "the split chain of the leaf at `(Y, Z ⊗ W)`, with `v` in the
place of `u_{Z⊗W}`, is the true cell `b_{(L_Y, U_{Z⊗W})}`". It holds for the true cell `u_{Z⊗W}` by the leaf at `(Y, Z ⊗ W)`
(`unitTensorBridge_unit`), and at `Y = I` it determines `v` (`unitTensorBridge_unique`: every other cell of the chain is a fixed
isomorphism, whiskering by equivalences is faithful, `− ⊗ U_I` is faithful). That it holds for G4's split `braidUnitUSplitW Z W` is the
work of the sibling modules (the (2,2) axiom at `(I, Y, Z, W)`).

The definitions bind the hexagon structure (as G4's Props), the theorems `[BraidedMonoidalBicategoryWeak B]`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

noncomputable section

section Defs

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- G4's split chain `braidNatLunitFirstSplitW Y V` of the leaf `lunitFirst`, letter for letter, with a CANDIDATE `v` in the place of the
unit cell `u_V = braidUnitUIso V` (it enters once, as `v⁻¹ ⊗ U_Y`). -/
def braidNatLunitFirstSplitWith (Y V : B) (v : braid (unitObj B) V ≫ runit V ≅ lunit V) :
    (lunit Y ⊗ₘ 𝟙 V) ≫ braid Y V ≅ braid (unitObj B ⊗ Y) V ≫ (𝟙 V ⊗ₘ lunit Y) :=
  whiskerRightIso (leftTwoUnitor Y V) (braid Y V) ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) Y V) (lunitNat (braid Y V)).symm ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) Y V ≫ (𝟙 (unitObj B) ⊗ₘ braid Y V)) (leftTwoUnitorAssocInv V Y).symm ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) Y V ≫ (𝟙 (unitObj B) ⊗ₘ braid Y V) ≫ assocInv (unitObj B) V Y)
      (trComp₁₂ v.symm Y) ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) Y V ≫ (𝟙 (unitObj B) ⊗ₘ braid Y V) ≫ assocInv (unitObj B) V Y ≫
        (braid (unitObj B) V ⊗ₘ 𝟙 Y))
      (middleTwoUnitor V Y) ≪⊗≫
    whiskerRightIso (hexSVar₁ (unitObj B) Y V).symm (𝟙 V ⊗ₘ lunit Y)

/-- At the true unit cell the chain is G4's split, by definition. -/
theorem braidNatLunitFirstSplitWith_braidUnitUIso (Y V : B) :
    braidNatLunitFirstSplitWith Y V (braidUnitUIso V) = braidNatLunitFirstSplitW Y V :=
  rfl

/-- **The bridge of the second probe**: the candidate `v` for `u_{Z⊗W}` makes the leaf `lunitFirst` true at `(Y, Z ⊗ W)`. -/
def UnitTensorBridge (Y Z W : B) (v : braid (unitObj B) (Z ⊗ W) ≫ runit (Z ⊗ W) ≅ lunit (Z ⊗ W)) : Prop :=
  braidNat (lunit Y) (𝟙 (Z ⊗ W)) = braidNatLunitFirstSplitWith Y (Z ⊗ W) v

end Defs

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- The true cell `u_{Z⊗W}` satisfies the bridge: this is the leaf at `(Y, Z ⊗ W)`. -/
theorem unitTensorBridge_unit (Y Z W : B) (h : BraidNatLunitFirstWeak Y (Z ⊗ W)) :
    UnitTensorBridge Y Z W (braidUnitUIso (Z ⊗ W)) :=
  h

/-- Uniqueness at the unit spectator: every cell of the chain but `v⁻¹ ⊗ U_I` is a fixed isomorphism, whiskering by the equivalences
`a`, `I ⊗ b`, `a•` is faithful, and `− ⊗ U_I` is faithful (`R` is an equivalence). -/
theorem unitTensorBridge_unique (Z W : B) {v v' : braid (unitObj B) (Z ⊗ W) ≫ runit (Z ⊗ W) ≅ lunit (Z ⊗ W)}
    (h : UnitTensorBridge (unitObj B) Z W v) (h' : UnitTensorBridge (unitObj B) Z W v') : v = v' := by
  -- the two split chains agree; every cell in front of and behind `v⁻¹ ⊗ U_I` is an isomorphism: cancel
  have e := congrArg Iso.hom (Eq.trans (Eq.symm h) h')
  simp only [braidNatLunitFirstSplitWith, bicategoricalIsoComp, Iso.trans_hom, Iso.cancel_iso_hom_left] at e
  have e₁ := (cancel_mono _).mp e
  simp only [whiskerLeftIso_hom] at e₁
  -- whiskering by `a_{I,I,V} ⊙ (U_I ⊗ b_{I,V}) ⊙ a•_{I,V,I}` is faithful (a composite of equivalences)
  have e₂ := whiskerLeft_injective_of_counit
    (compCounit₂ (assocCounit (unitObj B) (unitObj B) (Z ⊗ W))
      (compCounit₂ (whiskerLeftEquivCounit (unitObj B) (braidCounit (unitObj B) (Z ⊗ W)))
        (assocUnit (unitObj B) (Z ⊗ W) (unitObj B)).symm)) e₁
  -- `− ⊗ U_I` is faithful on 2-cells
  simp only [trComp₁₂, Iso.trans_hom, Iso.cancel_iso_hom_right] at e₂
  have e₃ : v.symm.hom = v'.symm.hom := eq_of_tensorRightHom₁₁_eq e₂
  exact Iso.ext ((Iso.inv_eq_inv v v').mp e₃)

end

end Cattrace.BraidedMonoidalBicategory
