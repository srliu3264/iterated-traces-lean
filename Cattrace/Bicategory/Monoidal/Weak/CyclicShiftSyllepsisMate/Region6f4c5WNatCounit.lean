import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20f
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillInterchange
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b7h

/-!
# Region 6f₄c₅: FN#2 — the kill of `(S', S)` through the far move of `b_{R,R'}`; the far move behind the second Yang–Baxter — the window lemma `cyclicShiftA6_natCounit`

One window lemma of region A5 (`Region6f4c5W` imports this module; the move modules cite the lemma verbatim). The statement is FROZEN.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The mate relation between the naturality squares of `a` and `a•`, solved for `a`'s square (generic in the 1-cells; the form of
`cyclicShiftA6_natCounit`): `a_{(f,g,h)}` is the unit of the SOURCE pair `a_{X,Y,Z} ⊣ a•_{X,Y,Z}` inserted on the left, `(a•_{(f,g,h)})⁻¹` on the
inserted `a•` and the letter, the counit of the TARGET pair. `a•_{(f,g,h)}⁻¹` is the vertical mate of `a_{(f,g,h)}⁻¹`
(`assocInvNat_symm_eq_vmate_weak`, `vmate_hom`): the unit of the target pair, `a_{(f,g,h)}`, the counit of the source pair; the two zigzags are
the LEFT triangles of the two pairs (`assocUnit_assocCounit_left`), each after one `whisker_exchange`. -/
private theorem cyclicShiftA6_assocNat_eq_unit_assocInvNat_counit {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    𝟙 (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') ⊗≫ (assocNat f g h).hom ⊗≫ 𝟙 (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) =
      𝟙 (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') ⊗≫
        (assocUnit X Y Z).hom ▷ (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') ⊗≫
        assoc X Y Z ◁ ((assocInvNat f g h).inv ▷ assoc X' Y' Z') ⊗≫
        (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) ◁ (assocCounit X' Y' Z').hom ⊗≫
        𝟙 (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) := by
  have hv : (assocInvNat f g h).inv =
      (ρ_ _).inv ≫ (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ◁ (assocUnit X' Y' Z').hom ≫ (α_ _ _ _).inv ≫
        ((α_ _ _ _).hom ≫ assocInv X Y Z ◁ (assocNat f g h).hom ≫ (α_ _ _ _).inv ≫
          (assocCounit X Y Z).hom ▷ (f ⊗ₘ (g ⊗ₘ h)) ≫ (λ_ (f ⊗ₘ (g ⊗ₘ h))).hom) ▷ assocInv X' Y' Z' := by
    have e := congrArg Iso.hom (assocInvNat_symm_eq_vmate_weak f g h)
    rw [vmate_hom] at e
    exact e
  symm
  calc _ = 𝟙 _ ⊗≫ (assocUnit X Y Z).hom ▷ (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') ⊗≫
          (assoc X Y Z ≫ assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ◁ ((assocUnit X' Y' Z').hom ▷ assoc X' Y' Z') ⊗≫
          ((𝟙 _ ⊗≫ (assoc X Y Z ≫ assocInv X Y Z) ◁ (assocNat f g h).hom ⊗≫
              assoc X Y Z ◁ ((assocCounit X Y Z).hom ▷ (f ⊗ₘ (g ⊗ₘ h))) ⊗≫ 𝟙 _ :
              (assoc X Y Z ≫ assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ≫ assoc X' Y' Z' ⟶ assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) ▷
              (assocInv X' Y' Z' ≫ assoc X' Y' Z') ≫
            (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) ◁ (assocCounit X' Y' Z').hom) ⊗≫ 𝟙 _ := by
        rw [hv]; bicategory
    _ = 𝟙 _ ⊗≫ (assocUnit X Y Z).hom ▷ (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') ⊗≫
          (assoc X Y Z ≫ assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ◁ ((assocUnit X' Y' Z').hom ▷ assoc X' Y' Z') ⊗≫
          (((assoc X Y Z ≫ assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ≫ assoc X' Y' Z') ◁ (assocCounit X' Y' Z').hom ≫
            (𝟙 _ ⊗≫ (assoc X Y Z ≫ assocInv X Y Z) ◁ (assocNat f g h).hom ⊗≫
              assoc X Y Z ◁ ((assocCounit X Y Z).hom ▷ (f ⊗ₘ (g ⊗ₘ h))) ⊗≫ 𝟙 _ :
              (assoc X Y Z ≫ assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ≫ assoc X' Y' Z' ⟶ assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) ▷ 𝟙 _) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assocUnit X Y Z).hom ▷ (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') ⊗≫
          (assoc X Y Z ≫ assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ◁
            ((assocUnit X' Y' Z').hom ▷ assoc X' Y' Z' ≫ (α_ (assoc X' Y' Z') (assocInv X' Y' Z') (assoc X' Y' Z')).hom ≫
              assoc X' Y' Z' ◁ (assocCounit X' Y' Z').hom) ⊗≫
          (assoc X Y Z ≫ assocInv X Y Z) ◁ (assocNat f g h).hom ⊗≫
          assoc X Y Z ◁ ((assocCounit X Y Z).hom ▷ (f ⊗ₘ (g ⊗ₘ h))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((assocUnit X Y Z).hom ▷ (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') ≫ (assoc X Y Z ≫ assocInv X Y Z) ◁ (assocNat f g h).hom) ⊗≫
          assoc X Y Z ◁ ((assocCounit X Y Z).hom ▷ (f ⊗ₘ (g ⊗ₘ h))) ⊗≫ 𝟙 _ := by
        rw [assocUnit_assocCounit_left X' Y' Z']; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ (assocNat f g h).hom ≫ (assocUnit X Y Z).hom ▷ (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)))) ⊗≫
          assoc X Y Z ◁ ((assocCounit X Y Z).hom ▷ (f ⊗ₘ (g ⊗ₘ h))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assocNat f g h).hom ⊗≫
          ((assocUnit X Y Z).hom ▷ assoc X Y Z ≫ (α_ (assoc X Y Z) (assocInv X Y Z) (assoc X Y Z)).hom ≫
            assoc X Y Z ◁ (assocCounit X Y Z).hom) ▷ (f ⊗ₘ (g ⊗ₘ h)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [assocUnit_assocCounit_left X Y Z]; bicategory

set_option maxHeartbeats 1000000 in
/-- **The `a`-naturality of `b_{S,S'}` read with a unit pair** (STATEMENT FROZEN; LOAN, kit M1 type). On `((R ⊗ R') ⊗ b_{S,S'}) · a_{R,R',S'⊗S}`: `assocNat (𝟙 R) (𝟙 R') (braid S S')` equals the unit pair of `a_{R,R',S⊗S'}` inserted on the left, `(assocInvNat (𝟙 R) (𝟙 R') (braid S S'))⁻¹` on the inserted `a•` and the letter, the counit of `a_{R,R',S'⊗S}`. Proof: `assocInvNat f g h` is the mate of `(assocNat f g h)⁻¹` (`assocInvNat_symm_eq_vmate_weak`); solve `assocInvNat_eq_counit_counitInv_assocNat (𝟙 R) (𝟙 R') (braid S S')` (Region6f4b5k) for `assocNat`, with the zigzag of the source pair (`assocUnit_assocCounit_left`). -/
theorem cyclicShiftA6_natCounit (R R' S S' : B) :
    𝟙 (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S)) ⊗≫
            (assocNat (𝟙 R) (𝟙 R') (braid S S')).hom ⊗≫
            𝟙 (assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S'))) =
    𝟙 (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S)) ⊗≫
            (assocUnit R R' (S ⊗ S')).hom ▷ (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S)) ⊗≫
            (assoc R R' (S ⊗ S')) ◁ ((assocInvNat (𝟙 R) (𝟙 R') (braid S S')).inv ▷ (assoc R R' (S' ⊗ S))) ⊗≫
            (assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S'))) ◁ ((assocCounit R R' (S' ⊗ S)).hom) ⊗≫
            𝟙 (assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S'))) := by
  exact cyclicShiftA6_assocNat_eq_unit_assocInvNat_counit (𝟙 R) (𝟙 R') (braid S S')

end BraidedMonoidalBicategory
end Cattrace
