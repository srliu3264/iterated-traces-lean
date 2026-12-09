import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.DemateTransparency
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.PentRevVariationRoundTrips

/-!
# Kit of BRK-B(L|A): two frame mates for the boundary between a left-whiskered Breen slide and the slide across `a`

Toolkit module of the brick `slideBoundaryLA_eq_NF` (BrickSlideBoundaryLA; G1 hand SU2, 2026-12-02; used by
`lem_cyclic_shift_braiding_syllepsis_compat`, Stage 3, normal form of `Λ_R`, boundary c6 | c7 of the slide block). At the boundary between the
Breen slide of a strand across `Y ⊗ b` and its slide across `a`, the closing hexagons of the one cancel the opening hexagons of the other only
after the unit frames around them are re-mated; the mates on this side are the inverse forms of those of BrickSlideBoundaryAiLK:
* `varSrcLast_inv_whiskerRight_eq` (generic in a bicategory): CR's `whiskerRightIso_varSrcLast_eq` (DemateTransparency) inverted, at the level
  of 2-cells — the counit removing `e' e` behind the target of `θ`, then `θ⁻¹`, is the inverse of the last variation of `θ` whiskered by `e`.
* `counit_pentagonator_eq_varSrcLast_inv`: the counit removing `a•_{P,Q,R⊗T} a_{P,Q,R⊗T}` behind the pentagon's source, then `π`, is the
  inverse of the last variation of `π⁻¹` along `a_{P,Q,R⊗T}`, whiskered by that letter.
* `whiskerLeftCounit_pentagonator_inv_eq`: the counit removing `(P ⊗ a•_{Q,R,T}) (P ⊗ a_{Q,R,T})` behind the pentagon's target, then `π⁻¹`, is
  the inverse of the last variation of `π` along `P ⊗ a_{Q,R,T}`, whiskered by that letter.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

open MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C] {a b : C} {e : a ⟶ b} {e' : b ⟶ a}

/-- `whiskerRightIso_varSrcLast_eq` inverted, at the level of 2-cells: the counit removing `e' e` behind the target of `θ`, then `θ⁻¹`, is
the inverse of the last variation of `θ` whiskered by `e`. -/
theorem varSrcLast_inv_whiskerRight_eq (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {c : C} {F' : c ⟶ a} {G : c ⟶ b} (θ : F' ≫ e ≅ G) :
    (α_ G e' e).hom ≫ G ◁ ε.hom ≫ (ρ_ G).hom ≫ θ.inv = (varSrcLast η θ).inv ▷ e := by
  have h := congrArg Iso.inv (whiskerRightIso_varSrcLast_eq η ε tri θ)
  simpa only [whiskerRightIso_inv, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc] using h.symm

end Generic

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The counit removing `a•_{P,Q,RT} · a_{P,Q,RT}` behind the pentagon's source, then `π`, is the inverse of the last variation of `π⁻¹`
along `a_{P,Q,RT}`, whiskered by `a_{P,Q,RT}`. -/
theorem counit_pentagonator_eq_varSrcLast_inv (P Q R T : B) :
    (α_ (pentSrc P Q R T) (assocInv P Q (R ⊗ T)) (assoc P Q (R ⊗ T))).hom ≫ pentSrc P Q R T ◁ (assocCounit P Q (R ⊗ T)).hom ≫
        (ρ_ (pentSrc P Q R T)).hom ≫ (pentagonator P Q R T).hom =
      (varSrcLast (assocUnit P Q (R ⊗ T)) (pentagonator P Q R T).symm).inv ▷ assoc P Q (R ⊗ T) :=
  varSrcLast_inv_whiskerRight_eq (assocUnit P Q (R ⊗ T)) (assocCounit P Q (R ⊗ T))
    (assocUnit_assocCounit_left P Q (R ⊗ T)) (pentagonator P Q R T).symm

/-- The counit removing `(P ⊗ a•_{Q,R,T}) · (P ⊗ a_{Q,R,T})` behind the pentagon's target, then `π⁻¹`, is the inverse of the last variation
of `π` along `P ⊗ a_{Q,R,T}`, whiskered by `P ⊗ a_{Q,R,T}`. -/
theorem whiskerLeftCounit_pentagonator_inv_eq (P Q R T : B) :
    (α_ (pentTgt P Q R T) (𝟙 P ⊗ₘ assocInv Q R T) (𝟙 P ⊗ₘ assoc Q R T)).hom ≫
        pentTgt P Q R T ◁ (whiskerLeftEquivCounit P (assocCounit Q R T)).hom ≫ (ρ_ (pentTgt P Q R T)).hom ≫
        (pentagonator P Q R T).inv ≫ (α_ (assoc P Q R ⊗ₘ 𝟙 T) (assoc P (Q ⊗ R) T) (𝟙 P ⊗ₘ assoc Q R T)).inv =
      (varSrcLast (whiskerLeftEquivUnit P (assocUnit Q R T))
        ((α_ (assoc P Q R ⊗ₘ 𝟙 T) (assoc P (Q ⊗ R) T) (𝟙 P ⊗ₘ assoc Q R T)) ≪≫ pentagonator P Q R T)).inv ▷
          (𝟙 P ⊗ₘ assoc Q R T) := by
  have h := varSrcLast_inv_whiskerRight_eq (whiskerLeftEquivUnit P (assocUnit Q R T)) (whiskerLeftEquivCounit P (assocCounit Q R T))
    (whiskerLeftEquiv_left_triangle P (assocUnit Q R T) (assocCounit Q R T) (assocUnit_assocCounit_left Q R T))
    ((α_ (assoc P Q R ⊗ₘ 𝟙 T) (assoc P (Q ⊗ R) T) (𝟙 P ⊗ₘ assoc Q R T)) ≪≫ pentagonator P Q R T)
  simpa only [Iso.trans_inv, Category.assoc] using h

end MonoidalBicategory

end Cattrace
