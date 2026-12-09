import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.DemateTransparency
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.PentRevVariationRoundTrips

/-!
# Kit of BRK-B(A′|L): two frame mates for the boundary between the slide across `a•` and a left-whiskered Breen slide

Toolkit module of the brick `slideBoundaryAiL_eq_NF` (BrickSlideBoundaryAiL; G1 hand SU2, 2026-12-02; used by
`lem_cyclic_shift_braiding_syllepsis_compat`, Stage 3, normal form of `Λ_R`, boundary c5 | c6 of the slide block). At the boundary between the
slide of a strand across `a•` and its Breen slide across `Y ⊗ b`, the closing hexagons of the one cancel the opening hexagons of the other only
after the unit frames around them are re-mated; the mates on this side are last variations (`varSrcLast`), the twins of the first variations
of Region6f4b₅k:
* `varSrcLast_hom_whiskerRight_eq`, `hom_eq_varSrcLast_hom_whiskerRight_counit` (generic in a bicategory): CR's
  `whiskerRightIso_varSrcLast_eq` (DemateTransparency) at the level of 2-cells — `θ` followed by the counit inverse inserting `e' e` behind its
  target is the last variation of `θ` whiskered by `e`; and solved for `θ`.
* `pentagonator_inv_eq_varSrcLast_counit`: `π⁻¹` is the last variation of `π⁻¹` along `a_{P,Q,R⊗T}`, whiskered by that letter, followed by the
  counit removing `a• a` behind the pentagon's source.
* `pentagonator_whiskerLeftCounitInv_eq`: `π` followed by the counit inverse inserting `(P ⊗ a•_{Q,R,T}) (P ⊗ a_{Q,R,T})` behind the pentagon's
  target is the last variation of `π` along `P ⊗ a_{Q,R,T}`, whiskered by that letter.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

open MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C] {a b : C} {e : a ⟶ b} {e' : b ⟶ a}

/-- `whiskerRightIso_varSrcLast_eq` at the level of 2-cells: `θ`, then the counit inverse inserting `e' e` behind its target, is the last
variation of `θ` whiskered by `e`. -/
theorem varSrcLast_hom_whiskerRight_eq (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {c : C} {F' : c ⟶ a} {G : c ⟶ b} (θ : F' ≫ e ≅ G) :
    θ.hom ≫ (ρ_ G).inv ≫ G ◁ ε.inv ≫ (α_ G e' e).inv = (varSrcLast η θ).hom ▷ e := by
  have h := congrArg Iso.hom (whiskerRightIso_varSrcLast_eq η ε tri θ)
  simpa only [whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom] using h.symm

/-- `whiskerRightIso_varSrcLast_eq` solved for `θ`: `θ` is its last variation whiskered by `e`, followed by the counit removing `e' e` behind
the target. -/
theorem hom_eq_varSrcLast_hom_whiskerRight_counit (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {c : C} {F' : c ⟶ a} {G : c ⟶ b} (θ : F' ≫ e ≅ G) :
    θ.hom = (varSrcLast η θ).hom ▷ e ≫ (α_ G e' e).hom ≫ G ◁ ε.hom ≫ (ρ_ G).hom := by
  rw [← varSrcLast_hom_whiskerRight_eq η ε tri θ]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id]

end Generic

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `π⁻¹` on `a_{PQ,R,T} · a_{P,Q,RT}` is the last variation of `π⁻¹` along `a_{P,Q,RT}`, whiskered by `a_{P,Q,RT}`, followed by the counit
removing `a•_{P,Q,RT} · a_{P,Q,RT}` behind the pentagon's source. -/
theorem pentagonator_inv_eq_varSrcLast_counit (P Q R T : B) :
    (pentagonator P Q R T).inv =
      (varSrcLast (assocUnit P Q (R ⊗ T)) (pentagonator P Q R T).symm).hom ▷ assoc P Q (R ⊗ T) ≫
        (α_ (pentSrc P Q R T) (assocInv P Q (R ⊗ T)) (assoc P Q (R ⊗ T))).hom ≫
        pentSrc P Q R T ◁ (assocCounit P Q (R ⊗ T)).hom ≫ (ρ_ (pentSrc P Q R T)).hom :=
  hom_eq_varSrcLast_hom_whiskerRight_counit (assocUnit P Q (R ⊗ T)) (assocCounit P Q (R ⊗ T))
    (assocUnit_assocCounit_left P Q (R ⊗ T)) (pentagonator P Q R T).symm

/-- `π` on `(a_{P,Q,R} ⊗ T) · a_{P,QR,T} · (P ⊗ a_{Q,R,T})`, then the counit inverse inserting `(P ⊗ a•_{Q,R,T}) · (P ⊗ a_{Q,R,T})` behind the
pentagon's target, is the last variation of `π` along `P ⊗ a_{Q,R,T}`, whiskered by `P ⊗ a_{Q,R,T}`. -/
theorem pentagonator_whiskerLeftCounitInv_eq (P Q R T : B) :
    (α_ (assoc P Q R ⊗ₘ 𝟙 T) (assoc P (Q ⊗ R) T) (𝟙 P ⊗ₘ assoc Q R T)).hom ≫ (pentagonator P Q R T).hom ≫
        (ρ_ (pentTgt P Q R T)).inv ≫ pentTgt P Q R T ◁ (whiskerLeftEquivCounit P (assocCounit Q R T)).inv ≫
        (α_ (pentTgt P Q R T) (𝟙 P ⊗ₘ assocInv Q R T) (𝟙 P ⊗ₘ assoc Q R T)).inv =
      (varSrcLast (whiskerLeftEquivUnit P (assocUnit Q R T))
        ((α_ (assoc P Q R ⊗ₘ 𝟙 T) (assoc P (Q ⊗ R) T) (𝟙 P ⊗ₘ assoc Q R T)) ≪≫ pentagonator P Q R T)).hom ▷
          (𝟙 P ⊗ₘ assoc Q R T) := by
  have h := varSrcLast_hom_whiskerRight_eq (whiskerLeftEquivUnit P (assocUnit Q R T)) (whiskerLeftEquivCounit P (assocCounit Q R T))
    (whiskerLeftEquiv_left_triangle P (assocUnit Q R T) (assocCounit Q R T) (assocUnit_assocCounit_left Q R T))
    ((α_ (assoc P Q R ⊗ₘ 𝟙 T) (assoc P (Q ⊗ R) T) (𝟙 P ⊗ₘ assoc Q R T)) ≪≫ pentagonator P Q R T)
  simpa only [Iso.trans_hom, Category.assoc] using h

end MonoidalBicategory

end Cattrace
