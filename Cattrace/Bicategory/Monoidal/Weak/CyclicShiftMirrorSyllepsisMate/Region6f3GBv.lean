import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3f4
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# Region 6f₃GBvᵐ: the S-story of brick GBᵐ — the triangle of `S ⊗ a_{S',R,R'} ⊣ S ⊗ a•_{S',R,R'}` and the tail identity

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18; generator `cs/gb/gbgen.py`). The mirror's counterpart of RB's Region6f3GBv/GBh (`gb_head`, `gb_tail`, mate conversions through `counit_hom_whiskerRight_of_triangle`): here B2ᵐ's frame cells are UNITS, and the one identity that is not a cancellation of a unit against a unit is the S-story — slide_Wᵐ's tail `T : S ⊗ hexRTgt S' R R' ⟶ (S ⊗ a_{S',R,R'}) ⊙ (S ⊗ b_{S',Wᵐ}) ⊙ (S ⊗ a_{R,R',S'})` followed by B2ᵐ's unit `S ⊗ ε⁻¹_{S',R,R'}` inserted after its first letter equals the frame's F1 `S ⊗ η_{S',R,R'}` followed by `T` under `(S ⊗ a)(S ⊗ a•)`: the left zigzag `whiskerLeftEquiv_assocUnit_assocCounit_left S S' R R'` read as `(S ⊗ a) ◁ (S ⊗ ε⁻¹) = ρ ; λ⁻¹ ; (S ⊗ η) ▷ (S ⊗ a) ; α` (`gbMirror_triangle`), then one exchange of `S ⊗ η` with `T`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The left zigzag of `S ⊗ a_{S',R,R'} ⊣ S ⊗ a•_{S',R,R'}` read as `(S ⊗ a) ◁ (S ⊗ ε⁻¹) = ρ ; λ⁻¹ ; (S ⊗ η) ▷ (S ⊗ a) ; α`
(`whiskerLeftEquiv_assocUnit_assocCounit_left S S' R R'`, composed with `(S ⊗ a) ◁ (S ⊗ ε)`). -/
theorem gbMirror_triangle (R R' S S' : B) :
    (𝟙 S ⊗ₘ assoc S' R R') ◁ (whiskerLeftEquivCounit S (assocCounit S' R R')).inv =
      (ρ_ (𝟙 S ⊗ₘ assoc S' R R')).hom ≫ (λ_ (𝟙 S ⊗ₘ assoc S' R R')).inv ≫
        (whiskerLeftEquivUnit S (assocUnit S' R R')).hom ▷ (𝟙 S ⊗ₘ assoc S' R R') ≫
        (α_ (𝟙 S ⊗ₘ assoc S' R R') (𝟙 S ⊗ₘ assocInv S' R R') (𝟙 S ⊗ₘ assoc S' R R')).hom := by
  rw [← cancel_mono ((𝟙 S ⊗ₘ assoc S' R R') ◁ (whiskerLeftEquivCounit S (assocCounit S' R R')).hom), whiskerLeft_inv_hom,
    Category.assoc, Category.assoc, Category.assoc, whiskerLeftEquiv_assocUnit_assocCounit_left]
  simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id]

/-- **(S-story)** slide_Wᵐ's tail (three cells, from `S ⊗ hexRTgt S' R R'`'s letters to `(S ⊗ a_{S',R,R'}) ⊙ (S ⊗ b_{S',Wᵐ}) ⊙ (S ⊗ a_{R,R',S'})`)
followed by B2ᵐ's unit `S ⊗ ε⁻¹_{S',R,R'}` inserted after `S ⊗ a_{S',R,R'}` is the frame's F1 `S ⊗ η_{S',R,R'}` (inserting `(S ⊗ a)(S ⊗ a•)` in front)
followed by the tail under `(S ⊗ a)(S ⊗ a•)`: the triangle `gbMirror_triangle` and one exchange. -/
theorem gbMirror_story (R R' S S' : B) :
    ((tensorLeftComp₃ S (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R') (𝟙 R ⊗ₘ braid S' R')).hom ⊗≫ ((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexR S' R R'))).inv ⊗≫ (tensorLeftComp₃ S (assoc S' R R') (braid S' (R ⊗ R')) (assoc R R' S')).inv ⊗≫ ((𝟙 S ⊗ₘ assoc S' R R')) ◁ ((whiskerLeftEquivCounit S (assocCounit S' R R')).inv ▷ ((𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc R R' S')))) =
      𝟙 ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ⊗≫ ((whiskerLeftEquivUnit S (assocUnit S' R R')).hom ▷ ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ⊗≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ assocInv S' R R')) ◁ (tensorLeftComp₃ S (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R') (𝟙 R ⊗ₘ braid S' R')).hom ⊗≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ assocInv S' R R')) ◁ ((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexR S' R R'))).inv ⊗≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ assocInv S' R R')) ◁ (tensorLeftComp₃ S (assoc S' R R') (braid S' (R ⊗ R')) (assoc R R' S')).inv) ⊗≫ 𝟙 (((𝟙 S ⊗ₘ assoc S' R R')) ≫ (((𝟙 S ⊗ₘ assocInv S' R R') ≫ ((𝟙 S ⊗ₘ assoc S' R R'))) ≫ ((𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc R R' S')))) := by
  calc _ = 𝟙 ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ⊗≫ ((tensorLeftComp₃ S (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R') (𝟙 R ⊗ₘ braid S' R')).hom ⊗≫ ((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexR S' R R'))).inv ⊗≫ (tensorLeftComp₃ S (assoc S' R R') (braid S' (R ⊗ R')) (assoc R R' S')).inv) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R R') ◁ (whiskerLeftEquivCounit S (assocCounit S' R R')).inv) ▷ ((𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc R R' S')) ⊗≫ 𝟙 (((𝟙 S ⊗ₘ assoc S' R R')) ≫ (((𝟙 S ⊗ₘ assocInv S' R R') ≫ ((𝟙 S ⊗ₘ assoc S' R R'))) ≫ ((𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc R R' S')))) := by
          bicategory
    _ = 𝟙 ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ⊗≫ ((tensorLeftComp₃ S (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R') (𝟙 R ⊗ₘ braid S' R')).hom ⊗≫ ((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexR S' R R'))).inv ⊗≫ (tensorLeftComp₃ S (assoc S' R R') (braid S' (R ⊗ R')) (assoc R R' S')).inv) ⊗≫
        ((ρ_ (𝟙 S ⊗ₘ assoc S' R R')).hom ≫ (λ_ (𝟙 S ⊗ₘ assoc S' R R')).inv ≫ (whiskerLeftEquivUnit S (assocUnit S' R R')).hom ▷ (𝟙 S ⊗ₘ assoc S' R R') ≫ (α_ (𝟙 S ⊗ₘ assoc S' R R') (𝟙 S ⊗ₘ assocInv S' R R') (𝟙 S ⊗ₘ assoc S' R R')).hom) ▷ ((𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc R R' S')) ⊗≫ 𝟙 (((𝟙 S ⊗ₘ assoc S' R R')) ≫ (((𝟙 S ⊗ₘ assocInv S' R R') ≫ ((𝟙 S ⊗ₘ assoc S' R R'))) ≫ ((𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc R R' S')))) := by
          rw [gbMirror_triangle]
    _ = 𝟙 ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ⊗≫ (𝟙 (S ⊗ ((S' ⊗ R) ⊗ R')) ◁ ((tensorLeftComp₃ S (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R') (𝟙 R ⊗ₘ braid S' R')).hom ⊗≫ ((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexR S' R R'))).inv ⊗≫ (tensorLeftComp₃ S (assoc S' R R') (braid S' (R ⊗ R')) (assoc R R' S')).inv) ≫ (whiskerLeftEquivUnit S (assocUnit S' R R')).hom ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc R R' S'))) ⊗≫ 𝟙 (((𝟙 S ⊗ₘ assoc S' R R')) ≫ (((𝟙 S ⊗ₘ assocInv S' R R') ≫ ((𝟙 S ⊗ₘ assoc S' R R'))) ≫ ((𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc R R' S')))) := by
          bicategory
    _ = 𝟙 ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ⊗≫ ((whiskerLeftEquivUnit S (assocUnit S' R R')).hom ▷ ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ assocInv S' R R')) ◁ ((tensorLeftComp₃ S (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R') (𝟙 R ⊗ₘ braid S' R')).hom ⊗≫ ((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexR S' R R'))).inv ⊗≫ (tensorLeftComp₃ S (assoc S' R R') (braid S' (R ⊗ R')) (assoc R R' S')).inv)) ⊗≫ 𝟙 (((𝟙 S ⊗ₘ assoc S' R R')) ≫ (((𝟙 S ⊗ₘ assocInv S' R R') ≫ ((𝟙 S ⊗ₘ assoc S' R R'))) ≫ ((𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc R R' S')))) := by
          rw [whisker_exchange (whiskerLeftEquivUnit S (assocUnit S' R R')).hom ((tensorLeftComp₃ S (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R') (𝟙 R ⊗ₘ braid S' R')).hom ⊗≫ ((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexR S' R R'))).inv ⊗≫ (tensorLeftComp₃ S (assoc S' R R') (braid S' (R ⊗ R')) (assoc R R' S')).inv)]
    _ = _ := by
          bicategory

end BraidedMonoidalBicategory
end Cattrace
