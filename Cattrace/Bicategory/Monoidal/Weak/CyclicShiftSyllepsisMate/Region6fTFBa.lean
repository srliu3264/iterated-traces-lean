import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT8
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3FBv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis

/-!
# Region 6fTFBa: brick FBΘ — the frame cells of the Θ-side f'-brick and their identities

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-11-18; CS's DESIGN57.md §7.5.D''Θ pair 3, the twin of brick FB).
FBΘ's left-hand side is CR's `cyclicShiftThetaFPartK` (Region6fT8): yΘ2 = `Front ◁ (blockBraidHalfLToWordL R S' S R')⁻¹ ▷ Back`, yΘ3 = B3's two frame
cells, then `K_L`'s opening block `cyclicShiftKillThetaLOpen` (Region6fT7: the kill's two unit insertions and `R ⊗ hexR S' S R'`). The hexagon
`(tensorLeftIso₃₃ R (hexR S' S R'))⁻¹` of yΘ2 meets the kill's `tensorLeftIso₃₃ R (hexR S' S R')`; yΘ2's other hexagon `(tensorRightIso₃₃ (hexR R S R') S')⁻¹`
stays (Stage 3). What remains is a frame identity: `pentVar₄ R S R' S'` read through the counit of `R ⊗ a_{S,R',S'} ⊣ R ⊗ a•_{S,R',S'}`, B3's head cell
minus the counit `R ⊗ ε_{S',S,R'}` (which the kill's cell (3) re-creates), and B3's tail cell unchanged.

* `unit_hom_eq_whiskerLeft_varSrcFirst` (generic, FBΘ-0): `θ ; λ⁻¹ ; η ▷ G = e ◁ varSrcFirst ε θ ; α⁻¹` — a cell `θ : e ≫ F' ≅ G` followed by the
  re-insertion of the unit `η` of `e ⊣ e'` is `e ◁ (the mate of θ along the counit)`; the letter `e` is untouched;
* `cyclicShiftThetaMidFrame : a•_{R,S,R'⊗S'} ⊙ a•_{R⊗S,R',S'} ⊙ (a_{R,S,R'} ⊗ S') ≅ (R ⊗ a•_{S,R',S'}) ⊙ a•_{R,Q,S'}` (`pentVar₄ R S R' S'` through
  the counit) and `pentVar₄_unit_eq_thetaMidFrame` (FBΘ-0 at `R ⊗ a_{S,R',S'}`);
* `cyclicShiftThetaFrontFrame : Front R S' S R' ⊙ a_{R,S'⊗S,R'} ≅ a_{R,S',Q} ⊙ (R ⊗ a•_{S',S,R'})` (the counit `ε_{R,S'⊗S,R'}`) and
  `frontHalfLHead_counit_inv_eq_thetaFrontFrame` (B3's head cell followed by the kill's cell (3));
* `killThetaL_unit_eq`: the kill's cell (1) is the unit `whiskerLeftEquivUnit R (assocUnit S R' S')`;
* `cyclicShiftThetaFPartFrame` — FBΘ's right-hand side: yΘ2's remaining hexagon `(tensorRightIso₃₃ (hexR R S R') S')⁻¹`, then the frame cells only
  (`cyclicShiftThetaMidFrame`, `cyclicShiftThetaFrontFrame`, `blockBraidHalfLBackTail`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

section Generic
variable {C : Type u} [Bicategory.{w, v} C]

/-- **(FBΘ-0)** For an adjoint equivalence `(e, e', η : 𝟙 ≅ e ≫ e', ε : e' ≫ e ≅ 𝟙)` (left triangle `tri` on `e`) and `θ : e ≫ F' ≅ G`:
`θ ; λ⁻¹ ; η ▷ G = e ◁ (varSrcFirst ε θ) ; α⁻¹` — the letter `e` is untouched (`pentVar₄` followed by the kill's unit insertion
`(R ⊗ a_{S,R',S'}) ⊙ (R ⊗ a•_{S,R',S'})` is the frame cell `cyclicShiftThetaMidFrame` under `R ⊗ a_{S,R',S'}`). -/
theorem unit_hom_eq_whiskerLeft_varSrcFirst {X Y W : C} {e : X ⟶ Y} {e' : Y ⟶ X} (η : 𝟙 X ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 Y)
    (tri : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) {F' : Y ⟶ W} {G : X ⟶ W}
    (θ : e ≫ F' ≅ G) :
    θ.hom ≫ (λ_ G).inv ≫ η.hom ▷ G = e ◁ (varSrcFirst ε θ).hom ≫ (α_ e e' G).inv := by
  have h1 : e ◁ ε.hom = (α_ e e' e).inv ≫ η.inv ▷ e ≫ (λ_ e).hom ≫ (ρ_ e).inv := by
    rw [← tri]
    simp only [Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc]
  have hε : e ◁ ε.inv = (ρ_ e).hom ≫ (λ_ e).inv ≫ η.hom ▷ e ≫ (α_ e e' e).hom := by
    rw [← cancel_epi (e ◁ ε.hom), whiskerLeft_hom_inv, h1]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id]
  calc θ.hom ≫ (λ_ G).inv ≫ η.hom ▷ G
      = 𝟙 (e ≫ F') ⊗≫ (η.hom ▷ (e ≫ F') ≫ (e ≫ e') ◁ θ.hom) ⊗≫ 𝟙 ((e ≫ e') ≫ G) := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 (e ≫ F') ⊗≫ ((ρ_ e).hom ≫ (λ_ e).inv ≫ η.hom ▷ e ≫ (α_ e e' e).hom) ▷ F' ⊗≫ e ◁ (e' ◁ θ.hom) ⊗≫
          𝟙 ((e ≫ e') ≫ G) := by
        bicategory
    _ = _ := by
        rw [← hε]
        simp only [varSrcFirst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

end Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The Θ front frame cell: `Front R S' S R' ⊙ a_{R,S'⊗S,R'} ≅ a_{R,S',Q} ⊙ (R ⊗ a•_{S',S,R'})` — the counit `ε_{R,S'⊗S,R'}` (B3's head cell
without its second counit `R ⊗ ε_{S',S,R'}`, which the kill's cell (3) re-creates). -/
def cyclicShiftThetaFrontFrame (R R' S S' : B) :
    blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≅ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (assocCounit R (S' ⊗ S) R') ≪⊗≫ Iso.refl _

/-- B3's head cell followed by the kill's cell (3) (the counit `R ⊗ ε_{S',S,R'}` inverted) is the Θ front frame cell whiskered by `R ⊗ a_{S',S,R'}`:
the pair `R ⊗ ε ; R ⊗ ε⁻¹` cancels. -/
theorem frontHalfLHead_counit_inv_eq_thetaFrontFrame (R R' S S' : B) :
    (blockBraidFrontHalfLHead R R' S S').hom ≫ (ρ_ _).inv ≫ assoc R S' (S ⊗ R') ◁ (whiskerLeftEquivCounit R (assocCounit S' S R')).inv =
      (α_ (blockBraidFront R S' S R') (assoc R (S' ⊗ S) R') (𝟙 R ⊗ₘ assoc S' S R')).inv ≫ (cyclicShiftThetaFrontFrame R R' S S').hom ▷ (𝟙 R ⊗ₘ assoc S' S R') ≫
        (α_ (assoc R S' (S ⊗ R')) (𝟙 R ⊗ₘ assocInv S' S R') (𝟙 R ⊗ₘ assoc S' S R')).hom := by
  simp only [blockBraidFrontHalfLHead, cyclicShiftThetaFrontFrame, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, 
    BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.symm_hom, 
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ◁ ((assocCounit R (S' ⊗ S) R').hom ▷ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
        (assoc R S' (S ⊗ R') ◁ (whiskerLeftEquivCounit R (assocCounit S' S R')).hom ≫
          assoc R S' (S ⊗ R') ◁ (whiskerLeftEquivCounit R (assocCounit S' S R')).inv) ⊗≫
        𝟙 (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R')) := by
        bicategory
    _ = _ := by
        rw [whiskerLeft_hom_inv]
        bicategory

/-- The Θ middle frame cell: `a•_{R,S,R'⊗S'} ⊙ a•_{R⊗S,R',S'} ⊙ (a_{R,S,R'} ⊗ S') ≅ (R ⊗ a•_{S,R',S'}) ⊙ a•_{R,Q,S'}` — `pentVar₄ R S R' S'` read through
the counit of `R ⊗ a_{S,R',S'} ⊣ R ⊗ a•_{S,R',S'}`. -/
def cyclicShiftThetaMidFrame (R R' S S' : B) :
    assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≅ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' :=
  varSrcFirst (whiskerLeftEquivCounit R (assocCounit S R' S')) (pentVar₄ R S R' S')

/-- `pentVar₄ R S R' S'` followed by the kill's cell (1) (the unit `R ⊗ η_{S,R',S'}`) is the Θ middle frame cell under `R ⊗ a_{S,R',S'}` (FBΘ-0). -/
theorem pentVar₄_unit_eq_thetaMidFrame (R R' S S' : B) :
    (pentVar₄ R S R' S').hom ≫ (λ_ _).inv ≫ (whiskerLeftEquivUnit R (assocUnit S R' S')).hom ▷ assocInv R (S ⊗ R') S' =
      (𝟙 R ⊗ₘ assoc S R' S') ◁ (cyclicShiftThetaMidFrame R R' S S').hom ≫ (α_ (𝟙 R ⊗ₘ assoc S R' S') (𝟙 R ⊗ₘ assocInv S R' S') (assocInv R (S ⊗ R') S')).inv :=
  unit_hom_eq_whiskerLeft_varSrcFirst (whiskerLeftEquivUnit R (assocUnit S R' S')) (whiskerLeftEquivCounit R (assocCounit S R' S'))
    (whiskerLeftEquiv_left_triangle R (assocUnit S R' S') (assocCounit S R' S') (assocUnit_assocCounit_left S R' S'))
    (pentVar₄ R S R' S')

/-- The kill's cell (1), `(whiskerLeftEquivCounit R (assocUnit S R' S').symm).symm`, is the unit `whiskerLeftEquivUnit R (assocUnit S R' S')`. -/
theorem killThetaL_unit_eq (R R' S S' : B) :
    (whiskerLeftEquivCounit R (assocUnit S R' S').symm).symm = whiskerLeftEquivUnit R (assocUnit S R' S') := by
  rw [whiskerLeftEquivCounit_symm_eq, Iso.symm_symm_eq]

/-- Brick FBΘ, right-hand side: yΘ2's remaining hexagon `(tensorRightIso₃₃ (hexR R S R') S')⁻¹` (the closing of `WordL`'s `− ⊗ S'` triple), then frame cells
only — `cyclicShiftThetaMidFrame` on `a•_{R,S,R'⊗S'} ⊙ a•_{R⊗S,R',S'} ⊙ (a_{R,S,R'} ⊗ S')`, `cyclicShiftThetaFrontFrame` on `Front ⊙ a_{R,S'⊗S,R'}`,
B3's tail cell on `(a_{S,R',R} ⊗ S') ⊙ a_{S,R'⊗R,S'} ⊙ Back ⊙ a•_{Q,R,S'}`. -/
def cyclicShiftThetaFPartFrame (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assocInv (S ⊗ R') R S' ≅
      assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) ≫ assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S')
      (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S').symm (assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S')) ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')))
      (whiskerRightIso (cyclicShiftThetaMidFrame R R' S S') ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S')) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaFrontFrame R R' S S') ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S')) (blockBraidHalfLBackTail R R' S S') ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
