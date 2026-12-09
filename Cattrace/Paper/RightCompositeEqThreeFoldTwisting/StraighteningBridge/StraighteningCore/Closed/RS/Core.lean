import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RS.Core.Hand
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RS.Core.Casts
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RS.Core.Right
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-!
# `rcrRS_squares`, the core (G1 text-protocol hand, 2026-10-31)

The three component facts of G4's `RSSquares` (`…/Closed/RS.lean`), proved by hand from the Σ-library and the cast kit:

* `rs_hW`, `rs_hand_start`: the hand's start block is the cast `openFrameR (𝟙 X) = hsRAWord0` (`Core/Hand`);
* `rs_gen_start`: the generated side's start is that cast followed by the engine route `rcl1A ≪≫ rcrS0_bridge`.

The last is a square of casts around the common 2-cell `rsW = (Ey ⊙ bp) ◁ ((Σ_{N, E8L} ; (ins ⊗ 𝟙) ▷ (1 ⊗ E8L)) ▷ rest)`: the
hand's run is conjugate to it (`rs_left`: the two insertions `rs_insL`, the cast chain `rs_castChain`, the Σ-chain `rs_sigmaChain`,
glued by the naturality `blockInterchange_natural_left` of the interchanger in the inserted cell), and so is the generated side
(`rs_right`); two 2-cells conjugate to one cell are equal up to the casts of their endpoints (`rs_eq_of_castConj`).

`RS.lean` builds the structure from these with the trivial κ-runs (shape (a) of G4's design): `Rroute = κs = rcl1A ≪≫ rcrS0_bridge`,
`κe = Iso.refl`, `Z₀ = Z₁ = rcrS0`.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace.RSCore
open TwoDualizableData MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory Cattrace.CastConj
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid
noncomputable section

omit [SymmetricMonoidalBicategory B] in
/-- Two 2-cells conjugate by casts to one cell, with the same target, are equal up to the cast of their sources. -/
theorem rs_eq_of_castConj {X Y : B} {s t sL sR t' : X ⟶ Y} {W : s ⟶ t} {L : sL ⟶ t'} {R : sR ⟶ t'}
    (hL : CastConj W L) (hR : CastConj W R) (h : sR = sL) : R = eqToHom h ≫ L := by
  obtain ⟨p, q, rfl⟩ := hL; obtain ⟨p', q', rfl⟩ := hR
  simp only [eqToHom_trans_assoc]

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The cast cells of the hand's run, chained. -/
abbrev rsK := (rcl1AStep3 d M N P).hom ≫ (rcl1AStep4 d M N P).hom ≫ (rcbStep1 d M N P).hom ≫ (rcbStep2 d M N P).hom ≫
    (rcbStep3 d M N P).hom ≫ (rcbStep4 d M N P).hom ≫ (rcbStep5 d M N P).hom ≫ (rcbStep6 d M N P).hom ≫ (rcbStep7 d M N P).hom ≫
    (rcbStep8 d M N P).hom ≫ (rcbStep9 d M N P).hom ≫ (rcbStep10 d M N P).hom ≫ (rcbStep11 d M N P).hom ≫ (rcbStep12 d M N P).hom ≫
    (rcbStep13 d M N P).hom ≫ (rcbStep14 d M N P).hom ≫ (rcbStep15 d M N P).hom ≫ (rcbStep16 d M N P).hom ≫ (rcbStep17 d M N P).hom
/-- The Σ-cells of the bridge, chained. -/
abbrev rsSig := (rcbStep18 d M N P).hom ≫ (rcbStep19 d M N P).hom ≫ (rcbStep20 d M N P).hom ≫ (rcbStep21 d M N P).hom ≫
    (rcbStep22 d M N P).hom

/-- **The hand's side**: the engine route `rcl1A ⊙ rcrS0_bridge` is conjugate by casts to the common cell `rsW`. -/
theorem rs_left : CastConj (rsW d M N P) ((rcl1A d M N P).hom ≫ (rcrS0_bridge d M N P).hom) := by
  have eL : (rcl1A d M N P).hom ≫ (rcrS0_bridge d M N P).hom =
      ((rcl1AStep1 d M N P).hom ≫ (rcl1AStep2 d M N P).hom) ≫ rsK d M N P ≫ rsSig d M N P := by
    simp only [rcl1A, rcrS0_bridge, rsK, rsSig, Iso.trans_hom, Category.assoc]
  have eW : rsW d M N P = rsPre d ◁ (((𝟙 A ⊗ₘ rsE8L d) ◁ rsJ' d N) ▷ rsRest d M P) ≫
      rsPre d ◁ ((blockInterchange (d.TStar ≫ N ≫ d.T) (rsE8L d)).hom ▷ rsRest d M P) := by
    simp only [rsW, rsJ, rsJ']
    rw [← blockInterchange_natural_left]
    simp only [comp_whiskerRight, whiskerLeft_comp]
  rw [eL, eW]
  exact CastConj.comp (rs_insL d M N P) (CastConj.comp_left (rs_castChain d M N P) (rs_sigmaChain d M N P))

/-- **`gen_start`**: the generated side's start is the cast `rs_hW` followed by the engine route. -/
theorem rs_gen_start :
    ((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫
          (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
        (rcrWplusPre d N P ◁ ((topSinkUnnest A d.dual d.coevDual).inv ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        𝟙 (rcrS0 d M N P) = eqToHom (rs_hW d M N P) ≫ (rcl1A d M N P ≪≫ rcrS0_bridge d M N P).hom := by
  rw [Iso.trans_hom]
  exact rs_eq_of_castConj (rs_left d M N P) (rs_right d M N P) (rs_hW d M N P)

end
end Cattrace.RSCore
