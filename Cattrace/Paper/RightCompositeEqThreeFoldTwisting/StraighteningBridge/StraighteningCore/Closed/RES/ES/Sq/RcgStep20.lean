import Cattrace.Paper.CompareThreeShadowsPentagonRightBraid
import Cattrace.Paper.CompareThreeShadowsPentagonRightCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Frames
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Boundaries
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.E
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Bridge
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Fold
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R1
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R10
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R11
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R12
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R13
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R14
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R15
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R16
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R17
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R18
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R19
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R2
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R20
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R21
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R22
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R23
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R24
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R25
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R26
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R27
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R28
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R3
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R4
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R5
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R6
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R7
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R8
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R9
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Words
import Cattrace.Paper.ThreeFoldTwistingGamma2SlotR.Stage2
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.WholeCells
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.KC.P35
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcrRES: the κ-square of the Σ step `rcgStep20` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR41` (κ of the word before) and `kR42` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcrRES

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- The Σ-sequences differ: κ(w) [('C2', 'E6'), ('Ca', 'M'), ('Ca', 'N'), ('Ed', 'P'), ('Ca', 'P'), ('Ed', 'E6')], the side [('Ca', 'M'), ('C2', 'E6'), ('Ca', 'N'), ('Ed', 'P'), ('Ca', 'P'), ('Ed', 'E6')]. -/
@[reassoc]
theorem kapSq_rcgStep20 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep20 d M N P).hom ≫ (RcrRES.kR42C d M N P).hom = (RcrRES.kR41C d M N P).hom := by
  -- REORDER (hand J): κ(w) carries the top pair `C2` after `b` and `E6` past `C2` (depths 12/13) BEFORE the four moves of the box `M`
  -- (past `Ca`, `jEb`, `bp`, `jEy`; depths 7, 6, 5, 4), the side AFTER them; the deep pair acts on the rest below each `M` swap, so four far
  -- commutations (`sigma_far_comm`, the pair merged into its `θ`) carry it back through the four swaps, where it meets κ(w)'s own first two
  -- cells; the tails are the same cells under the other run's names (`rfl`), as is the bookkeeping cell `kR42Aux1 = kR41Aux1`.
  have eA : RcrRES.kR42Aux1 d M N P = RcrRES.kR41Aux1 d M N P := rfl
  have far : (rcgStep20 d M N P).hom ≫ ((RcrRES.kR42Step1 d M N P).hom ≫ ((RcrRES.kR42Step2 d M N P).hom ≫ ((RcrRES.kR42Step3 d M N P).hom ≫
        ((RcrRES.kR42Step4 d M N P).hom ≫ (RcrRES.kR42Step5 d M N P).hom)))) =
      (RcrRES.kR41Step1 d M N P).hom ≫ ((RcrRES.kR41Step2 d M N P).hom ≫ ((RcrRES.kR41Step3 d M N P).hom ≫ ((RcrRES.kR41Step4 d M N P).hom ≫
        ((RcrRES.kR41Step5 d M N P).hom ≫ (RcrRES.kR41Step6 d M N P).hom)))) := by
    simp only [rcgStep20, RcrRES.kR42Step1, RcrRES.kR42Step2, RcrRES.kR42Step3, RcrRES.kR42Step4, RcrRES.kR42Step5, RcrRES.kR41Step1,
      RcrRES.kR41Step2, RcrRES.kR41Step3, RcrRES.kR41Step4, RcrRES.kR41Step5, RcrRES.kR41Step6, eA, Iso.trans_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.symm_hom]
    -- `sigma_far_comm` in the flattened spelling (the frame dissolved into the chain); the last rewrite closes the goal
    have FAR0 : ∀ {a b c e e' : B} {f₁ : a ⟶ e} {f₂ : e ⟶ b} {g₁ : a ⟶ e'} {g₂ : e' ⟶ b} {S S' : b ⟶ c} (σ : f₁ ≫ f₂ ≅ g₁ ≫ g₂) (θ : S ⟶ S'),
        (α_ f₁ f₂ S).inv ≫ σ.hom ▷ S ≫ (α_ g₁ g₂ S).hom ≫ g₁ ◁ (g₂ ◁ θ) =
          f₁ ◁ (f₂ ◁ θ) ≫ (α_ f₁ f₂ S').inv ≫ σ.hom ▷ S' ≫ (α_ g₁ g₂ S').hom := fun σ θ => by
      simpa only [Category.assoc] using sigma_far_comm σ θ
    simp only [← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp_assoc, Category.assoc]
    rw [FAR0 (blockInterchange M (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))))))]
    simp only [← Bicategory.whiskerLeft_comp_assoc, Category.assoc]
    rw [FAR0 (blockInterchange M (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))))))]
    simp only [← Bicategory.whiskerLeft_comp_assoc, Category.assoc]
    rw [FAR0 (blockInterchange M (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))))))]
    simp only [← Bicategory.whiskerLeft_comp_assoc, Category.assoc]
    rw [FAR0 (blockInterchange M (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))))))]
  have e6 : (RcrRES.kR42Step6 d M N P).hom = (RcrRES.kR41Step7 d M N P).hom := rfl
  have e7 : (RcrRES.kR42Step7 d M N P).hom = (RcrRES.kR41Step8 d M N P).hom := rfl
  have e8 : (RcrRES.kR42Step8 d M N P).hom = (RcrRES.kR41Step9 d M N P).hom := rfl
  have e9 : (RcrRES.kR42Step9 d M N P).hom = (RcrRES.kR41Step10 d M N P).hom := rfl
  have e10 : (RcrRES.kR42Step10 d M N P).hom = (RcrRES.kR41Step11 d M N P).hom := rfl
  have e11 : (RcrRES.kR42Step11 d M N P).hom = (RcrRES.kR41Step12 d M N P).hom := rfl
  have e12 : (RcrRES.kR42Step12 d M N P).hom = (RcrRES.kR41Step13 d M N P).hom := rfl
  have e13 : (RcrRES.kR42Step13 d M N P).hom = (RcrRES.kR41Step14 d M N P).hom := rfl
  have e14 : (RcrRES.kR42Step14 d M N P).hom = (RcrRES.kR41Step15 d M N P).hom := rfl
  have e15 : (RcrRES.kR42Step15 d M N P).hom = (RcrRES.kR41Step16 d M N P).hom := rfl
  have e16 : (RcrRES.kR42Step16 d M N P).hom = (RcrRES.kR41Step17 d M N P).hom := rfl
  simp only [RcrRES.kR41C, RcrRES.kR42C, Iso.trans_hom]
  rw [reassoc_of% far, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16]


end

end RcrRES

end TwoDualizableData

end Cattrace
