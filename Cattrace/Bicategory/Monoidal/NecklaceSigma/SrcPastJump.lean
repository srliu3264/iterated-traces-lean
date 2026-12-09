import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# A source carried past a jumped event (`CastConj.srcBottomPast_jump_right`)

The κ-square heads of class C ("a jump at the pair"): κ(w)'s Σ-step carries the source `S` past the jumped spelling `E` of an
event, with the crossings `X` of its jumps following the pair, while the side's Σ-step carries `S` past the unjumped spelling
`E' = E ≫ X`. The two swaps are conjugate: `srcBottomPast_comp` splits `srcBottomPast S (E ≫ X)` into the carry past `E`
whiskered by `X` and the carry past `X`, and the latter is a cast (the κ-run's own "source past crossing" bricks).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory

section Symmetric


variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The carry of `S` past a composite is a cast when the carries past the factors are (`srcBottomPast_comp`: the pasting of the two
carries and the `tlComp₂₁` regrouping, all casts). For the crossings `X = c₁ ≫ c₂ ≫ …` of a jumped event: from the κ-run's own
"source past crossing" bricks. -/
theorem IsCastIso.srcBottomPast_comp [Bicategory.Strict B] {R R' R'' z₁ z₂ : B} {S : unitObj B ⟶ z₁ ⊗ z₂} {E₁ : R ⟶ R'} {E₂ : R' ⟶ R''}
    (h₁ : IsCastIso (srcBottomPast S E₁)) (h₂ : IsCastIso (srcBottomPast S E₂)) : IsCastIso (srcBottomPast S (E₁ ≫ E₂)) := by
  rw [Cattrace.srcBottomPast_comp]
  refine IsCastIso.trans ?_ (IsCastIso.whiskerLeftIso _ (isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _)))
  unfold squarePaste
  exact IsCastIso.trans (IsCastIso.associator _ _ _) (IsCastIso.trans (IsCastIso.whiskerLeftIso _ h₂)
    (IsCastIso.trans (IsCastIso.associator _ _ _).symm (IsCastIso.trans (IsCastIso.whiskerRightIso h₁ _) (IsCastIso.associator _ _ _))))

/-- `S` carried past `E` and then (as the whiskered tail `(𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ X)) ≫ Rs`) past the cast `X`, against `S` carried past
`E' = E ≫ X` with the tail `Rs`: the two engine splices are conjugate when `srcBottomPast S X` is a cast. -/
theorem CastConj.srcBottomPast_jump_right [Bicategory.Strict B] {R R' R'' z₁ z₂ T : B} (S : unitObj B ⟶ z₁ ⊗ z₂)
    {E : R ⟶ R'} {X : R' ⟶ R''} {E' : R ⟶ R''} (hE : E' = E ≫ X) (hX : IsCastIso (srcBottomPast S X))
    {Sa : z₁ ⊗ (z₂ ⊗ R') ⟶ T} {Rs : z₁ ⊗ (z₂ ⊗ R'') ⟶ T} (hS : Sa = (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ X)) ≫ Rs) :
    CastConj ((α_ E (lunitInv R' ≫ (S ⊗ₘ 𝟙 R') ≫ assoc z₁ z₂ R') Sa).inv ≫ (srcBottomPast S E).hom ▷ Sa ≫
        (α_ (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E)) Sa).hom)
      ((α_ E' (lunitInv R'' ≫ (S ⊗ₘ 𝟙 R'') ≫ assoc z₁ z₂ R'') Rs).inv ≫ (srcBottomPast S E').hom ▷ Rs ≫
        (α_ (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E')) Rs).hom) := by
  subst hE; subst hS
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv ?_
  refine CastConj.cast_right ?_ (IsCastIso.associator _ _ _)
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_
  refine CastConj.comp_right ?_ (IsCastIso.associator _ _ _)
  rw [Cattrace.srcBottomPast_comp, Iso.trans_hom, squarePaste_hom, whiskerLeftIso_hom, whiskerRight_comp]
  simp only [comp_whiskerRight, Category.assoc]
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv ?_
  refine CastConj.cast_right ?_ (IsCastIso.associator _ _ _)
  refine CastConj.comp_left ((IsCastIso.associator _ _ _).whiskerRight _) ?_
  refine CastConj.comp_left ((hX.whiskerLeft _).whiskerRight _) ?_
  refine CastConj.comp_left ((IsCastIso.associator _ _ _).inv.whiskerRight _) ?_
  refine CastConj.comp_right (CastConj.refl _) ?_
  exact IsCast.comp ((IsCastIso.associator _ _ _).whiskerRight _)
    (((isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _)).whiskerLeft _).whiskerRight _)


/-- A box `f` passing the two events `g₁`, `g₂` of an open pair one after the other (the engine's two swaps, `(blockInterchange f gᵢ).symm`
spliced), against the box passing the closed pair `G = g₁ ≫ g₂` in one swap: conjugate (the C5 cocycle `blockInterchange_comp_right_castConj`
read backwards, the regrouping casts erased). The tail after the first swap is the second event followed by `R`, the rest of the word. -/
theorem CastConj.blockInterchange_pair_right [Bicategory.Strict B] {X X' Y Y' Y'' T : B} (f : X ⟶ X') (g₁ : Y ⟶ Y') (g₂ : Y' ⟶ Y'')
    {G : Y ⟶ Y''} (hG : G = g₁ ≫ g₂) {R : X' ⊗ Y'' ⟶ T} :
    CastConj
      (((α_ (f ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ g₁) ((𝟙 X' ⊗ₘ g₂) ≫ R)).inv ≫ (blockInterchange f g₁).inv ▷ ((𝟙 X' ⊗ₘ g₂) ≫ R) ≫
          (α_ (𝟙 X ⊗ₘ g₁) (f ⊗ₘ 𝟙 Y') ((𝟙 X' ⊗ₘ g₂) ≫ R)).hom) ≫
        (𝟙 X ⊗ₘ g₁) ◁ ((α_ (f ⊗ₘ 𝟙 Y') (𝟙 X' ⊗ₘ g₂) R).inv ≫ (blockInterchange f g₂).inv ▷ R ≫ (α_ (𝟙 X ⊗ₘ g₂) (f ⊗ₘ 𝟙 Y'') R).hom))
      ((α_ (f ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ G) R).inv ≫ (blockInterchange f G).inv ▷ R ≫ (α_ (𝟙 X ⊗ₘ G) (f ⊗ₘ 𝟙 Y'') R).hom) := by
  subst hG
  -- the cocycle, inverted: Σ(f, g₁ ≫ g₂).inv is conjugate to Σ(f,g₁).inv ▷ _ ≫ α ≫ _ ◁ Σ(f,g₂).inv
  have hc : CastConj ((whiskerLeftIso (𝟙 X ⊗ₘ g₁) (blockInterchange f g₂) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (blockInterchange f g₁) (𝟙 X' ⊗ₘ g₂)).hom) (blockInterchange f (g₁ ≫ g₂)).hom := by
    simpa only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] using
      blockInterchange_comp_right_castConj f g₁ g₂
  have hi := hc.inv
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc] at hi
  -- θ: peel the outer associators, whisker the inverted cocycle by R
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_
  refine CastConj.comp_right ?_ (IsCastIso.associator _ _ _)
  refine CastConj.trans (hi.whiskerRight R) ?_
  -- W against ((Σ₁.inv ▷ _ ≫ α ≫ _ ◁ Σ₂.inv) ▷ R): distribute the whiskerings and peel the casts
  simp only [comp_whiskerRight, whiskerRight_comp, whiskerLeft_comp, whisker_assoc, Category.assoc]
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv ?_
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv ?_
  refine CastConj.comp (CastConj.refl _) ?_
  refine CastConj.cast_left (IsCastIso.associator _ _ _) ?_
  refine CastConj.cast_left (IsCastIso.associator _ _ _) ?_
  refine CastConj.cast_left ((IsCastIso.associator _ _ _).inv.whiskerLeft _) ?_
  refine CastConj.comp_left ((IsCastIso.associator _ _ _).whiskerRight _) ?_
  refine CastConj.comp_left (IsCastIso.associator _ _ _) ?_
  refine CastConj.cast_right ?_ ((IsCastIso.associator _ _ _).whiskerLeft _)
  refine CastConj.comp_right ?_ (IsCastIso.associator _ _ _).inv
  exact CastConj.refl _

end Symmetric

end Cattrace
