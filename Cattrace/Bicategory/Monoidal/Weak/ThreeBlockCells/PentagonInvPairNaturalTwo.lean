import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShiftL3POpen

/-!
# Two letters past `pentagonInvPair`, and `pentSrc₄` at a three-letter composite

Generic bricks for (K2a) (`post_link_assoc_k2a`, EVAL_LINK_PLAN.md §5e-(I') (K2'), wave 2b). Letters `f : W₀ ⟶ W₁`, `g : W₁ ⟶ W₂` sit as
`U_X ⊗ (U_{Y⊗Z} ⊗ f) ⊙ U_X ⊗ (U_{Y⊗Z} ⊗ g)` before `U_X ⊗ a_{Y,Z,W₂}` (the chain: `U_P ⊗ E'_S`, `r_P` before `U_{R'} ⊗ a_{R,P',P}`).

* `pentTgt₄_two_interleave`: the eight letterwise passages of the two letters through the four target letters of `pentagonInvPair X Y Z −`
  in the chain's INTERLEAVED order (`g` then `f` at each letter: `assocInvNatLast`, `interchanger⁻¹`, `k16Gen (X⊗Y) Z ⁻¹`,
  `k16Gen X Y (U_Z ⊗ −)⁻¹`) equal `pentTgt₄ X Y Z g` under `U_X ⊗ (U_{Y⊗Z} ⊗ f) ◁ −` then `pentTgt₄ X Y Z f ▷ −` (six `whisker_exchange`s
  and `pentTgt₄_eq`).
* `pentagonInvPair_natural₄_two_seq`: `pentagonInvPair_natural₄` for `g` under `U_X ⊗ (U_{Y⊗Z} ⊗ f) ◁ −`, then for `f`.
* `pentagonInvPair_natural₄_two`: the two together — the chain's form (N1's pieces 9 and 13–24 after the mate step and wave 2a →
  `pentSrc₄ g`, `pentSrc₄ f`, `pentagonInvPair X Y Z W₀` with the letters behind).
* `pentSrc₄_comp₃`: `pentSrc₄ X Y Z (f ≫ g ≫ h)` followed by N2[4]'s 3-deep 3-split of `U_X ⊗ (U_Y ⊗ (U_Z ⊗ (f ⊙ g ⊙ h)))` equals θ₁'s
  2-deep 3-split of `U_X ⊗ (U_{Y⊗Z} ⊗ (f ⊙ g ⊙ h))` followed by `pentSrc₄` at `h`, `g`, `f` (`k16Gen_comp₃_inv` under `U_X ⊗ (−)`).
G3 hand UE, text protocol for G1 hands, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section TwoLetters

variable (X Y Z : B) {W₀ W₁ W₂ : B} (f : W₀ ⟶ W₁) (g : W₁ ⟶ W₂)

set_option maxHeartbeats 3200000 in
/-- **The eight interleaved passages are `pentTgt₄ g` then `pentTgt₄ f`.** Word `U_X ⊗ (U_{Y⊗Z} ⊗ f) ⊙ U_X ⊗ (U_{Y⊗Z} ⊗ g) ⊙ a•_{X,Y⊗Z,W₂} ⊙
(a•_{X,Y,Z} ⊗ U_{W₂}) ⊙ a_{X⊗Y,Z,W₂} ⊙ a_{X,Y,Z⊗W₂}`; `g` then `f` pass `a•_{X,Y⊗Z,−}` (`assocInvNatLast`), `a•_{X,Y,Z} ⊗ U` (`interchanger⁻¹`),
`a_{X⊗Y,Z,−}` (`k16Gen (X⊗Y) Z ⁻¹`), `a_{X,Y,Z⊗−}` (`k16Gen X Y (U_Z ⊗ −)⁻¹`). Proof (natural language): the passage of `f` through letter k
and the passage of `g` through letter k+1 act on disjoint segments of the word: six `whisker_exchange`s (f@1↔g@2, f@1↔g@3, f@2↔g@3,
f@1↔g@4, f@2↔g@4, f@3↔g@4) bring all of `g`'s passages before all of `f`'s; `pentTgt₄_eq` (rfl) reads each block of four as `pentTgt₄`;
`bicategory` for the regroupings. -/
theorem pentTgt₄_two_interleave :
    (𝟙 _ ⊗≫
      (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ ((assocInvNatLast X (Y ⊗ Z) g).hom ▷
        ((assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ⊗≫
      (assocInvNatLast X (Y ⊗ Z) f).hom ▷
        ((𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ g) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂)) ⊗≫
      (assocInv X (Y ⊗ Z) W₀ ≫ (𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ f)) ◁ ((interchanger (assocInv X Y Z) g).inv ▷
        (assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ⊗≫
      assocInv X (Y ⊗ Z) W₀ ◁ ((interchanger (assocInv X Y Z) f).inv ▷
        ((𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ g) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ⊗≫
      (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ (𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ f)) ◁
        ((k16Gen (X ⊗ Y) Z g).inv ▷ assoc X Y (Z ⊗ W₂)) ⊗≫
      (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀)) ◁
        ((k16Gen (X ⊗ Y) Z f).inv ▷ ((𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ assoc X Y (Z ⊗ W₂))) ⊗≫
      (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ (𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ f))) ◁
        (k16Gen X Y (𝟙 Z ⊗ₘ g)).inv ⊗≫
      (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀) ◁
        ((k16Gen X Y (𝟙 Z ⊗ₘ f)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)))) ⊗≫ 𝟙 _ :
      ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ≫
          (assocInv X (Y ⊗ Z) W₂ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂)) ⟶
        (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ assoc X Y (Z ⊗ W₀)) ≫
          ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) =
    𝟙 _ ⊗≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ pentTgt₄ X Y Z g ⊗≫
      pentTgt₄ X Y Z f ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ⊗≫ 𝟙 _ := by
  -- the passage of `f` through letter k and that of `g` through letter k' > k act on disjoint segments of the word: six
  -- `whisker_exchange`s (f@1↔g@2, f@2↔g@3, f@3↔g@4; f@1↔g@3, f@2↔g@4; f@1↔g@4) in three odd-even rounds bring all of `g`'s
  -- passages before all of `f`'s; `pentTgt₄_eq` (rfl) reads each block of four as `pentTgt₄`; `bicategory` for the regroupings.
  have ex1 : (assocInvNatLast X (Y ⊗ Z) f).hom ▷ _ ≫ (assocInv X (Y ⊗ Z) W₀ ≫ (𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ f)) ◁ ((interchanger (assocInv X Y Z) g).inv ▷ (assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) =
      ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ assocInv X (Y ⊗ Z) W₁) ◁ ((interchanger (assocInv X Y Z) g).inv ▷ (assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ≫ (assocInvNatLast X (Y ⊗ Z) f).hom ▷ _ := (whisker_exchange _ _).symm
  have ex2 : (interchanger (assocInv X Y Z) f).inv ▷ _ ≫ ((assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ (𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ f)) ◁ ((k16Gen (X ⊗ Y) Z g).inv ▷ assoc X Y (Z ⊗ W₂)) =
      ((𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ f) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₁)) ◁ ((k16Gen (X ⊗ Y) Z g).inv ▷ assoc X Y (Z ⊗ W₂)) ≫ (interchanger (assocInv X Y Z) f).inv ▷ _ := (whisker_exchange _ _).symm
  have ex3 : (k16Gen (X ⊗ Y) Z f).inv ▷ _ ≫ (assoc (X ⊗ Y) Z W₀ ≫ (𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ f))) ◁ ((k16Gen X Y (𝟙 Z ⊗ₘ g)).inv) =
      ((𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ f) ≫ assoc (X ⊗ Y) Z W₁) ◁ ((k16Gen X Y (𝟙 Z ⊗ₘ g)).inv) ≫ (k16Gen (X ⊗ Y) Z f).inv ▷ _ := (whisker_exchange _ _).symm
  have ex4 : (assocInvNatLast X (Y ⊗ Z) f).hom ▷ _ ≫ (assocInv X (Y ⊗ Z) W₀ ≫ (𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ f)) ◁ ((assocInv X Y Z ⊗ₘ 𝟙 W₁) ◁ ((k16Gen (X ⊗ Y) Z g).inv ▷ assoc X Y (Z ⊗ W₂))) =
      ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ assocInv X (Y ⊗ Z) W₁) ◁ ((assocInv X Y Z ⊗ₘ 𝟙 W₁) ◁ ((k16Gen (X ⊗ Y) Z g).inv ▷ assoc X Y (Z ⊗ W₂))) ≫ (assocInvNatLast X (Y ⊗ Z) f).hom ▷ _ := (whisker_exchange _ _).symm
  have ex5 : (interchanger (assocInv X Y Z) f).inv ▷ _ ≫ ((assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ (𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ f)) ◁ (assoc (X ⊗ Y) Z W₁ ◁ (k16Gen X Y (𝟙 Z ⊗ₘ g)).inv) =
      ((𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ f) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₁)) ◁ (assoc (X ⊗ Y) Z W₁ ◁ (k16Gen X Y (𝟙 Z ⊗ₘ g)).inv) ≫ (interchanger (assocInv X Y Z) f).inv ▷ _ := (whisker_exchange _ _).symm
  have ex6 : (assocInvNatLast X (Y ⊗ Z) f).hom ▷ _ ≫ (assocInv X (Y ⊗ Z) W₀ ≫ (𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ f)) ◁ (((assocInv X Y Z ⊗ₘ 𝟙 W₁) ≫ assoc (X ⊗ Y) Z W₁) ◁ (k16Gen X Y (𝟙 Z ⊗ₘ g)).inv) =
      ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ assocInv X (Y ⊗ Z) W₁) ◁ (((assocInv X Y Z ⊗ₘ 𝟙 W₁) ≫ assoc (X ⊗ Y) Z W₁) ◁ (k16Gen X Y (𝟙 Z ⊗ₘ g)).inv) ≫ (assocInvNatLast X (Y ⊗ Z) f).hom ▷ _ := (whisker_exchange _ _).symm
  calc _ = (𝟙 _ ⊗≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ ((assocInvNatLast X (Y ⊗ Z) g).hom ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ⊗≫ ((assocInvNatLast X (Y ⊗ Z) f).hom ▷ _ ≫ (assocInv X (Y ⊗ Z) W₀ ≫ (𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ f)) ◁ ((interchanger (assocInv X Y Z) g).inv ▷ (assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂)))) ⊗≫ assocInv X (Y ⊗ Z) W₀ ◁ ((interchanger (assocInv X Y Z) f).inv ▷ _ ≫ ((assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ (𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ f)) ◁ ((k16Gen (X ⊗ Y) Z g).inv ▷ assoc X Y (Z ⊗ W₂))) ⊗≫ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀)) ◁ ((k16Gen (X ⊗ Y) Z f).inv ▷ _ ≫ (assoc (X ⊗ Y) Z W₀ ≫ (𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ f))) ◁ ((k16Gen X Y (𝟙 Z ⊗ₘ g)).inv)) ⊗≫ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀) ◁ ((k16Gen X Y (𝟙 Z ⊗ₘ f)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)))) ⊗≫ 𝟙 _ :
          ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ≫ (assocInv X (Y ⊗ Z) W₂ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂)) ⟶ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ assoc X Y (Z ⊗ W₀)) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ ((assocInvNatLast X (Y ⊗ Z) g).hom ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ⊗≫ (((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ assocInv X (Y ⊗ Z) W₁) ◁ ((interchanger (assocInv X Y Z) g).inv ▷ (assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ≫ (assocInvNatLast X (Y ⊗ Z) f).hom ▷ _) ⊗≫ assocInv X (Y ⊗ Z) W₀ ◁ (((𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ f) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₁)) ◁ ((k16Gen (X ⊗ Y) Z g).inv ▷ assoc X Y (Z ⊗ W₂)) ≫ (interchanger (assocInv X Y Z) f).inv ▷ _) ⊗≫ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀)) ◁ (((𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ f) ≫ assoc (X ⊗ Y) Z W₁) ◁ ((k16Gen X Y (𝟙 Z ⊗ₘ g)).inv) ≫ (k16Gen (X ⊗ Y) Z f).inv ▷ _) ⊗≫ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀) ◁ ((k16Gen X Y (𝟙 Z ⊗ₘ f)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)))) ⊗≫ 𝟙 _ :
          ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ≫ (assocInv X (Y ⊗ Z) W₂ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂)) ⟶ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ assoc X Y (Z ⊗ W₀)) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) := by
        rw [ex1, ex2, ex3]
    _ = (𝟙 _ ⊗≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ ((assocInvNatLast X (Y ⊗ Z) g).hom ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ⊗≫ ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ assocInv X (Y ⊗ Z) W₁) ◁ ((interchanger (assocInv X Y Z) g).inv ▷ (assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ⊗≫ ((assocInvNatLast X (Y ⊗ Z) f).hom ▷ _ ≫ (assocInv X (Y ⊗ Z) W₀ ≫ (𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ f)) ◁ ((assocInv X Y Z ⊗ₘ 𝟙 W₁) ◁ ((k16Gen (X ⊗ Y) Z g).inv ▷ assoc X Y (Z ⊗ W₂)))) ⊗≫ assocInv X (Y ⊗ Z) W₀ ◁ ((interchanger (assocInv X Y Z) f).inv ▷ _ ≫ ((assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ (𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ f)) ◁ (assoc (X ⊗ Y) Z W₁ ◁ (k16Gen X Y (𝟙 Z ⊗ₘ g)).inv)) ⊗≫ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀)) ◁ ((k16Gen (X ⊗ Y) Z f).inv ▷ (assoc X Y (Z ⊗ W₁) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) ⊗≫ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀) ◁ ((k16Gen X Y (𝟙 Z ⊗ₘ f)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)))) ⊗≫ 𝟙 _ :
          ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ≫ (assocInv X (Y ⊗ Z) W₂ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂)) ⟶ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ assoc X Y (Z ⊗ W₀)) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ ((assocInvNatLast X (Y ⊗ Z) g).hom ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ⊗≫ ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ assocInv X (Y ⊗ Z) W₁) ◁ ((interchanger (assocInv X Y Z) g).inv ▷ (assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ⊗≫ (((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ assocInv X (Y ⊗ Z) W₁) ◁ ((assocInv X Y Z ⊗ₘ 𝟙 W₁) ◁ ((k16Gen (X ⊗ Y) Z g).inv ▷ assoc X Y (Z ⊗ W₂))) ≫ (assocInvNatLast X (Y ⊗ Z) f).hom ▷ _) ⊗≫ assocInv X (Y ⊗ Z) W₀ ◁ (((𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ f) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₁)) ◁ (assoc (X ⊗ Y) Z W₁ ◁ (k16Gen X Y (𝟙 Z ⊗ₘ g)).inv) ≫ (interchanger (assocInv X Y Z) f).inv ▷ _) ⊗≫ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀)) ◁ ((k16Gen (X ⊗ Y) Z f).inv ▷ (assoc X Y (Z ⊗ W₁) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) ⊗≫ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀) ◁ ((k16Gen X Y (𝟙 Z ⊗ₘ f)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)))) ⊗≫ 𝟙 _ :
          ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ≫ (assocInv X (Y ⊗ Z) W₂ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂)) ⟶ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ assoc X Y (Z ⊗ W₀)) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) := by
        rw [ex4, ex5]
    _ = (𝟙 _ ⊗≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ ((assocInvNatLast X (Y ⊗ Z) g).hom ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ⊗≫ ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ assocInv X (Y ⊗ Z) W₁) ◁ ((interchanger (assocInv X Y Z) g).inv ▷ (assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ⊗≫ ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ assocInv X (Y ⊗ Z) W₁ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₁)) ◁ ((k16Gen (X ⊗ Y) Z g).inv ▷ assoc X Y (Z ⊗ W₂)) ⊗≫ ((assocInvNatLast X (Y ⊗ Z) f).hom ▷ _ ≫ (assocInv X (Y ⊗ Z) W₀ ≫ (𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ f)) ◁ (((assocInv X Y Z ⊗ₘ 𝟙 W₁) ≫ assoc (X ⊗ Y) Z W₁) ◁ (k16Gen X Y (𝟙 Z ⊗ₘ g)).inv)) ⊗≫ assocInv X (Y ⊗ Z) W₀ ◁ ((interchanger (assocInv X Y Z) f).inv ▷ (assoc (X ⊗ Y) Z W₁ ≫ assoc X Y (Z ⊗ W₁) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) ⊗≫ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀)) ◁ ((k16Gen (X ⊗ Y) Z f).inv ▷ (assoc X Y (Z ⊗ W₁) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) ⊗≫ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀) ◁ ((k16Gen X Y (𝟙 Z ⊗ₘ f)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)))) ⊗≫ 𝟙 _ :
          ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ≫ (assocInv X (Y ⊗ Z) W₂ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂)) ⟶ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ assoc X Y (Z ⊗ W₀)) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ ((assocInvNatLast X (Y ⊗ Z) g).hom ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ⊗≫ ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ assocInv X (Y ⊗ Z) W₁) ◁ ((interchanger (assocInv X Y Z) g).inv ▷ (assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ⊗≫ ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ assocInv X (Y ⊗ Z) W₁ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₁)) ◁ ((k16Gen (X ⊗ Y) Z g).inv ▷ assoc X Y (Z ⊗ W₂)) ⊗≫ (((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ assocInv X (Y ⊗ Z) W₁) ◁ (((assocInv X Y Z ⊗ₘ 𝟙 W₁) ≫ assoc (X ⊗ Y) Z W₁) ◁ (k16Gen X Y (𝟙 Z ⊗ₘ g)).inv) ≫ (assocInvNatLast X (Y ⊗ Z) f).hom ▷ _) ⊗≫ assocInv X (Y ⊗ Z) W₀ ◁ ((interchanger (assocInv X Y Z) f).inv ▷ (assoc (X ⊗ Y) Z W₁ ≫ assoc X Y (Z ⊗ W₁) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) ⊗≫ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀)) ◁ ((k16Gen (X ⊗ Y) Z f).inv ▷ (assoc X Y (Z ⊗ W₁) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) ⊗≫ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀) ◁ ((k16Gen X Y (𝟙 Z ⊗ₘ f)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)))) ⊗≫ 𝟙 _ :
          ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ≫ (assocInv X (Y ⊗ Z) W₂ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂)) ⟶ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ assoc X Y (Z ⊗ W₀)) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) := by
        rw [ex6]
    _ = _ := by
        simp only [pentTgt₄_eq]
        bicategory

set_option maxHeartbeats 3200000 in
/-- **`pentagonInvPair_natural₄` for two letters, sequential form.** Proof (natural language): `pentagonInvPair_natural₄ X Y Z g` under
`U_X ⊗ (U_{Y⊗Z} ⊗ f) ◁ −` (`whiskerLeft_comp`), regroup (`bicategory`) so that `U_X ⊗ (U_{Y⊗Z} ⊗ f) ◁ (pentagonInvPair X Y Z W₁).hom ▷ −`
meets `pentTgt₄ X Y Z f ▷ −`, then `pentagonInvPair_natural₄ X Y Z f` (`comp_whiskerRight`); `bicategory` for the regroupings. -/
theorem pentagonInvPair_natural₄_two_seq :
    (((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ◁ (pentagonInvPair X Y Z W₂).hom ⊗≫
      (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ pentTgt₄ X Y Z g ⊗≫
      pentTgt₄ X Y Z f ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ⊗≫ 𝟙 _ :
      ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ≫ (𝟙 X ⊗ₘ assoc Y Z W₂) ⟶
        (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ assoc X Y (Z ⊗ W₀)) ≫
          ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) =
    𝟙 _ ⊗≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ pentSrc₄ X Y Z g ⊗≫
      pentSrc₄ X Y Z f ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ⊗≫
      (pentagonInvPair X Y Z W₀).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)))) ⊗≫ 𝟙 _ := by
  -- EI (G1), 2026-11-15: `pentagonInvPair_natural₄` for `g` under `F ◁ −` (after `(F ≫ G) ◁ pIP W₂` is read as `F ◁ (G ◁ pIP W₂)`),
  -- then for `f` under `− ▷ G₄` (after `F ◁ (pIP W₁ ▷ G₄)` is read as `(F ◁ pIP W₁) ▷ G₄`); `bicategory` for the three regroupings.
  have h₁ := pentagonInvPair_natural₄ X Y Z g
  have h₂ := pentagonInvPair_natural₄ X Y Z f
  calc _ = (𝟙 _ ⊗≫
        (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g)) ◁ (pentagonInvPair X Y Z W₂).hom ≫ pentTgt₄ X Y Z g) ⊗≫
        pentTgt₄ X Y Z f ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ⊗≫ 𝟙 _ :
        ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ≫ (𝟙 X ⊗ₘ assoc Y Z W₂) ⟶
          (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ assoc X Y (Z ⊗ W₀)) ≫
            ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) := by
        bicategory
    _ = (𝟙 _ ⊗≫
        (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ (pentSrc₄ X Y Z g ≫ (pentagonInvPair X Y Z W₁).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)))) ⊗≫
        pentTgt₄ X Y Z f ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ⊗≫ 𝟙 _ :
        ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ≫ (𝟙 X ⊗ₘ assoc Y Z W₂) ⟶
          (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ assoc X Y (Z ⊗ W₀)) ≫
            ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) := by
        rw [h₁]
    _ = (𝟙 _ ⊗≫
        (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ pentSrc₄ X Y Z g ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ (pentagonInvPair X Y Z W₁).hom ≫ pentTgt₄ X Y Z f) ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ⊗≫ 𝟙 _ :
        ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ≫ (𝟙 X ⊗ₘ assoc Y Z W₂) ⟶
          (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ assoc X Y (Z ⊗ W₀)) ≫
            ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) := by
        bicategory
    _ = (𝟙 _ ⊗≫
        (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ pentSrc₄ X Y Z g ⊗≫
        (pentSrc₄ X Y Z f ≫ (pentagonInvPair X Y Z W₀).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f)))) ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ⊗≫ 𝟙 _ :
        ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ≫ (𝟙 X ⊗ₘ assoc Y Z W₂) ⟶
          (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ assoc X Y (Z ⊗ W₀)) ≫
            ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) := by
        rw [h₂]
    _ = _ := by
        bicategory

set_option maxHeartbeats 3200000 in
/-- **Two letters past `pentagonInvPair`, the chain's form**: `(f ⊙ g) ◁ pIP(W₂)` and the eight interleaved passages equal `pentSrc₄ g`
under `f ◁ −`, `pentSrc₄ f ▷ −`, `pIP(W₀)` with the letters behind. Proof (natural language): `pentTgt₄_two_interleave` (the passages, after
the first piece, as `pentTgt₄ g` then `pentTgt₄ f`: regroup with `bicategory`, `rw`), then `pentagonInvPair_natural₄_two_seq`. -/
theorem pentagonInvPair_natural₄_two :
    (((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ◁ (pentagonInvPair X Y Z W₂).hom ⊗≫
      (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ ((assocInvNatLast X (Y ⊗ Z) g).hom ▷
        ((assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ⊗≫
      (assocInvNatLast X (Y ⊗ Z) f).hom ▷
        ((𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ g) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂)) ⊗≫
      (assocInv X (Y ⊗ Z) W₀ ≫ (𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ f)) ◁ ((interchanger (assocInv X Y Z) g).inv ▷
        (assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ⊗≫
      assocInv X (Y ⊗ Z) W₀ ◁ ((interchanger (assocInv X Y Z) f).inv ▷
        ((𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ g) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ⊗≫
      (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ (𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ f)) ◁
        ((k16Gen (X ⊗ Y) Z g).inv ▷ assoc X Y (Z ⊗ W₂)) ⊗≫
      (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀)) ◁
        ((k16Gen (X ⊗ Y) Z f).inv ▷ ((𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ assoc X Y (Z ⊗ W₂))) ⊗≫
      (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ (𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ f))) ◁
        (k16Gen X Y (𝟙 Z ⊗ₘ g)).inv ⊗≫
      (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀) ◁
        ((k16Gen X Y (𝟙 Z ⊗ₘ f)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)))) ⊗≫ 𝟙 _ :
      ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ≫ (𝟙 X ⊗ₘ assoc Y Z W₂) ⟶
        (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ assoc X Y (Z ⊗ W₀)) ≫
          ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) =
    𝟙 _ ⊗≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ pentSrc₄ X Y Z g ⊗≫
      pentSrc₄ X Y Z f ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ⊗≫
      (pentagonInvPair X Y Z W₀).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)))) ⊗≫ 𝟙 _ := by
  -- EI (G1), 2026-11-15: the eight passages after the first piece, read as a block with its ends fixed, are the left side of
  -- `pentTgt₄_two_interleave` (EH), i.e. `F ◁ pentTgt₄ g ⊗≫ pentTgt₄ f ▷ G₄`; then `pentagonInvPair_natural₄_two_seq`.
  -- `bicategory` for the two regroupings.
  calc _ = (((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ◁ (pentagonInvPair X Y Z W₂).hom ⊗≫
        (𝟙 _ ⊗≫
      (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ ((assocInvNatLast X (Y ⊗ Z) g).hom ▷
        ((assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ⊗≫
      (assocInvNatLast X (Y ⊗ Z) f).hom ▷
        ((𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ g) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂)) ⊗≫
      (assocInv X (Y ⊗ Z) W₀ ≫ (𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ f)) ◁ ((interchanger (assocInv X Y Z) g).inv ▷
        (assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ⊗≫
      assocInv X (Y ⊗ Z) W₀ ◁ ((interchanger (assocInv X Y Z) f).inv ▷
        ((𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ g) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂))) ⊗≫
      (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ (𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ f)) ◁
        ((k16Gen (X ⊗ Y) Z g).inv ▷ assoc X Y (Z ⊗ W₂)) ⊗≫
      (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀)) ◁
        ((k16Gen (X ⊗ Y) Z f).inv ▷ ((𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ assoc X Y (Z ⊗ W₂))) ⊗≫
      (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ (𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ f))) ◁
        (k16Gen X Y (𝟙 Z ⊗ₘ g)).inv ⊗≫
      (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀) ◁
        ((k16Gen X Y (𝟙 Z ⊗ₘ f)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)))) ⊗≫ 𝟙 _ :
      ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ≫
          (assocInv X (Y ⊗ Z) W₂ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂)) ⟶
        (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ assoc X Y (Z ⊗ W₀)) ≫
          ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) ⊗≫ 𝟙 _ :
        ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ≫ (𝟙 X ⊗ₘ assoc Y Z W₂) ⟶ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ assoc X Y (Z ⊗ W₀)) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) := by
        bicategory
    _ = (((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ◁ (pentagonInvPair X Y Z W₂).hom ⊗≫
        (𝟙 _ ⊗≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ pentTgt₄ X Y Z g ⊗≫ pentTgt₄ X Y Z f ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ⊗≫ 𝟙 _ :
          ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ≫ (assocInv X (Y ⊗ Z) W₂ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₂) ≫ assoc (X ⊗ Y) Z W₂ ≫ assoc X Y (Z ⊗ W₂)) ⟶ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ assoc X Y (Z ⊗ W₀)) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) ⊗≫ 𝟙 _ :
        ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ≫ (𝟙 X ⊗ₘ assoc Y Z W₂) ⟶ (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ assoc X Y (Z ⊗ W₀)) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) := by
        rw [pentTgt₄_two_interleave X Y Z f g]
    _ = (((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ◁ (pentagonInvPair X Y Z W₂).hom ⊗≫
      (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ pentTgt₄ X Y Z g ⊗≫
      pentTgt₄ X Y Z f ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ⊗≫ 𝟙 _ :
      ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ≫ (𝟙 X ⊗ₘ assoc Y Z W₂) ⟶
        (assocInv X (Y ⊗ Z) W₀ ≫ (assocInv X Y Z ⊗ₘ 𝟙 W₀) ≫ assoc (X ⊗ Y) Z W₀ ≫ assoc X Y (Z ⊗ W₀)) ≫
          ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))))) := by
        bicategory
    _ = _ := pentagonInvPair_natural₄_two_seq X Y Z f g

end TwoLetters

set_option maxHeartbeats 3200000 in
/-- **`pentSrc₄` at a three-letter composite, letterwise.** `pentSrc₄ X Y Z (f ⊙ g ⊙ h)` followed by the 3-deep 3-split of
`U_X ⊗ (U_Y ⊗ (U_Z ⊗ (f ⊙ g ⊙ h)))` (N2[4]'s cells: `U_X ⊗ (U_Y ⊗ tensorLeftComp₃⁻¹)`, `U_X ⊗ tensorLeftComp₃⁻¹`, `tensorLeftComp₃⁻¹`) equals
the 2-deep 3-split of `U_X ⊗ (U_{Y⊗Z} ⊗ (f ⊙ g ⊙ h))` (θ₁'s cells: `U_X ⊗ tensorLeftComp₃⁻¹`, `tensorLeftComp₃⁻¹`) followed by `pentSrc₄` at
`h`, at `g` (under `U_X ⊗ (U_{Y⊗Z} ⊗ f) ◁ −`), at `f`. Proof (natural language): `pentSrc₄_eq` (`tensorLeftComp X _ _ .hom`, `U_X ⊗ k16Gen Y Z −⁻¹`,
`tensorLeftComp X _ _ .inv`); `k16Gen_comp₃_inv Y Z f g h` under `(tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ −)` (`map₂_fst_id_comp` to split the
composite, the tensorator `tensorLeftComp X` and its naturality `tensorLeftComp_natural_left/right_weak` to pull the whiskers `A ◁ −`, `− ▷ A` of
`k16Gen_comp₃_inv`'s right side out of the slot — the pattern of `tensorLeftComp₃_evalWindow_inv`), the 3-merge `tensorLeftComp₃ (Y⊗Z) f g h`
of its left side cancels the 2-deep 3-split, its F-split is the 3-deep 3-split; `bicategory` for the regroupings. -/
theorem pentSrc₄_comp₃ (X Y Z : B) {W₀ W₁ W₂ W₃ : B} (f : W₀ ⟶ W₁) (g : W₁ ⟶ W₂) (h : W₂ ⟶ W₃) :
    pentSrc₄ X Y Z (f ≫ g ≫ h) ≫
        (𝟙 X ⊗ₘ assoc Y Z W₀) ◁
          ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (tensorLeftComp₃ Z f g h).inv)) ≫
            ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp₃ Y (𝟙 Z ⊗ₘ f) (𝟙 Z ⊗ₘ g) (𝟙 Z ⊗ₘ h)).inv) ≫
              (tensorLeftComp₃ X (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f)) (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)) (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ h))).inv)) =
      ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp₃ (Y ⊗ Z) f g h).inv) ≫
          (tensorLeftComp₃ X (𝟙 (Y ⊗ Z) ⊗ₘ f) (𝟙 (Y ⊗ Z) ⊗ₘ g) (𝟙 (Y ⊗ Z) ⊗ₘ h)).inv) ▷ (𝟙 X ⊗ₘ assoc Y Z W₃) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ◁ pentSrc₄ X Y Z h ⊗≫
        (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ (pentSrc₄ X Y Z g ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ h)))) ⊗≫
        pentSrc₄ X Y Z f ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ h)))) ⊗≫ 𝟙 _ := by
  -- the pseudofunctor laws of `X ⊗ −` (`tensorLeft X`), read on `⊗` applied to the pairs `(U_{U_X}, −)` (as in tensorLeftComp₃_evalWindow_inv)
  have hC : ∀ {P Q R' : B} (f : P ⟶ Q) (k : Q ⟶ R'),
      ((tensorLeft X).mapComp f k).hom = (tensorLeftComp X f k).inv := fun f k => by
    rw [tensorLeft_mapComp_eq]; rfl
  have hC' : ∀ {P Q R' : B} (f : P ⟶ Q) (k : Q ⟶ R'),
      ((tensorLeft X).mapComp f k).inv = (tensorLeftComp X f k).hom := fun f k => tensorLeft_mapComp_inv_eq X f k
  have hsplit : ∀ {P Q : B} {f k l : P ⟶ Q} (p : f ⟶ k) (q : k ⟶ l),
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (p ≫ q) : (𝟙 X ×ₘ f) ⟶ (𝟙 X ×ₘ l)) =
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ p : (𝟙 X ×ₘ f) ⟶ (𝟙 X ×ₘ k)) ≫
          (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ q : (𝟙 X ×ₘ k) ⟶ (𝟙 X ×ₘ l)) := by
    intro P Q f k l p q
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) rfl
  have hwr : ∀ {P Q R' : B} {f k : P ⟶ Q} (η : f ⟶ k) (h : Q ⟶ R'),
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (η ▷ h)) =
        (tensorLeftComp X f h).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ η) ▷ (𝟙 X ⊗ₘ h) ≫ (tensorLeftComp X k h).hom := by
    intro P Q R' f k η h
    have := (tensorLeft X).map₂_whisker_right η h
    simp only [hC, hC'] at this
    exact this
  have hwl : ∀ {P Q R' : B} (f : P ⟶ Q) {k l : Q ⟶ R'} (θ : k ⟶ l),
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (f ◁ θ)) =
        (tensorLeftComp X f k).inv ≫ (𝟙 X ⊗ₘ f) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ) ≫ (tensorLeftComp X f l).hom := by
    intro P Q R' f k l θ
    have := (tensorLeft X).map₂_whisker_left f θ
    simp only [hC, hC'] at this
    exact this
  have hαh : ∀ {P Q R' S' : B} (f : P ⟶ Q) (k : Q ⟶ R') (l : R' ⟶ S'),
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (α_ f k l).hom) =
        (tensorLeftComp X (f ≫ k) l).inv ≫ (tensorLeftComp X f k).inv ▷ (𝟙 X ⊗ₘ l) ≫ (α_ _ _ _).hom ≫
          (𝟙 X ⊗ₘ f) ◁ (tensorLeftComp X k l).hom ≫ (tensorLeftComp X f (k ≫ l)).hom := by
    intro P Q R' S' f k l
    have := (tensorLeft X).map₂_associator f k l
    simp only [hC, hC'] at this
    exact this
  have hαi : ∀ {P Q R' S' : B} (f : P ⟶ Q) (k : Q ⟶ R') (l : R' ⟶ S'),
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (α_ f k l).inv) =
        (tensorLeftComp X f (k ≫ l)).inv ≫ (𝟙 X ⊗ₘ f) ◁ (tensorLeftComp X k l).inv ≫ (α_ _ _ _).inv ≫
          (tensorLeftComp X f k).hom ▷ (𝟙 X ⊗ₘ l) ≫ (tensorLeftComp X (f ≫ k) l).hom := by
    intro P Q R' S' f k l
    have e := Iso.inv_ext (f := (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (α_ f k l)))
      (g := (tensorLeftComp X f (k ≫ l)).inv ≫ (𝟙 X ⊗ₘ f) ◁ (tensorLeftComp X k l).inv ≫ (α_ _ _ _).inv ≫
        (tensorLeftComp X f k).hom ▷ (𝟙 X ⊗ₘ l) ≫ (tensorLeftComp X (f ≫ k) l).hom) (by
          rw [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, hαh]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, inv_hom_whiskerRight_assoc,
            Iso.inv_hom_id])
    simpa only [PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv] using e
  -- the brick `k16Gen_comp₃_inv Y Z f g h`, its right side as an explicit `≫`-chain, solved for `k16Gen⁻¹ ≫ a ◁ (the F-split)`
  have K : (k16Gen Y Z (f ≫ g ≫ h)).inv ≫
        assoc Y Z W₀ ◁ ((tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (tensorLeftComp₃ Z f g h).inv) ≫
          (tensorLeftComp₃ Y (𝟙 Z ⊗ₘ f) (𝟙 Z ⊗ₘ g) (𝟙 Z ⊗ₘ h)).inv) =
      (tensorLeftComp₃ (Y ⊗ Z) f g h).inv ▷ assoc Y Z W₃ ≫
        (α_ _ _ _).hom ≫ (𝟙 (Y ⊗ Z) ⊗ₘ f) ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
        ((𝟙 (Y ⊗ Z) ⊗ₘ f) ≫ (𝟙 (Y ⊗ Z) ⊗ₘ g)) ◁ (k16Gen Y Z h).inv ≫
        (α_ _ _ _).hom ≫ (𝟙 (Y ⊗ Z) ⊗ₘ f) ◁ (α_ _ _ _).inv ≫
        (𝟙 (Y ⊗ Z) ⊗ₘ f) ◁ ((k16Gen Y Z g).inv ▷ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ h))) ≫
        (𝟙 (Y ⊗ Z) ⊗ₘ f) ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
        (k16Gen Y Z f).inv ▷ ((𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ h))) ≫ (α_ _ _ _).hom := by
    rw [← cancel_epi ((tensorLeftComp₃ (Y ⊗ Z) f g h).hom ▷ assoc Y Z W₃), ← Category.assoc, ← Category.assoc,
      Category.assoc _ _ (assoc Y Z W₀ ◁ _), k16Gen_comp₃_inv]
    simp only [Category.assoc, hom_inv_whiskerRight_assoc]
    bicategory
  -- the tensorator pulled through a whiskered slot cell, in chain form
  have hwl' : ∀ {P Q R' : B} (f : P ⟶ Q) {k l : Q ⟶ R'} (θ : k ⟶ l) {T' : X ⊗ P ⟶ X ⊗ R'} (x : (𝟙 X ⊗ₘ f) ≫ (𝟙 X ⊗ₘ l) ⟶ T'),
      (tensorLeftComp X f k).inv ≫ (𝟙 X ⊗ₘ f) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ) ≫ x =
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (f ◁ θ)) ≫ (tensorLeftComp X f l).inv ≫ x := by
    intro P Q R' f k l θ T' x
    rw [hwl]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hsplit' : ∀ {P Q : B} {f k l : P ⟶ Q} (p : f ⟶ k) (q : k ⟶ l) {T' : X ⊗ P ⟶ X ⊗ Q} (x : (𝟙 X ⊗ₘ l) ⟶ T'),
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ p : (𝟙 X ×ₘ f) ⟶ (𝟙 X ×ₘ k)) ≫
          (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ q : (𝟙 X ×ₘ k) ⟶ (𝟙 X ×ₘ l)) ≫ x =
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (p ≫ q) : (𝟙 X ×ₘ f) ⟶ (𝟙 X ×ₘ l)) ≫ x := by
    intro P Q f k l p q T' x
    rw [hsplit, Category.assoc]
  -- the left side: `pentSrc₄` opened, the F-split as one slot cell, the brick, `T⁻¹ ▷ a` pulled out of the slot
  simp only [pentSrc₄_eq, Category.assoc, whiskerLeft_comp]
  rw [← whiskerLeft_comp_assoc, ← hsplit, hwl', hsplit', K, hsplit, hwr]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  simp only [hsplit, hαh, hαi, hwl, hwr, Category.assoc]
  -- both sides: the three-letter tensorators unfolded, every adjacent tensorator pair cancelled; the rest is structural
  simp only [tensorLeftComp₃, Iso.trans_inv, whiskerLeftIso_inv, comp_whiskerRight, whiskerLeft_comp, hsplit, hwl, Category.assoc,
    Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc]
  -- the two whisker exchanges `bicategory` cannot do: a merged letter `U_X ⊗ (s ⊙ t)` whiskering a slot cell against the split `U_X ⊗ s ⊙ U_X ⊗ t`
  have hA : ∀ {P Q R' S' : B} (s : P ⟶ Q) (t : Q ⟶ R') {k l : R' ⟶ S'} (Θ : (𝟙 X ⊗ₘ k) ⟶ (𝟙 X ⊗ₘ l))
      {T' : X ⊗ P ⟶ X ⊗ S'} (x : ((𝟙 X ⊗ₘ s) ≫ (𝟙 X ⊗ₘ t)) ≫ (𝟙 X ⊗ₘ l) ⟶ T'),
      (tensorLeftComp X s t).hom ▷ (𝟙 X ⊗ₘ k) ≫ (𝟙 X ⊗ₘ (s ≫ t)) ◁ Θ ≫ (tensorLeftComp X s t).inv ▷ (𝟙 X ⊗ₘ l) ≫ x =
        ((𝟙 X ⊗ₘ s) ≫ (𝟙 X ⊗ₘ t)) ◁ Θ ≫ x := by
    intro P Q R' S' s t k l Θ T' x
    rw [← whisker_exchange_assoc, hom_inv_whiskerRight_assoc]
  have hB : (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ ((𝟙 X ⊗ₘ assoc Y Z W₁) ◁ (tensorLeftComp X (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)) (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ h))).hom) ≫
        (α_ _ _ _).inv ≫
        (tensorLeftComp X (𝟙 (Y ⊗ Z) ⊗ₘ f) (assoc Y Z W₁)).hom ▷ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ h)))) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (k16Gen Y Z f).inv) ▷ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ h)))) ≫
        (tensorLeftComp X (assoc Y Z W₀) (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))).inv ▷ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ h)))) ≫
        (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ assoc Y Z W₀) ◁ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) ◁ (tensorLeftComp X (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)) (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ h))).inv) =
      (α_ _ _ _).inv ≫
        (tensorLeftComp X (𝟙 (Y ⊗ Z) ⊗ₘ f) (assoc Y Z W₁)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ h)))) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (k16Gen Y Z f).inv) ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ h)))) ≫
        (tensorLeftComp X (assoc Y Z W₀) (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ h)))) ≫
        (α_ _ _ _).hom := by
    have ex := whisker_exchange ((tensorLeftComp X (𝟙 (Y ⊗ Z) ⊗ₘ f) (assoc Y Z W₁)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (k16Gen Y Z f).inv) ≫ (tensorLeftComp X (assoc Y Z W₀) (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))).inv)
      (tensorLeftComp X (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)) (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ h))).hom
    calc _ = (α_ _ _ _).inv ≫
          (((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ assoc Y Z W₁)) ◁ (tensorLeftComp X (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)) (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ h))).hom ≫
            ((tensorLeftComp X (𝟙 (Y ⊗ Z) ⊗ₘ f) (assoc Y Z W₁)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (k16Gen Y Z f).inv) ≫
              (tensorLeftComp X (assoc Y Z W₀) (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))).inv) ▷
                (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ h))))) ≫
          ((𝟙 X ⊗ₘ assoc Y Z W₀) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f)))) ◁ (tensorLeftComp X (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)) (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ h))).inv ≫
          (α_ _ _ _).hom := by
          bicategory
      _ = _ := by
          rw [ex]
          simp only [Category.assoc, whiskerLeft_hom_inv_assoc, comp_whiskerRight]
  rw [hA, hB]
  bicategory

end Cattrace.MonoidalBicategory
