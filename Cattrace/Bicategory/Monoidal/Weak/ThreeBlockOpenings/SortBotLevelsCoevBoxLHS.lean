import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevBox
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPassive
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotLift

/-!
# The box brick, left side: the front at the four-letter prefix, letter by letter (G1, step (E), B345)

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). The prefix `L•_I ⊙ (C'_S ⊗ C'_R) ⊙ (U ⊗ (M ⊗ U)) ⊙ ((N ⊗ U) ⊗ U)` of the
box brick is first rewritten into letters that the pass calculus handles one at a time: `C'_S ⊗ C'_R` as `(U ⊗ C'_R) ⊙ (C'_S ⊗ U)`
(`unitBlockMerge⁻¹`) and the letter `M` moved behind `N` (`blockInterchange (N ⊗ U) (M ⊗ U)`): the prefix `sPrefixGen₃` with the five letters
`L•_I`, `U ⊗ C'_R` (passive), `C'_S ⊗ U` (active), `(N ⊗ U) ⊗ U` (active), `U ⊗ (M ⊗ U)` (passive). `pextF₁` is natural in the prefix
(`pextF₁_natural`), so the front at `sPrefixGen₂` is the front at `sPrefixGen₃` conjugated by this move (`pextF₁_sPrefixGen₂_eq`).
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Generic

variable {A A' Y K W : B} (C : unitObj B ⟶ A ⊗ A')

/-- `pextF₁` is the front step and `passFront` (`pext_hom_eq_passFront`). -/
theorem pextF₁_hom_passFront (Φ : unitObj B ⟶ (Y ⊗ K) ⊗ W) :
    (pextF₁ C Φ).hom =
      𝟙 _ ⊗≫ Φ ◁ (frontStep (W := W) C).hom ⊗≫ (passFront C Φ).hom ▷ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
  simp only [pextF₁, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, pext_hom_eq_passFront]
  bicategory

end Generic

section Prefix

variable {R R' S S' P P' : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (M : R ⟶ S) (N : S ⟶ P)

/-- The prefix of the box brick with its letters sorted for the pass calculus, the two `S`-letters merged into one slot letter:
`((L•_I ⊙ (U_I ⊗ C'_R)) ⊙ ((C'_S ⊙ (N ⊗ U)) ⊗ U)) ⊙ (U ⊗ (M ⊗ U))`. -/
abbrev sPrefixGen₃ : unitObj B ⟶ (P ⊗ S') ⊗ (S ⊗ R') :=
  ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))

/-- The move from `sPrefixGen₂` to `sPrefixGen₃`: `C'_S ⊗ C'_R` split as `(U ⊗ C'_R) ⊙ (C'_S ⊗ U)` (`unitBlockMerge⁻¹`), `M ⊗ U` passed behind
`(N ⊗ U) ⊗ U` (`blockInterchange`), `(C'_S ⊗ U) ⊙ ((N ⊗ U) ⊗ U)` merged into one slot letter (`tensorRightComp`). -/
def prefixMove : sPrefixGen₂ cR cS M N ≅ sPrefixGen₃ cR cS M N :=
  whiskerLeftIso (lunitInv (unitObj B))
    (whiskerRightIso (unitBlockMerge cS cR).symm ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ≪⊗≫
      whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ cR)
        (whiskerLeftIso (cS ⊗ₘ 𝟙 (R ⊗ R')) (blockInterchange (N ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R'))) ≪⊗≫
      whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ cR)
        (whiskerRightIso (tensorRightComp cS (N ⊗ₘ 𝟙 S') (R ⊗ R')) (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≪⊗≫
      Iso.refl ((𝟙 (unitObj B) ⊗ₘ cR) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) ≪⊗≫
    Iso.refl _

theorem prefixMove_hom :
    (prefixMove cR cS M N).hom =
      𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ ((unitBlockMerge cS cR).inv ▷ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ ((cS ⊗ₘ 𝟙 (R ⊗ R')) ◁ (blockInterchange (N ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom)) ⊗≫
        lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ ((tensorRightComp cS (N ⊗ₘ 𝟙 S') (R ⊗ R')).hom ▷ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) ⊗≫
        𝟙 _ := by
  simp only [prefixMove, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.comp_id, whiskerLeft_comp]
  bicategory

end Prefix

section Front

variable {R R' S S' P P' : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P') (M : R ⟶ S) (N : S ⟶ P)

/-- The front at `sPrefixGen₂` is the front at `sPrefixGen₃`, the move before it and its inverse carried into the slot after it. -/
theorem pextF₁_sPrefixGen₂_eq :
    (pextF₁ cP (sPrefixGen₂ cR cS M N)).hom =
      (prefixMove cR cS M N).hom ▷ (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ≫
        (pextF₁ cP (sPrefixGen₃ cR cS M N)).hom ≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁
          ((tensorFun B).map₂ (𝟙 (𝟙 (P ⊗ P')) ×ₘ (prefixMove cR cS M N).inv) ▷
            (assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) := by
  conv_rhs => rw [← Category.assoc, pextF₁_natural cP (prefixMove cR cS M N).hom]
  rw [Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
  rw [show (tensorFun B).map₂ ((𝟙 (𝟙 (P ⊗ P')) ×ₘ (prefixMove cR cS M N).hom) ≫ (𝟙 (𝟙 (P ⊗ P')) ×ₘ (prefixMove cR cS M N).inv)) =
      𝟙 (𝟙 (P ⊗ P') ⊗ₘ sPrefixGen₂ cR cS M N) from by
    rw [show (𝟙 (𝟙 (P ⊗ P')) ×ₘ (prefixMove cR cS M N).hom) ≫ (𝟙 (𝟙 (P ⊗ P')) ×ₘ (prefixMove cR cS M N).inv) =
        𝟙 (𝟙 (P ⊗ P') ×ₘ sPrefixGen₂ cR cS M N) from Prod.ext (by simp) (by simp)]
    exact (tensorFun B).map₂_id _]
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id]

/-- **The front at `sPrefixGen₃`, letter by letter.** `pextF₁` at the four-letter prefix `h ⊙ (U ⊗ (M ⊗ U))` with `h = (L•_I ⊙ (U ⊗ C'_R)) ⊙
((C'_S ⊙ (N ⊗ U)) ⊗ U)`: the passive letter `M ⊗ U` passes the two front letters by interchange and the front is stepped in the strand
`R ⊗ R'` (`frontStep_tensorLeft_pass`); the slot letter `(C'_S ⊙ (N ⊗ U)) ⊗ U` passes the stepped front (`passFront`); `M ⊗ U` is carried into
the slot through `a•` (`passFront_tensorLeft`'s tail); the letters `U ⊗ C'_R` and `L•_I` pass the front (`passCore`); the slot is merged
(`tensorLeftComp`). -/
theorem pextF₁_sPrefixGen₃_letterwise :
    (pextF₁ cP (sPrefixGen₃ cR cS M N)).hom =
      𝟙 _ ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((blockInterchange (lunitInv P ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom ▷ (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (R ⊗ R')) ◁ (blockInterchange ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom) ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((frontStep (W := R ⊗ R') cP).hom ▷ (𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((lunitInv (P ⊗ S') ⊗ₘ 𝟙 (R ⊗ R')) ◁ (((cP ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (R ⊗ R')) ◁ (blockInterchange (assocInv (P ⊗ P') P S') (M ⊗ₘ 𝟙 R')).inv)) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ ((passFront cP ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom ▷ ((𝟙 ((P ⊗ P') ⊗ (P ⊗ S')) ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ (lunitInv (unitObj B ⊗ (R ⊗ R')) ◁ ((cP ⊗ₘ 𝟙 (unitObj B ⊗ (R ⊗ R'))) ◁ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁
          ((assocInv (P ⊗ P') (P ⊗ S') (R ⊗ R') ◁ (tensorIdLeft (P ⊗ P') (P ⊗ S') (M ⊗ₘ 𝟙 R')).inv ≫ (assocInvNat (𝟙 (P ⊗ P')) (𝟙 (P ⊗ S')) (M ⊗ₘ 𝟙 R')).inv) ▷ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))))) ⊗≫
        lunitInv (unitObj B) ◁ ((passCore cP (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        (passCore cP (lunitInv (unitObj B))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))).hom ▷ (assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫ 𝟙 _ := by
  rw [pextF₁_hom_passFront, passFront_comp, passCore_comp, passCore_comp, passFront_tensorLeft, passFront_hom cP ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))]
  have e5 := frontStep_tensorLeft_pass cP (Y := P) (K := S') (Q := R ⊗ R') (W := S ⊗ R') (M ⊗ₘ 𝟙 R')
  have ex := whisker_exchange (f := ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R')) ≫ lunitInv ((P ⊗ S') ⊗ (R ⊗ R')) ≫ (cP ⊗ₘ 𝟙 ((P ⊗ S') ⊗ (R ⊗ R')))) (g := lunitInv (unitObj B ⊗ (R ⊗ R')) ≫ (cP ⊗ₘ 𝟙 (unitObj B ⊗ (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R')))) (passCore cP ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom ((assocInv (P ⊗ P') (P ⊗ S') (R ⊗ R') ◁ (tensorIdLeft (P ⊗ P') (P ⊗ S') (M ⊗ₘ 𝟙 R')).inv ≫ (assocInvNat (𝟙 (P ⊗ P')) (𝟙 (P ⊗ S')) (M ⊗ₘ 𝟙 R')).inv) ▷ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))
  calc _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ◁ (frontStep (W := S ⊗ R') cP).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange (lunitInv (P ⊗ S')) (M ⊗ₘ 𝟙 R')).hom ▷ (((cP ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (S ⊗ R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) ≫ (α_ _ _ _).hom ≫ (lunitInv (P ⊗ S') ⊗ₘ 𝟙 (R ⊗ R')) ◁ ((α_ _ _ _).inv ≫ (blockInterchange (cP ⊗ₘ 𝟙 (P ⊗ S')) (M ⊗ₘ 𝟙 R')).hom ▷ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ (α_ _ _ _).hom)) ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((frontMerge cP (P ⊗ S') (R ⊗ R')).hom ▷ ((𝟙 ((P ⊗ P') ⊗ (P ⊗ S')) ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((lunitInv ((P ⊗ S') ⊗ (R ⊗ R')) ≫ (cP ⊗ₘ 𝟙 ((P ⊗ S') ⊗ (R ⊗ R')))) ◁ ((assocInv (P ⊗ P') (P ⊗ S') (R ⊗ R') ◁ (tensorIdLeft (P ⊗ P') (P ⊗ S') (M ⊗ₘ 𝟙 R')).inv ≫ (assocInvNat (𝟙 (P ⊗ P')) (𝟙 (P ⊗ S')) (M ⊗ₘ 𝟙 R')).inv) ▷ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ ((passCore cP ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        lunitInv (unitObj B) ◁ ((passCore cP (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        (passCore cP (lunitInv (unitObj B))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))).hom ▷ (assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫ 𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((α_ _ _ _).inv ≫ (blockInterchange (lunitInv P ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom ▷ (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ≫ (α_ _ _ _).hom ≫ ((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (R ⊗ R')) ◁ (blockInterchange ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom ≫ (α_ _ _ _).inv ≫ (frontStep (W := R ⊗ R') cP).hom ▷ (𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (α_ _ _ _).hom ≫ (lunitInv (P ⊗ S') ⊗ₘ 𝟙 (R ⊗ R')) ◁ ((α_ _ _ _).hom ≫ ((cP ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (R ⊗ R')) ◁ (blockInterchange (assocInv (P ⊗ P') P S') (M ⊗ₘ 𝟙 R')).inv)) ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((frontMerge cP (P ⊗ S') (R ⊗ R')).hom ▷ ((𝟙 ((P ⊗ P') ⊗ (P ⊗ S')) ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((lunitInv ((P ⊗ S') ⊗ (R ⊗ R')) ≫ (cP ⊗ₘ 𝟙 ((P ⊗ S') ⊗ (R ⊗ R')))) ◁ ((assocInv (P ⊗ P') (P ⊗ S') (R ⊗ R') ◁ (tensorIdLeft (P ⊗ P') (P ⊗ S') (M ⊗ₘ 𝟙 R')).inv ≫ (assocInvNat (𝟙 (P ⊗ P')) (𝟙 (P ⊗ S')) (M ⊗ₘ 𝟙 R')).inv) ▷ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ ((passCore cP ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        lunitInv (unitObj B) ◁ ((passCore cP (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        (passCore cP (lunitInv (unitObj B))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))).hom ▷ (assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫ 𝟙 _ := by
          rw [e5]
    _ = 𝟙 _ ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((blockInterchange (lunitInv P ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom ▷ (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (R ⊗ R')) ◁ (blockInterchange ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom) ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((frontStep (W := R ⊗ R') cP).hom ▷ (𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((lunitInv (P ⊗ S') ⊗ₘ 𝟙 (R ⊗ R')) ◁ (((cP ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (R ⊗ R')) ◁ (blockInterchange (assocInv (P ⊗ P') P S') (M ⊗ₘ 𝟙 R')).inv)) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ (((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R')) ◁ ((frontMerge cP (P ⊗ S') (R ⊗ R')).hom ▷ ((𝟙 ((P ⊗ P') ⊗ (P ⊗ S')) ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ ((((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R')) ≫ lunitInv ((P ⊗ S') ⊗ (R ⊗ R')) ≫ (cP ⊗ₘ 𝟙 ((P ⊗ S') ⊗ (R ⊗ R')))) ◁ ((assocInv (P ⊗ P') (P ⊗ S') (R ⊗ R') ◁ (tensorIdLeft (P ⊗ P') (P ⊗ S') (M ⊗ₘ 𝟙 R')).inv ≫ (assocInvNat (𝟙 (P ⊗ P')) (𝟙 (P ⊗ S')) (M ⊗ₘ 𝟙 R')).inv) ▷ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) ≫ (passCore cP ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom ▷ (((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        lunitInv (unitObj B) ◁ ((passCore cP (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        (passCore cP (lunitInv (unitObj B))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))).hom ▷ (assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫ 𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((blockInterchange (lunitInv P ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom ▷ (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (R ⊗ R')) ◁ (blockInterchange ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom) ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((frontStep (W := R ⊗ R') cP).hom ▷ (𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((lunitInv (P ⊗ S') ⊗ₘ 𝟙 (R ⊗ R')) ◁ (((cP ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (R ⊗ R')) ◁ (blockInterchange (assocInv (P ⊗ P') P S') (M ⊗ₘ 𝟙 R')).inv)) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ (((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R')) ◁ ((frontMerge cP (P ⊗ S') (R ⊗ R')).hom ▷ ((𝟙 ((P ⊗ P') ⊗ (P ⊗ S')) ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ ((passCore cP ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom ▷ ((assocInv (P ⊗ P') (P ⊗ S') (R ⊗ R') ≫ (𝟙 ((P ⊗ P') ⊗ (P ⊗ S')) ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) ≫ (lunitInv (unitObj B ⊗ (R ⊗ R')) ≫ (cP ⊗ₘ 𝟙 (unitObj B ⊗ (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R')))) ◁ ((assocInv (P ⊗ P') (P ⊗ S') (R ⊗ R') ◁ (tensorIdLeft (P ⊗ P') (P ⊗ S') (M ⊗ₘ 𝟙 R')).inv ≫ (assocInvNat (𝟙 (P ⊗ P')) (𝟙 (P ⊗ S')) (M ⊗ₘ 𝟙 R')).inv) ▷ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        lunitInv (unitObj B) ◁ ((passCore cP (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        (passCore cP (lunitInv (unitObj B))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))).hom ▷ (assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫ 𝟙 _ := by
          rw [ex]
    _ = _ := by
          bicategory

/-- **The front at `sPrefixGen₃`, slot form.** `pextF₁_sPrefixGen₃_letterwise` with the slot letter's pass lifted (`passFront_slot_lift`):
the front is merged in the strand `R ⊗ R'`, `passFront` at `C'_S ⊙ (N ⊗ U)` acts in the slot, then the splits, `frontMerge C I (R ⊗ R')`,
`k8Gen`; the interchange of the small `a• ⊗ U` with `M ⊗ U` follows. -/
theorem pextF₁_sPrefixGen₃_slot :
    (pextF₁ cP (sPrefixGen₃ cR cS M N)).hom =
      𝟙 _ ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((blockInterchange (lunitInv P ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom ▷ (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (R ⊗ R')) ◁ (blockInterchange ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ ((((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R')) ◁ (tensorRightComp (lunitInv P ⊗ₘ 𝟙 S') ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (R ⊗ R')).hom) ▷ (𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ ((((tensorRightComp (cS ≫ (N ⊗ₘ 𝟙 S')) ((lunitInv P ⊗ₘ 𝟙 S') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S')) (R ⊗ R')).hom ≫ slotR (R ⊗ R') (passFront cP (cS ≫ (N ⊗ₘ 𝟙 S'))).hom ≫ (tensorRightComp (lunitInv (unitObj B)) ((cP ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (cS ≫ (N ⊗ₘ 𝟙 S'))) ≫ assocInv (P ⊗ P') P S') (R ⊗ R')).inv)) ▷ (𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ (((lunitInv (unitObj B) ⊗ₘ 𝟙 (R ⊗ R')) ◁ (tensorRightComp (cP ⊗ₘ 𝟙 (unitObj B)) ((𝟙 (P ⊗ P') ⊗ₘ (cS ≫ (N ⊗ₘ 𝟙 S'))) ≫ assocInv (P ⊗ P') P S') (R ⊗ R')).inv) ▷ (𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ (((lunitInv (unitObj B) ⊗ₘ 𝟙 (R ⊗ R')) ◁ (((cP ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (R ⊗ R')) ◁ (tensorRightComp (𝟙 (P ⊗ P') ⊗ₘ (cS ≫ (N ⊗ₘ 𝟙 S'))) (assocInv (P ⊗ P') P S') (R ⊗ R')).inv)) ▷ (𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ (((frontMerge cP (unitObj B) (R ⊗ R')).hom ▷ (((𝟙 (P ⊗ P') ⊗ₘ (cS ≫ (N ⊗ₘ 𝟙 S'))) ⊗ₘ 𝟙 (R ⊗ R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (R ⊗ R')))) ▷ (𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ ((lunitInv (unitObj B ⊗ (R ⊗ R')) ◁ ((cP ⊗ₘ 𝟙 (unitObj B ⊗ (R ⊗ R'))) ◁ ((k8Gen (P ⊗ P') (cS ≫ (N ⊗ₘ 𝟙 S')) (R ⊗ R')).hom ▷ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (R ⊗ R'))))) ▷ (𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ (lunitInv (unitObj B ⊗ (R ⊗ R')) ◁ ((cP ⊗ₘ 𝟙 (unitObj B ⊗ (R ⊗ R'))) ◁ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ (assocInv (P ⊗ P') (P ⊗ S') (R ⊗ R') ◁ (blockInterchange (assocInv (P ⊗ P') P S') (M ⊗ₘ 𝟙 R')).inv)))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ (lunitInv (unitObj B ⊗ (R ⊗ R')) ◁ ((cP ⊗ₘ 𝟙 (unitObj B ⊗ (R ⊗ R'))) ◁ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((assocInv (P ⊗ P') (P ⊗ S') (R ⊗ R') ◁ (tensorIdLeft (P ⊗ P') (P ⊗ S') (M ⊗ₘ 𝟙 R')).inv ≫ (assocInvNat (𝟙 (P ⊗ P')) (𝟙 (P ⊗ S')) (M ⊗ₘ 𝟙 R')).inv) ▷ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))))) ⊗≫
        lunitInv (unitObj B) ◁ ((passCore cP (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        (passCore cP (lunitInv (unitObj B))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))).hom ▷ (assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫ 𝟙 _ := by
  rw [pextF₁_sPrefixGen₃_letterwise]
  have e4 := passFront_slot_lift cP (cS ≫ (N ⊗ₘ 𝟙 S')) (Q := R ⊗ R')
  have ex := whisker_exchange (f := ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R')) ≫ (lunitInv (P ⊗ S') ⊗ₘ 𝟙 (R ⊗ R')) ≫ ((cP ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (R ⊗ R'))) (g := lunitInv (unitObj B ⊗ (R ⊗ R')) ≫ (cP ⊗ₘ 𝟙 (unitObj B ⊗ (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (R ⊗ R')) (passFront cP ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom (blockInterchange (assocInv (P ⊗ P') P S') (M ⊗ₘ 𝟙 R')).inv
  calc _ = 𝟙 _ ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((blockInterchange (lunitInv P ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom ▷ (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (R ⊗ R')) ◁ (blockInterchange ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ (((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R')) ◁ ((frontStep (W := R ⊗ R') cP).hom ▷ (𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ ((((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R')) ≫ (lunitInv (P ⊗ S') ⊗ₘ 𝟙 (R ⊗ R')) ≫ ((cP ⊗ₘ 𝟙 (P ⊗ S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ (blockInterchange (assocInv (P ⊗ P') P S') (M ⊗ₘ 𝟙 R')).inv ≫ (passFront cP ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom ▷ ((𝟙 ((P ⊗ P') ⊗ (P ⊗ S')) ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ (lunitInv (unitObj B ⊗ (R ⊗ R')) ◁ ((cP ⊗ₘ 𝟙 (unitObj B ⊗ (R ⊗ R'))) ◁ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((assocInv (P ⊗ P') (P ⊗ S') (R ⊗ R') ◁ (tensorIdLeft (P ⊗ P') (P ⊗ S') (M ⊗ₘ 𝟙 R')).inv ≫ (assocInvNat (𝟙 (P ⊗ P')) (𝟙 (P ⊗ S')) (M ⊗ₘ 𝟙 R')).inv) ▷ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))))) ⊗≫
        lunitInv (unitObj B) ◁ ((passCore cP (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        (passCore cP (lunitInv (unitObj B))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))).hom ▷ (assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫ 𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((blockInterchange (lunitInv P ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom ▷ (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (R ⊗ R')) ◁ (blockInterchange ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ (((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R')) ◁ ((frontStep (W := R ⊗ R') cP).hom ▷ (𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ ((passFront cP ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom ▷ ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (lunitInv (unitObj B ⊗ (R ⊗ R')) ≫ (cP ⊗ₘ 𝟙 (unitObj B ⊗ (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (R ⊗ R')) ◁ (blockInterchange (assocInv (P ⊗ P') P S') (M ⊗ₘ 𝟙 R')).inv) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ (lunitInv (unitObj B ⊗ (R ⊗ R')) ◁ ((cP ⊗ₘ 𝟙 (unitObj B ⊗ (R ⊗ R'))) ◁ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((assocInv (P ⊗ P') (P ⊗ S') (R ⊗ R') ◁ (tensorIdLeft (P ⊗ P') (P ⊗ S') (M ⊗ₘ 𝟙 R')).inv ≫ (assocInvNat (𝟙 (P ⊗ P')) (𝟙 (P ⊗ S')) (M ⊗ₘ 𝟙 R')).inv) ▷ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))))) ⊗≫
        lunitInv (unitObj B) ◁ ((passCore cP (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        (passCore cP (lunitInv (unitObj B))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))).hom ▷ (assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫ 𝟙 _ := by
          rw [ex]
    _ = 𝟙 _ ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((blockInterchange (lunitInv P ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom ▷ (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (R ⊗ R')) ◁ (blockInterchange ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ ((𝟙 _ ⊗≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R')) ◁ (frontStep (W := R ⊗ R') cP).hom ⊗≫ (passFront cP ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom ▷ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (R ⊗ R')) ⊗≫ 𝟙 _ :
            ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R')) ≫ ((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (R ⊗ R')) ≫ (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (R ⊗ R')) ⟶
              lunitInv (unitObj B ⊗ (R ⊗ R')) ≫ (cP ⊗ₘ 𝟙 (unitObj B ⊗ (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (R ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (R ⊗ R'))) ▷ (𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ (lunitInv (unitObj B ⊗ (R ⊗ R')) ◁ ((cP ⊗ₘ 𝟙 (unitObj B ⊗ (R ⊗ R'))) ◁ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ (assocInv (P ⊗ P') (P ⊗ S') (R ⊗ R') ◁ (blockInterchange (assocInv (P ⊗ P') P S') (M ⊗ₘ 𝟙 R')).inv)))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ (lunitInv (unitObj B ⊗ (R ⊗ R')) ◁ ((cP ⊗ₘ 𝟙 (unitObj B ⊗ (R ⊗ R'))) ◁ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((assocInv (P ⊗ P') (P ⊗ S') (R ⊗ R') ◁ (tensorIdLeft (P ⊗ P') (P ⊗ S') (M ⊗ₘ 𝟙 R')).inv ≫ (assocInvNat (𝟙 (P ⊗ P')) (𝟙 (P ⊗ S')) (M ⊗ₘ 𝟙 R')).inv) ▷ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))))) ⊗≫
        lunitInv (unitObj B) ◁ ((passCore cP (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        (passCore cP (lunitInv (unitObj B))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))).hom ▷ (assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫ 𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((blockInterchange (lunitInv P ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom ▷ (((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (R ⊗ R')) ◁ (blockInterchange ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ ((𝟙 _ ⊗≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R')) ◁ (tensorRightComp (lunitInv P ⊗ₘ 𝟙 S') ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') (R ⊗ R')).hom ⊗≫
            ((tensorRightComp (cS ≫ (N ⊗ₘ 𝟙 S')) ((lunitInv P ⊗ₘ 𝟙 S') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S')) (R ⊗ R')).hom ≫ slotR (R ⊗ R') (passFront cP (cS ≫ (N ⊗ₘ 𝟙 S'))).hom ≫ (tensorRightComp (lunitInv (unitObj B)) ((cP ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (cS ≫ (N ⊗ₘ 𝟙 S'))) ≫ assocInv (P ⊗ P') P S') (R ⊗ R')).inv) ⊗≫
            (lunitInv (unitObj B) ⊗ₘ 𝟙 (R ⊗ R')) ◁ (tensorRightComp (cP ⊗ₘ 𝟙 (unitObj B)) ((𝟙 (P ⊗ P') ⊗ₘ (cS ≫ (N ⊗ₘ 𝟙 S'))) ≫ assocInv (P ⊗ P') P S') (R ⊗ R')).inv ⊗≫
            (lunitInv (unitObj B) ⊗ₘ 𝟙 (R ⊗ R')) ◁ (((cP ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (R ⊗ R')) ◁ (tensorRightComp (𝟙 (P ⊗ P') ⊗ₘ (cS ≫ (N ⊗ₘ 𝟙 S'))) (assocInv (P ⊗ P') P S') (R ⊗ R')).inv) ⊗≫
            (frontMerge cP (unitObj B) (R ⊗ R')).hom ▷ (((𝟙 (P ⊗ P') ⊗ₘ (cS ≫ (N ⊗ₘ 𝟙 S'))) ⊗ₘ 𝟙 (R ⊗ R')) ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (R ⊗ R'))) ⊗≫
            lunitInv (unitObj B ⊗ (R ⊗ R')) ◁ ((cP ⊗ₘ 𝟙 (unitObj B ⊗ (R ⊗ R'))) ◁ ((k8Gen (P ⊗ P') (cS ≫ (N ⊗ₘ 𝟙 S')) (R ⊗ R')).hom ▷ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (R ⊗ R')))) ⊗≫ 𝟙 _) ▷ (𝟙 (((P ⊗ P') ⊗ P) ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ (lunitInv (unitObj B ⊗ (R ⊗ R')) ◁ ((cP ⊗ₘ 𝟙 (unitObj B ⊗ (R ⊗ R'))) ◁ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ (assocInv (P ⊗ P') (P ⊗ S') (R ⊗ R') ◁ (blockInterchange (assocInv (P ⊗ P') P S') (M ⊗ₘ 𝟙 R')).inv)))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ (lunitInv (unitObj B ⊗ (R ⊗ R')) ◁ ((cP ⊗ₘ 𝟙 (unitObj B ⊗ (R ⊗ R'))) ◁ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((assocInv (P ⊗ P') (P ⊗ S') (R ⊗ R') ◁ (tensorIdLeft (P ⊗ P') (P ⊗ S') (M ⊗ₘ 𝟙 R')).inv ≫ (assocInvNat (𝟙 (P ⊗ P')) (𝟙 (P ⊗ S')) (M ⊗ₘ 𝟙 R')).inv) ▷ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))))) ⊗≫
        lunitInv (unitObj B) ◁ ((passCore cP (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        (passCore cP (lunitInv (unitObj B))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))).hom ▷ (assocInv (P ⊗ P') (P ⊗ S') (S ⊗ R') ≫ (assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫ 𝟙 _ := by
          rw [e4]
    _ = _ := by
          bicategory

end Front

end Cattrace.MonoidalBicategory
