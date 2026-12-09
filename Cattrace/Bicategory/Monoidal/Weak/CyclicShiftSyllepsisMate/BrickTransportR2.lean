import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR1
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxterMirror
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps

/-!
# Transport bridges, region 2: the transport of the variations (V1)/(V3), and the five-letter tensorator

Helpers for SU2's transport bridges (G1 hand LA, 2026-11-18). The variations `varSrcFirst ε θ`, `varSrcLast η θ` (Struct.lean) move a frame letter
across a square with the counit/unit of its adjoint equivalence; their transport along `− ⊗ V` is the variation of the transported square along the
transported counit/unit (`whiskerRightEquivCounit ε V`, `whiskerRightEquivUnit η V`), the tensorators of the frame letters cancelling pairwise
(`trWhisk_varSrcFirst`, `trWhisk_varSrcLast`). The variations are natural in their source and target (`varSrcFirst_src`, `varSrcFirst_tgt`,
`varSrcLast_src`, `varSrcLast_tgt`). `tensorRightComp₅` is the five-letter tensorator in the nesting of Region6f1a's `tensorRightComp₆`, which is
`tensorRightComp₅` on the last five letters followed by the tensorator of the first (`tensorRightComp₆_eq`). The transports of the two
re-associations `⊗𝟙` of five and six letters are the split-letter re-associations between the tensorators (`trWhisk_assoc₅`,
`trWhisk_assoc₆_last`), and the transport of `hexRVar₁ X Y Z` is SU2's `hexRVar₁TensorRight X Y Z V` (its body, the module not being imported
here) followed by the five-letter tensorator (`trWhisk_hexRVar₁`). The `V ⊗ −` twins carry the prefix `tlWhisk_` / `tensorLeftComp₅`
(functoriality, inverses and identities of `tlWhisk` are the landed `tlWhisk_trans`, `tlWhisk_symm`, `tlWhisk_refl` of SlotRemovalSteps).
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- (V1) is natural in its source: a 2-isomorphism into the source word passes into the square. -/
theorem varSrcFirst_src {X Y W : B} {e : X ⟶ Y} {e' : Y ⟶ X} (ε : e' ≫ e ≅ 𝟙 Y) {F'' F' : Y ⟶ W} {G : X ⟶ W} (φ : F'' ≅ F') (θ : e ≫ F' ≅ G) :
    φ ≪≫ varSrcFirst ε θ = varSrcFirst ε (whiskerLeftIso e φ ≪≫ θ) := by
  ext
  simp only [varSrcFirst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right_assoc]

/-- `varSrcFirst_src` with a continuation. -/
theorem varSrcFirst_src_assoc {X Y W : B} {e : X ⟶ Y} {e' : Y ⟶ X} (ε : e' ≫ e ≅ 𝟙 Y) {F'' F' : Y ⟶ W} {G : X ⟶ W} {H : Y ⟶ W}
    (φ : F'' ≅ F') (θ : e ≫ F' ≅ G) (ψ : e' ≫ G ≅ H) :
    φ ≪≫ (varSrcFirst ε θ ≪≫ ψ) = varSrcFirst ε (whiskerLeftIso e φ ≪≫ θ) ≪≫ ψ := by
  rw [← Iso.trans_assoc, varSrcFirst_src]

/-- (V1) is natural in its target. -/
theorem varSrcFirst_tgt {X Y W : B} {e : X ⟶ Y} {e' : Y ⟶ X} (ε : e' ≫ e ≅ 𝟙 Y) {F' : Y ⟶ W} {G G' : X ⟶ W} (θ : e ≫ F' ≅ G) (ψ : G ≅ G') :
    varSrcFirst ε (θ ≪≫ ψ) = varSrcFirst ε θ ≪≫ whiskerLeftIso e' ψ := by
  ext
  simp [varSrcFirst]

/-- (V3) is natural in its source. -/
theorem varSrcLast_src {X Y W : B} {e : X ⟶ Y} {e' : Y ⟶ X} (η : 𝟙 X ≅ e ≫ e') {F'' F' : W ⟶ X} {G : W ⟶ Y} (φ : F'' ≅ F') (θ : F' ≫ e ≅ G) :
    φ ≪≫ varSrcLast η θ = varSrcLast η (whiskerRightIso φ e ≪≫ θ) := by
  ext
  simp only [varSrcLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc]

/-- (V3) is natural in its target. -/
theorem varSrcLast_tgt {X Y W : B} {e : X ⟶ Y} {e' : Y ⟶ X} (η : 𝟙 X ≅ e ≫ e') {F' : W ⟶ X} {G G' : W ⟶ Y} (θ : F' ≫ e ≅ G) (ψ : G ≅ G') :
    varSrcLast η (θ ≪≫ ψ) = varSrcLast η θ ≪≫ whiskerRightIso ψ e' := by
  ext
  simp [varSrcLast]

variable [MonoidalBicategoryWeak B]

/-- (V1) transported along `− ⊗ V`: `varSrcFirst` of the transported counit and the transported square (merged by the tensorator of `e ⊙ F'`),
followed by the tensorator of `e' ⊙ G`. -/
theorem trWhisk_varSrcFirst {X Y W : B} {e : X ⟶ Y} {e' : Y ⟶ X} (ε : e' ≫ e ≅ 𝟙 Y) {F' : Y ⟶ W} {G : X ⟶ W} (θ : e ≫ F' ≅ G) (V : B) :
    trWhisk (varSrcFirst ε θ) V =
      varSrcFirst (whiskerRightEquivCounit ε V) (tensorRightComp e F' V ≪≫ trWhisk θ V) ≪≫ tensorRightComp e' G V := by
  simp only [varSrcFirst, trWhisk_trans_weak, trWhisk_symm_weak, trWhisk_leftUnitor_weak, trWhisk_whiskerRightIso_weak,
    trWhisk_associator_weak, trWhisk_whiskerLeftIso_weak]
  ext
  simp only [whiskerRightEquivCounit, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, trWhisk, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]

/-- (V3) transported along `− ⊗ V`. -/
theorem trWhisk_varSrcLast {X Y W : B} {e : X ⟶ Y} {e' : Y ⟶ X} (η : 𝟙 X ≅ e ≫ e') {F' : W ⟶ X} {G : W ⟶ Y} (θ : F' ≫ e ≅ G) (V : B) :
    trWhisk (varSrcLast η θ) V =
      varSrcLast (whiskerRightEquivUnit η V) (tensorRightComp F' e V ≪≫ trWhisk θ V) ≪≫ tensorRightComp G e' V := by
  simp only [varSrcLast, trWhisk_trans_weak, trWhisk_symm_weak, trWhisk_rightUnitor_weak, trWhisk_whiskerLeftIso_weak,
    trWhisk_associator_weak, trWhisk_whiskerRightIso_weak]
  ext
  simp only [whiskerRightEquivUnit, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, trWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]

/-- The tensorator for five 1-cells whiskered on the right by `V`, nested as the last five letters of Region6f1a's `tensorRightComp₆`. -/
def tensorRightComp₅ {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : B} (s₁ : Y₀ ⟶ Y₁) (s₂ : Y₁ ⟶ Y₂) (s₃ : Y₂ ⟶ Y₃) (s₄ : Y₃ ⟶ Y₄) (s₅ : Y₄ ⟶ Y₅) (V : B) :
    (s₁ ⊗ₘ 𝟙 V) ≫ (s₂ ⊗ₘ 𝟙 V) ≫ (s₃ ⊗ₘ 𝟙 V) ≫ (s₄ ⊗ₘ 𝟙 V) ≫ (s₅ ⊗ₘ 𝟙 V) ≅ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ⊗ₘ 𝟙 V :=
  whiskerLeftIso (s₁ ⊗ₘ 𝟙 V) (whiskerLeftIso (s₂ ⊗ₘ 𝟙 V) (tensorRightComp₃ s₃ s₄ s₅ V)) ≪≫
    whiskerLeftIso (s₁ ⊗ₘ 𝟙 V) (tensorRightComp s₂ (s₃ ≫ s₄ ≫ s₅) V) ≪≫ tensorRightComp s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅) V

/-- (V1) transported along `V ⊗ −`. -/
theorem tlWhisk_varSrcFirst (V : B) {X Y W : B} {e : X ⟶ Y} {e' : Y ⟶ X} (ε : e' ≫ e ≅ 𝟙 Y) {F' : Y ⟶ W} {G : X ⟶ W} (θ : e ≫ F' ≅ G) :
    tlWhisk V (varSrcFirst ε θ) =
      varSrcFirst (whiskerLeftEquivCounit V ε) (tensorLeftComp V e F' ≪≫ tlWhisk V θ) ≪≫ tensorLeftComp V e' G := by
  simp only [varSrcFirst, tlWhisk_trans, tlWhisk_symm, tlWhisk_leftUnitor_weak, tlWhisk_whiskerRightIso_weak, tlWhisk_associator_weak,
    tlWhisk_whiskerLeftIso_weak]
  ext
  simp only [whiskerLeftEquivCounit, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, tlWhisk, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]

/-- (V3) transported along `V ⊗ −`. -/
theorem tlWhisk_varSrcLast (V : B) {X Y W : B} {e : X ⟶ Y} {e' : Y ⟶ X} (η : 𝟙 X ≅ e ≫ e') {F' : W ⟶ X} {G : W ⟶ Y} (θ : F' ≫ e ≅ G) :
    tlWhisk V (varSrcLast η θ) =
      varSrcLast (whiskerLeftEquivUnit V η) (tensorLeftComp V F' e ≪≫ tlWhisk V θ) ≪≫ tensorLeftComp V G e' := by
  simp only [varSrcLast, tlWhisk_trans, tlWhisk_symm, tlWhisk_rightUnitor_weak, tlWhisk_whiskerLeftIso_weak, tlWhisk_associator_weak,
    tlWhisk_whiskerRightIso_weak]
  ext
  simp only [whiskerLeftEquivUnit, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, tlWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]

/-- The tensorator for five 1-cells whiskered on the left by `V`, nested as the last five letters of Region6f1a's `tensorLeftComp₆`. -/
def tensorLeftComp₅ (V : B) {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : B} (s₁ : Y₀ ⟶ Y₁) (s₂ : Y₁ ⟶ Y₂) (s₃ : Y₂ ⟶ Y₃) (s₄ : Y₃ ⟶ Y₄) (s₅ : Y₄ ⟶ Y₅) :
    (𝟙 V ⊗ₘ s₁) ≫ (𝟙 V ⊗ₘ s₂) ≫ (𝟙 V ⊗ₘ s₃) ≫ (𝟙 V ⊗ₘ s₄) ≫ (𝟙 V ⊗ₘ s₅) ≅ 𝟙 V ⊗ₘ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) :=
  whiskerLeftIso (𝟙 V ⊗ₘ s₁) (whiskerLeftIso (𝟙 V ⊗ₘ s₂) (tensorLeftComp₃ V s₃ s₄ s₅)) ≪≫
    whiskerLeftIso (𝟙 V ⊗ₘ s₁) (tensorLeftComp V s₂ (s₃ ≫ s₄ ≫ s₅)) ≪≫ tensorLeftComp V s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅)

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- `tensorRightComp₆` is `tensorRightComp₅` on the last five letters, whiskered by the first, followed by the tensorator of the first. -/
theorem tensorRightComp₆_eq {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : B} (s₁ : Y₀ ⟶ Y₁) (s₂ : Y₁ ⟶ Y₂) (s₃ : Y₂ ⟶ Y₃) (s₄ : Y₃ ⟶ Y₄) (s₅ : Y₄ ⟶ Y₅) (s₆ : Y₅ ⟶ Y₆)
    (V : B) :
    tensorRightComp₆ s₁ s₂ s₃ s₄ s₅ s₆ V =
      whiskerLeftIso (s₁ ⊗ₘ 𝟙 V) (tensorRightComp₅ s₂ s₃ s₄ s₅ s₆ V) ≪≫ tensorRightComp s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) V := by
  ext
  simp [tensorRightComp₆, tensorRightComp₅]

/-- The transport of the re-association of five letters `(l₁ ⊙ l₂ ⊙ l₃ ⊙ l₄) ⊙ l₅ ≅ l₁ ⊙ l₂ ⊙ l₃ ⊙ l₄ ⊙ l₅` (the `⊗𝟙` closing
`hexRVar₁`): the splitting of the four merged letters, the re-association of the split letters, the five-letter tensorator. -/
theorem trWhisk_assoc₅ {A₀ A₁ A₂ A₃ A₄ A₅ : B} (l₁ : A₀ ⟶ A₁) (l₂ : A₁ ⟶ A₂) (l₃ : A₂ ⟶ A₃) (l₄ : A₃ ⟶ A₄) (l₅ : A₄ ⟶ A₅) (V : B) :
    trWhisk (⊗𝟙 : (l₁ ≫ l₂ ≫ l₃ ≫ l₄) ≫ l₅ ≅ l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) V =
      (tensorRightComp (l₁ ≫ l₂ ≫ l₃ ≫ l₄) l₅ V).symm ≪≫
        whiskerRightIso (tensorRightComp l₁ (l₂ ≫ l₃ ≫ l₄) V).symm (l₅ ⊗ₘ 𝟙 V) ≪≫
        whiskerRightIso (whiskerLeftIso (l₁ ⊗ₘ 𝟙 V) (tensorRightComp₃ l₂ l₃ l₄ V).symm) (l₅ ⊗ₘ 𝟙 V) ≪≫
        (⊗𝟙 : ((l₁ ⊗ₘ 𝟙 V) ≫ (l₂ ⊗ₘ 𝟙 V) ≫ (l₃ ⊗ₘ 𝟙 V) ≫ (l₄ ⊗ₘ 𝟙 V)) ≫ (l₅ ⊗ₘ 𝟙 V) ≅
          (l₁ ⊗ₘ 𝟙 V) ≫ (l₂ ⊗ₘ 𝟙 V) ≫ (l₃ ⊗ₘ 𝟙 V) ≫ (l₄ ⊗ₘ 𝟙 V) ≫ (l₅ ⊗ₘ 𝟙 V)) ≪≫
        tensorRightComp₅ l₁ l₂ l₃ l₄ l₅ V := by
  have h : (⊗𝟙 : (l₁ ≫ l₂ ≫ l₃ ≫ l₄) ≫ l₅ ≅ l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) =
      α_ l₁ (l₂ ≫ l₃ ≫ l₄) l₅ ≪≫ whiskerLeftIso l₁ (α_ l₂ (l₃ ≫ l₄) l₅ ≪≫ whiskerLeftIso l₂ (α_ l₃ l₄ l₅)) :=
    Iso.ext (by simp)
  rw [h]
  simp only [trWhisk_trans_weak, trWhisk_associator_weak, trWhisk_whiskerLeftIso_weak]
  ext
  simp only [tensorRightComp₃, tensorRightComp₅, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc]
  bicategory

/-- The transport of the re-association of six letters `l₁ ⊙ … ⊙ l₆ ≅ (l₁ ⊙ … ⊙ l₅) ⊙ l₆` (the `⊗𝟙` before the closing of a slide):
the six-letter tensorator, the re-association of the split letters, the five-letter tensorator and the tensorator of the last letter. -/
theorem trWhisk_assoc₆_last {A₀ A₁ A₂ A₃ A₄ A₅ A₆ : B} (l₁ : A₀ ⟶ A₁) (l₂ : A₁ ⟶ A₂) (l₃ : A₂ ⟶ A₃) (l₄ : A₃ ⟶ A₄) (l₅ : A₄ ⟶ A₅)
    (l₆ : A₅ ⟶ A₆) (V : B) :
    trWhisk (⊗𝟙 : l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅ ≫ l₆ ≅ (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) ≫ l₆) V =
      (tensorRightComp₆ l₁ l₂ l₃ l₄ l₅ l₆ V).symm ≪≫
        (⊗𝟙 : (l₁ ⊗ₘ 𝟙 V) ≫ (l₂ ⊗ₘ 𝟙 V) ≫ (l₃ ⊗ₘ 𝟙 V) ≫ (l₄ ⊗ₘ 𝟙 V) ≫ (l₅ ⊗ₘ 𝟙 V) ≫ (l₆ ⊗ₘ 𝟙 V) ≅
          ((l₁ ⊗ₘ 𝟙 V) ≫ (l₂ ⊗ₘ 𝟙 V) ≫ (l₃ ⊗ₘ 𝟙 V) ≫ (l₄ ⊗ₘ 𝟙 V) ≫ (l₅ ⊗ₘ 𝟙 V)) ≫ (l₆ ⊗ₘ 𝟙 V)) ≪≫
        whiskerRightIso (tensorRightComp₅ l₁ l₂ l₃ l₄ l₅ V) (l₆ ⊗ₘ 𝟙 V) ≪≫ tensorRightComp (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) l₆ V := by
  have h : (⊗𝟙 : l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅ ≫ l₆ ≅ (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) ≫ l₆) =
      whiskerLeftIso l₁ (whiskerLeftIso l₂ (whiskerLeftIso l₃ (α_ l₄ l₅ l₆).symm ≪≫ (α_ l₃ (l₄ ≫ l₅) l₆).symm) ≪≫
        (α_ l₂ (l₃ ≫ l₄ ≫ l₅) l₆).symm) ≪≫ (α_ l₁ (l₂ ≫ l₃ ≫ l₄ ≫ l₅) l₆).symm :=
    Iso.ext (by simp)
  rw [h]
  simp only [trWhisk_trans_weak, trWhisk_symm_weak, trWhisk_associator_weak, trWhisk_whiskerLeftIso_weak]
  ext
  simp only [tensorRightComp₆, tensorRightComp₃, tensorRightComp₅, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc]
  bicategory


/-- The `V ⊗ −` twin of `tensorRightComp₆_eq`. -/
theorem tensorLeftComp₆_eq (V : B) {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : B} (s₁ : Y₀ ⟶ Y₁) (s₂ : Y₁ ⟶ Y₂) (s₃ : Y₂ ⟶ Y₃) (s₄ : Y₃ ⟶ Y₄) (s₅ : Y₄ ⟶ Y₅)
    (s₆ : Y₅ ⟶ Y₆) :
    tensorLeftComp₆ V s₁ s₂ s₃ s₄ s₅ s₆ =
      whiskerLeftIso (𝟙 V ⊗ₘ s₁) (tensorLeftComp₅ V s₂ s₃ s₄ s₅ s₆) ≪≫ tensorLeftComp V s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) := by
  ext
  simp [tensorLeftComp₆, tensorLeftComp₅]

/-- The `V ⊗ −` twin of `trWhisk_assoc₅`. -/
theorem tlWhisk_assoc₅ (V : B) {A₀ A₁ A₂ A₃ A₄ A₅ : B} (l₁ : A₀ ⟶ A₁) (l₂ : A₁ ⟶ A₂) (l₃ : A₂ ⟶ A₃) (l₄ : A₃ ⟶ A₄) (l₅ : A₄ ⟶ A₅) :
    tlWhisk V (⊗𝟙 : (l₁ ≫ l₂ ≫ l₃ ≫ l₄) ≫ l₅ ≅ l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) =
      (tensorLeftComp V (l₁ ≫ l₂ ≫ l₃ ≫ l₄) l₅).symm ≪≫
        whiskerRightIso (tensorLeftComp V l₁ (l₂ ≫ l₃ ≫ l₄)).symm (𝟙 V ⊗ₘ l₅) ≪≫
        whiskerRightIso (whiskerLeftIso (𝟙 V ⊗ₘ l₁) (tensorLeftComp₃ V l₂ l₃ l₄).symm) (𝟙 V ⊗ₘ l₅) ≪≫
        (⊗𝟙 : ((𝟙 V ⊗ₘ l₁) ≫ (𝟙 V ⊗ₘ l₂) ≫ (𝟙 V ⊗ₘ l₃) ≫ (𝟙 V ⊗ₘ l₄)) ≫ (𝟙 V ⊗ₘ l₅) ≅
          (𝟙 V ⊗ₘ l₁) ≫ (𝟙 V ⊗ₘ l₂) ≫ (𝟙 V ⊗ₘ l₃) ≫ (𝟙 V ⊗ₘ l₄) ≫ (𝟙 V ⊗ₘ l₅)) ≪≫
        tensorLeftComp₅ V l₁ l₂ l₃ l₄ l₅ := by
  have h : (⊗𝟙 : (l₁ ≫ l₂ ≫ l₃ ≫ l₄) ≫ l₅ ≅ l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) =
      α_ l₁ (l₂ ≫ l₃ ≫ l₄) l₅ ≪≫ whiskerLeftIso l₁ (α_ l₂ (l₃ ≫ l₄) l₅ ≪≫ whiskerLeftIso l₂ (α_ l₃ l₄ l₅)) :=
    Iso.ext (by simp)
  rw [h]
  simp only [tlWhisk_trans, tlWhisk_associator_weak, tlWhisk_whiskerLeftIso_weak]
  ext
  simp only [tensorLeftComp₃, tensorLeftComp₅, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc]
  bicategory

/-- The `V ⊗ −` twin of `trWhisk_assoc₆_last`. -/
theorem tlWhisk_assoc₆_last (V : B) {A₀ A₁ A₂ A₃ A₄ A₅ A₆ : B} (l₁ : A₀ ⟶ A₁) (l₂ : A₁ ⟶ A₂) (l₃ : A₂ ⟶ A₃) (l₄ : A₃ ⟶ A₄) (l₅ : A₄ ⟶ A₅)
    (l₆ : A₅ ⟶ A₆) :
    tlWhisk V (⊗𝟙 : l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅ ≫ l₆ ≅ (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) ≫ l₆) =
      (tensorLeftComp₆ V l₁ l₂ l₃ l₄ l₅ l₆).symm ≪≫
        (⊗𝟙 : (𝟙 V ⊗ₘ l₁) ≫ (𝟙 V ⊗ₘ l₂) ≫ (𝟙 V ⊗ₘ l₃) ≫ (𝟙 V ⊗ₘ l₄) ≫ (𝟙 V ⊗ₘ l₅) ≫ (𝟙 V ⊗ₘ l₆) ≅
          ((𝟙 V ⊗ₘ l₁) ≫ (𝟙 V ⊗ₘ l₂) ≫ (𝟙 V ⊗ₘ l₃) ≫ (𝟙 V ⊗ₘ l₄) ≫ (𝟙 V ⊗ₘ l₅)) ≫ (𝟙 V ⊗ₘ l₆)) ≪≫
        whiskerRightIso (tensorLeftComp₅ V l₁ l₂ l₃ l₄ l₅) (𝟙 V ⊗ₘ l₆) ≪≫ tensorLeftComp V (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) l₆ := by
  have h : (⊗𝟙 : l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅ ≫ l₆ ≅ (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) ≫ l₆) =
      whiskerLeftIso l₁ (whiskerLeftIso l₂ (whiskerLeftIso l₃ (α_ l₄ l₅ l₆).symm ≪≫ (α_ l₃ (l₄ ≫ l₅) l₆).symm) ≪≫
        (α_ l₂ (l₃ ≫ l₄ ≫ l₅) l₆).symm) ≪≫ (α_ l₁ (l₂ ≫ l₃ ≫ l₄ ≫ l₅) l₆).symm :=
    Iso.ext (by simp)
  rw [h]
  simp only [tlWhisk_trans, tlWhisk_symm, tlWhisk_associator_weak, tlWhisk_whiskerLeftIso_weak]
  ext
  simp only [tensorLeftComp₆, tensorLeftComp₃, tensorLeftComp₅, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc]
  bicategory

end BraidedMonoidalBicategory

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The structural isomorphism of a composite `f ⊙ g` with itself, as `≪⊗≫` finds it (the instance `whiskerLeft f` over `refl g`), is the
identity. -/
theorem bicategoricalCoherence_whiskerLeft_refl_eq {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : (⊗𝟙 : f ≫ g ≅ f ≫ g) = Iso.refl (f ≫ g) :=
  Iso.ext (by simp)

variable [MonoidalBicategoryWeak B]

/-- The transport of the structural isomorphism of a composite with itself. -/
theorem trWhisk_coh_whiskerLeft_refl {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (V : B) :
    trWhisk (⊗𝟙 : f ≫ g ≅ f ≫ g) V = Iso.refl ((f ≫ g) ⊗ₘ 𝟙 V) := by
  rw [bicategoricalCoherence_whiskerLeft_refl_eq, trWhisk_refl_weak]

/-- The `V ⊗ −` twin. -/
theorem tlWhisk_coh_whiskerLeft_refl (V : B) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    tlWhisk V (⊗𝟙 : f ≫ g ≅ f ≫ g) = Iso.refl (𝟙 V ⊗ₘ (f ≫ g)) := by
  rw [bicategoricalCoherence_whiskerLeft_refl_eq, tlWhisk_refl]

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- The transport of `hexRVar₁ X Y Z` is SU2's `hexRVar₁TensorRight X Y Z V` (written out: the (V1)/(V3) mates of
`tensorRightIso₃₃ (hexR X Y Z) V` along the transported counit and unit) followed by the five-letter tensorator. -/
theorem trWhisk_hexRVar₁ (X Y Z V : B) :
    trWhisk (hexRVar₁ X Y Z) V =
      (varSrcLast (whiskerRightEquivUnit (assocUnit Y Z X) V)
          (varSrcFirst (whiskerRightEquivCounit (assocCounit X Y Z) V) (tensorRightIso₃₃ (hexR X Y Z) V)) ≪⊗≫
        (Iso.refl ((assocInv X Y Z ⊗ₘ 𝟙 V) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc Y X Z ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 V) ≫
          (assocInv Y Z X ⊗ₘ 𝟙 V)))) ≪≫
        tensorRightComp₅ (assocInv X Y Z) (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z) (𝟙 Y ⊗ₘ braid X Z) (assocInv Y Z X) V := by
  simp only [hexRVar₁, bicategoricalIsoComp, trWhisk_trans_weak, Iso.trans_refl, trWhisk_varSrcLast, trWhisk_varSrcFirst, trWhisk_assoc₅]
  rw [varSrcFirst_src_assoc]
  ext
  simp only [varSrcLast, varSrcFirst, tensorRightIso₃₃, tensorRightComp₃, tensorRightComp₅, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, trWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]


/-- The `V ⊗ −` twin: the transport of `hexRVar₁ X Y Z` is SU2's `hexRVar₁TensorLeft V X Y Z` (written out) followed by the five-letter
tensorator. -/
theorem tlWhisk_hexRVar₁ (V X Y Z : B) :
    tlWhisk V (hexRVar₁ X Y Z) =
      (varSrcLast (whiskerLeftEquivUnit V (assocUnit Y Z X))
          (varSrcFirst (whiskerLeftEquivCounit V (assocCounit X Y Z)) (tensorLeftIso₃₃ V (hexR X Y Z))) ≪⊗≫
        (Iso.refl ((𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫
          (𝟙 V ⊗ₘ assocInv Y Z X)))) ≪≫
        tensorLeftComp₅ V (assocInv X Y Z) (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z) (𝟙 Y ⊗ₘ braid X Z) (assocInv Y Z X) := by
  simp only [hexRVar₁, bicategoricalIsoComp, tlWhisk_trans, Iso.trans_refl, tlWhisk_varSrcLast, tlWhisk_varSrcFirst, tlWhisk_assoc₅]
  rw [varSrcFirst_src_assoc]
  ext
  simp only [varSrcLast, varSrcFirst, tensorLeftIso₃₃, tensorLeftComp₃, tensorLeftComp₅, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, tlWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]

end BraidedMonoidalBicategory
end Cattrace
