import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3GBz
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3f4
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# Region 6f₃GBc₁: brick GB, the left-hand side in block form (atoms 0–36)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; DESIGN57.md §7.5.D'''' brick GB, `gbLHS_eq_frame` of Region6f3GB). The atoms of `KitR²`'s closing (fusion, `S' ⊗ hexS⁻¹`, unfusion, `S' ⊗ ε_{S,R',R}`, `(S' ⊗ η_{R',R,S})⁻¹`) and of slide_W's tail in units form (fusion, `hexS⁻¹ ⊗ S`, unfusion, `ε_{S',R',R} ⊗ S`) as `⊗≫`-blocks `ctx ◁ (cell ▷ ctx')`; pure coherence (`bicategory`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 4000000 in
/-- (GB, conversion 1) Atoms 0–36 — `KitR²`'s closing and slide_W's tail in units form — in block form. -/
theorem gb_c1 (R R' S S' : B) :
    (α_ (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) (assoc S' R' R ⊗ₘ 𝟙 S) (assoc S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ assoc R' R S) ≫ ((𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≫ assocInv S' S (R' ⊗ R))).hom ≫
      (α_ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ assoc R' R S) ≫ ((𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≫ assocInv S' S (R' ⊗ R))).hom ≫
      (α_ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ assoc R' R S) ≫ ((𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≫ assocInv S' S (R' ⊗ R))).inv ≫
      (α_ (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) (assoc S' R' R ⊗ₘ 𝟙 S) (assoc S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ assoc R' R S) ≫ ((𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≫ assocInv S' S (R' ⊗ R))).inv ≫
      (α_ ((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) (assoc S' (R' ⊗ R) S) (((𝟙 S' ⊗ₘ assoc R' R S) ≫ ((𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≫ assocInv S' S (R' ⊗ R))).inv ≫
      (((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S) ◁ ((𝟙 S' ⊗ₘ assoc R' R S) ◁ ((𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ◁ (tensorLeftComp S' (assocInv R' S R) (braid R' S ⊗ₘ 𝟙 R)).hom) ▷ (𝟙 S' ⊗ₘ assoc S R' R)) ▷ assocInv S' S (R' ⊗ R) ≫
      (((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S) ◁ ((𝟙 S' ⊗ₘ assoc R' R S) ◁ (tensorLeftComp S' (𝟙 R' ⊗ₘ braid R S) (assocInv R' S R ≫ (braid R' S ⊗ₘ 𝟙 R))).hom ▷ (𝟙 S' ⊗ₘ assoc S R' R)) ▷ assocInv S' S (R' ⊗ R) ≫
      (((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S) ◁ ((𝟙 S' ⊗ₘ assoc R' R S) ◁ ((tensorFun B).map₂Iso ((Iso.refl (𝟙 S')).prod (hexS R' R S))).inv ▷ (𝟙 S' ⊗ₘ assoc S R' R)) ▷ assocInv S' S (R' ⊗ R) ≫
      (((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S) ◁ ((𝟙 S' ⊗ₘ assoc R' R S) ◁ (tensorLeftComp S' (assocInv R' R S) (braid (R' ⊗ R) S ≫ assocInv S R' R)).inv ▷ (𝟙 S' ⊗ₘ assoc S R' R)) ▷ assocInv S' S (R' ⊗ R) ≫
      (((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S) ◁ ((𝟙 S' ⊗ₘ assoc R' R S) ◁ ((𝟙 S' ⊗ₘ assocInv R' R S) ◁ (tensorLeftComp S' (braid (R' ⊗ R) S) (assocInv S R' R)).inv) ▷ (𝟙 S' ⊗ₘ assoc S R' R)) ▷ assocInv S' S (R' ⊗ R) ≫
      (((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S) ◁ ((𝟙 S' ⊗ₘ assoc R' R S) ◁ (α_ (𝟙 S' ⊗ₘ assocInv R' R S) ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (𝟙 S' ⊗ₘ assoc S R' R)).hom) ▷ assocInv S' S (R' ⊗ R) ≫
      (((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S) ◁ ((𝟙 S' ⊗ₘ assoc R' R S) ◁ (𝟙 S' ⊗ₘ assocInv R' R S) ◁ (α_ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) (𝟙 S' ⊗ₘ assocInv S R' R) (𝟙 S' ⊗ₘ assoc S R' R)).hom) ▷ assocInv S' S (R' ⊗ R) ≫
      (((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S) ◁ ((𝟙 S' ⊗ₘ assoc R' R S) ◁ (α_ (𝟙 S' ⊗ₘ assocInv R' R S) (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R))).inv) ▷ assocInv S' S (R' ⊗ R) ≫
      (((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S) ◁ (α_ (𝟙 S' ⊗ₘ assoc R' R S) ((𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R))).inv ▷ assocInv S' S (R' ⊗ R) ≫
      (((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S) ◁ (((𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)) ◁ (whiskerLeftEquivCounit S' (assocCounit S R' R)).hom) ▷ assocInv S' S (R' ⊗ R) ≫
      (((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S) ◁ (α_ (𝟙 S' ⊗ₘ assoc R' R S) ((𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)) (𝟙 (S' ⊗ S ⊗ R' ⊗ R))).hom ▷ assocInv S' S (R' ⊗ R) ≫
      (((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S) ◁ ((𝟙 S' ⊗ₘ assoc R' R S) ◁ (α_ (𝟙 S' ⊗ₘ assocInv R' R S) (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) (𝟙 (S' ⊗ S ⊗ R' ⊗ R))).hom) ▷ assocInv S' S (R' ⊗ R) ≫
      (((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S) ◁ ((𝟙 S' ⊗ₘ assoc R' R S) ◁ (𝟙 S' ⊗ₘ assocInv R' R S) ◁ (ρ_ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)).hom) ▷ assocInv S' S (R' ⊗ R) ≫
      (((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S) ◁ (α_ (𝟙 S' ⊗ₘ assoc R' R S) (𝟙 S' ⊗ₘ assocInv R' R S) (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)).inv ▷ assocInv S' S (R' ⊗ R) ≫
      (((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S) ◁ (whiskerLeftEquivUnit S' (assocUnit R' R S)).inv ▷ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ▷ assocInv S' S (R' ⊗ R) ≫
      (((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S) ◁ (λ_ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)).hom ▷ assocInv S' S (R' ⊗ R) ≫
      (α_ ((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) (assoc S' (R' ⊗ R) S) ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))).hom ≫
      (α_ (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) (assoc S' R' R ⊗ₘ 𝟙 S) (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))).hom ≫
      (α_ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))).hom ≫
      (α_ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))).inv ≫
      (α_ (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) (assoc S' R' R ⊗ₘ 𝟙 S) (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))).inv ≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ◁ (tensorRightComp (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R) S).hom) ▷ (assoc S' R' R ⊗ₘ 𝟙 S) ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≫
      (tensorRightComp (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R)) S).hom ▷ (assoc S' R' R ⊗ₘ 𝟙 S) ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≫
      ((tensorFun B).map₂Iso ((hexS R' R S').prod (Iso.refl (𝟙 S)))).inv ▷ (assoc S' R' R ⊗ₘ 𝟙 S) ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≫
      (tensorRightComp (assocInv R' R S') (braid (R' ⊗ R) S' ≫ assocInv S' R' R) S).inv ▷ (assoc S' R' R ⊗ₘ 𝟙 S) ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≫
      ((assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (tensorRightComp (braid (R' ⊗ R) S') (assocInv S' R' R) S).inv) ▷ (assoc S' R' R ⊗ₘ 𝟙 S) ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≫
      (α_ (assocInv R' R S' ⊗ₘ 𝟙 S) ((braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S)) (assoc S' R' R ⊗ₘ 𝟙 S)).hom ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≫
      ((assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (α_ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) (assocInv S' R' R ⊗ₘ 𝟙 S) (assoc S' R' R ⊗ₘ 𝟙 S)).hom) ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≫
      (α_ (assocInv R' R S' ⊗ₘ 𝟙 S) (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) ((assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))).inv ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≫
      (((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S)) ◁ (whiskerRightEquivCounit (assocCounit S' R' R) S).hom) ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≫
      (α_ (assocInv R' R S' ⊗ₘ 𝟙 S) (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) (𝟙 ((S' ⊗ R' ⊗ R) ⊗ S))).hom ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≫
      ((assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (ρ_ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S)).hom) ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) =
    𝟙 _ ⊗≫ ((𝟙 (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S)) ◁ (((𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ◁ (tensorLeftComp S' (assocInv R' S R) (braid R' S ⊗ₘ 𝟙 R)).hom) ▷ ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S)) ◁ (((tensorLeftComp S' (𝟙 R' ⊗ₘ braid R S) (assocInv R' S R ≫ (braid R' S ⊗ₘ 𝟙 R))).hom) ▷ ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S)) ◁ ((((tensorFun B).map₂Iso ((Iso.refl (𝟙 S')).prod (hexS R' R S))).inv) ▷ ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S)) ◁ (((tensorLeftComp S' (assocInv R' R S) (braid (R' ⊗ R) S ≫ assocInv S R' R)).inv) ▷ ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S)) ◁ (((𝟙 S' ⊗ₘ assocInv R' R S) ◁ (tensorLeftComp S' (braid (R' ⊗ R) S) (assocInv S R' R)).inv) ▷ ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)) ◁ (((whiskerLeftEquivCounit S' (assocCounit S R' R)).hom) ▷ (assocInv S' S (R' ⊗ R))) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S) ◁ (((whiskerLeftEquivUnit S' (assocUnit R' R S)).inv) ▷ ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ⊗≫
      (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ◁ (tensorRightComp (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R) S).hom) ▷ ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ⊗≫
      ((tensorRightComp (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R)) S).hom) ▷ ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ⊗≫
      (((tensorFun B).map₂Iso ((hexS R' R S').prod (Iso.refl (𝟙 S)))).inv) ▷ ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ⊗≫
      ((tensorRightComp (assocInv R' R S') (braid (R' ⊗ R) S' ≫ assocInv S' R' R) S).inv) ▷ ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ⊗≫
      ((assocInv R' R S' ⊗ₘ 𝟙 S) ◁ (tensorRightComp (braid (R' ⊗ R) S') (assocInv S' R' R) S).inv) ▷ ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ⊗≫
      ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S)) ◁ (((whiskerRightEquivCounit (assocCounit S' R' R) S).hom) ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ⊗≫
      𝟙 ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ⊗≫ 𝟙 _) := by
  bicategory


end BraidedMonoidalBicategory
end Cattrace
