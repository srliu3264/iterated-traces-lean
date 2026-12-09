import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4c4M2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4c3

/-!
# Region 6f₄c₄: KYB#2 — the kill of `(S', S)` through the second Yang–Baxter

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU3, 2026-12-02; Stage 3 M-half (A), CS's P0_M_A_REGIONS, rewrite A5 = KYB#2).
Window: `cyclicShiftA1Post`, the second Yang–Baxter `R ⊗ YBi(S;S',R')`, `cyclicShiftKillSSTail` (15 cells). The pentagon mate `V8c⁻¹` is opened, the
mixed kill `(R ⊗ ν_{S',S}) ⊗ R'` becomes `R ⊗ (ν_{S',S} ⊗ R')` (SL-mid) next to the Yang–Baxter, and
`braid_kill_through_yangBaxter_eq_tensorLeft R S' S R'` replaces `YBi(S;S',R')` and the kill by `YB(S';S,R')` and the kill under `R ⊗ (R' ⊗ −)`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The cells of the region, brought to their final order and form (the chain of the move theorems). -/
theorem cyclicShiftA4_hom_eq_NF (R R' S S' : B) :
    𝟙 ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') ◁ ((tensorIdLeft R S (braid S' R')).inv ▷ (assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') ◁ ((assocNat (𝟙 R) (𝟙 S) (braid S' R')).hom ▷ ((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ ((tensorLeftIso₆₆ R (breenFramedIsoMirror S S' R')).inv ▷ (assocInv R (R' ⊗ S') S)) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ◁ ((assocInvNat (𝟙 R) (braid S' R') (𝟙 S)).hom) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) ◁ ((varSrcLast (whiskerLeftEquivUnit R (assocUnit S S' R')) ((α_ (assoc R S S' ⊗ₘ 𝟙 R') (assoc R (S ⊗ S') R') (𝟙 R ⊗ₘ assoc S S' R')) ≪≫ pentagonator R S S' R')).inv ▷ ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) ◁ ((assocNat (𝟙 R) (braid S S') (𝟙 R')).inv ▷ ((𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) ◁ ((whiskerRightEquivCounit (assocCounit R S S') R').hom ▷ (((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R')) ◁ ((whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R').hom ▷ (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R')) ◁ ((varSrcFirst (whiskerRightEquivCounit (assocCounit R S' S) R') (pentagonator R S' S R')).hom ▷ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((assocNat (𝟙 R) (𝟙 S') (braid S R')).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((tensorIdLeft R S' (braid S R')).hom ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R')) ◁ ((varSrcFirst (assocCounit (R ⊗ S') R' S) ((pentagonator R S' R' S).symm)).hom ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ◁ ((whiskerLeftEquivUnit R (assocUnit S' R' S)).inv ▷ (assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((assocUnit R (S' ⊗ R') S).inv ▷ (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
        (whiskerRightEquivCounit (assocUnit R S' S).symm R').hom ▷ (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) =
    𝟙 ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') ◁ ((tensorIdLeft R S (braid S' R')).inv ▷ (assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') ◁ ((assocNat (𝟙 R) (𝟙 S) (braid S' R')).hom ▷ ((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) ◁ ((pentagonator R S S' R').inv ▷ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) ◁ ((whiskerRightEquivCounit (assocCounit R S S') R').hom ▷ (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R')) ◁ ((assocNat (𝟙 R) (braid S' S) (𝟙 R')).hom ▷ ((𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R') ◁ ((whiskerLeftEquivUnit R (assocUnit S' S R')).hom ▷ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R')) ◁ ((tensorLeftIso₆₆ R (breenFramedIsoMirror S' S R')).hom ▷ ((𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ◁ ((whiskerLeftEquivCounit R (assocCounit R' S S')).hom ▷ ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ◁ ((whiskerLeftEquivCounit R (whiskerLeftEquivCounit R' (syllepsis S' S))).hom ▷ ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ◁ ((whiskerLeftEquivUnit R (assocUnit R' S' S)).inv ▷ (assocInv R (R' ⊗ S') S)) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ◁ ((assocInvNat (𝟙 R) (braid S' R') (𝟙 S)).hom) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R')) ◁ ((varSrcFirst (whiskerRightEquivCounit (assocCounit R S' S) R') (pentagonator R S' S R')).hom ▷ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((assocNat (𝟙 R) (𝟙 S') (braid S R')).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((tensorIdLeft R S' (braid S R')).hom ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R')) ◁ ((varSrcFirst (assocCounit (R ⊗ S') R' S) ((pentagonator R S' R' S).symm)).hom ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ◁ ((whiskerLeftEquivUnit R (assocUnit S' R' S)).inv ▷ (assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((assocUnit R (S' ⊗ R') S).inv ▷ (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
        (whiskerRightEquivCounit (assocUnit R S' S).symm R').hom ▷ (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) :=
  (cyclicShiftA4_moves₁ R R' S S').trans ((cyclicShiftA4_moves₂ R R' S S').trans ((cyclicShiftA4_moves₃ R R' S S').trans ((cyclicShiftA4_moves₄ R R' S S'))))

/-- The frames between the kill of `(R, S)` and the Yang–Baxter `YB(S';S,R')` of Six: the unit constraint behind `F@1`, the `a`-naturality of `b_{S',R'}`, `π⁻¹_{R,S,S',R'}`, the counit of `a_{R,S,S'} ⊗ R'`, the `a`-naturality of `b_{S',S}`, the unit pair of `R ⊗ a_{S',S,R'}`. -/
def cyclicShiftA5Pre (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ assoc R S (R' ⊗ S') ≅
    assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') (whiskerRightIso ((tensorIdLeft R S (braid S' R')).symm) (assoc R S (R' ⊗ S'))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') (assocNat (𝟙 R) (𝟙 S) (braid S' R')) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso ((pentagonator R S S' R').symm) ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S S') R') (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')))) ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) ((𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (whiskerLeftEquivUnit R (assocUnit S' S R')) ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')))) ≪⊗≫
    Iso.refl _

/-- The frames behind the kill of `(S', S)` (still nested under `R ⊗ (R' ⊗ −)`): the `a•`-naturality of `b_{S',R'}`, the pentagon mates in front of `blockStrandHexToHalfLeft`, the closing unit. -/
def cyclicShiftA5Post (R R' S S' : B) :
    (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ assocInv R (R' ⊗ S') S ≅
    assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) (assocInvNat (𝟙 R) (braid S' R') (𝟙 S)) ≪⊗≫
    whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (varSrcFirst (whiskerRightEquivCounit (assocCounit R S' S) R') (pentagonator R S' S R')) ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') (whiskerRightIso ((assocNat (𝟙 R) (𝟙 S') (braid S R')).symm) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') (whiskerRightIso (((tensorIdLeft R S' (braid S R')).symm).symm) (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R')) (whiskerRightIso (varSrcFirst (assocCounit (R ⊗ S') R' S) ((pentagonator R S' R' S).symm)) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit S' R' S)).symm) (assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit R (S' ⊗ R') S).symm) (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (((whiskerRightEquivCounit (assocUnit R S' S).symm R').symm).symm) (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The old segments of region A4, unfolded: the region's cells in the window of the chain of segments. -/
theorem cyclicShiftA4_top_src (R R' S S' : B) :
    𝟙 ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') ◁ ((cyclicShiftA1Post R R' S S').hom ▷ ((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ ((tensorLeftIso₆₆ R (breenFramedIsoMirror S S' R')).inv ▷ (assocInv R (R' ⊗ S') S)) ⊗≫
            (cyclicShiftKillSSTail R R' S S').hom ⊗≫
            𝟙 (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) =
    𝟙 ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) ⊗≫
        (𝟙 ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') ◁ ((tensorIdLeft R S (braid S' R')).inv ▷ (assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') ◁ ((assocNat (𝟙 R) (𝟙 S) (braid S' R')).hom ▷ ((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ ((tensorLeftIso₆₆ R (breenFramedIsoMirror S S' R')).inv ▷ (assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ◁ ((assocInvNat (𝟙 R) (braid S' R') (𝟙 S)).hom) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) ◁ ((varSrcLast (whiskerLeftEquivUnit R (assocUnit S S' R')) ((α_ (assoc R S S' ⊗ₘ 𝟙 R') (assoc R (S ⊗ S') R') (𝟙 R ⊗ₘ assoc S S' R')) ≪≫ pentagonator R S S' R')).inv ▷ ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) ◁ ((assocNat (𝟙 R) (braid S S') (𝟙 R')).inv ▷ ((𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) ◁ ((whiskerRightEquivCounit (assocCounit R S S') R').hom ▷ (((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R')) ◁ ((whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R').hom ▷ (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R')) ◁ ((varSrcFirst (whiskerRightEquivCounit (assocCounit R S' S) R') (pentagonator R S' S R')).hom ▷ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((assocNat (𝟙 R) (𝟙 S') (braid S R')).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((tensorIdLeft R S' (braid S R')).hom ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R')) ◁ ((varSrcFirst (assocCounit (R ⊗ S') R' S) ((pentagonator R S' R' S).symm)).hom ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ◁ ((whiskerLeftEquivUnit R (assocUnit S' R' S)).inv ▷ (assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((assocUnit R (S' ⊗ R') S).inv ▷ (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
            (whiskerRightEquivCounit (assocUnit R S' S).symm R').hom ▷ (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) ⊗≫
            𝟙 (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
        𝟙 (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) := by
  simp only [cyclicShiftA1Post, cyclicShiftKillSSTail, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, 
    Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

set_option maxHeartbeats 1000000 in
/-- The new segments of region A4, unfolded: the region's final cells in the window of the chain of segments. -/
theorem cyclicShiftA4_top_tgt (R R' S S' : B) :
    𝟙 ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) ⊗≫
        (𝟙 ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') ◁ ((tensorIdLeft R S (braid S' R')).inv ▷ (assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') ◁ ((assocNat (𝟙 R) (𝟙 S) (braid S' R')).hom ▷ ((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) ◁ ((pentagonator R S S' R').inv ▷ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) ◁ ((whiskerRightEquivCounit (assocCounit R S S') R').hom ▷ (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R')) ◁ ((assocNat (𝟙 R) (braid S' S) (𝟙 R')).hom ▷ ((𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R') ◁ ((whiskerLeftEquivUnit R (assocUnit S' S R')).hom ▷ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R')) ◁ ((tensorLeftIso₆₆ R (breenFramedIsoMirror S' S R')).hom ▷ ((𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ◁ ((whiskerLeftEquivCounit R (assocCounit R' S S')).hom ▷ ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ◁ ((whiskerLeftEquivCounit R (whiskerLeftEquivCounit R' (syllepsis S' S))).hom ▷ ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ◁ ((whiskerLeftEquivUnit R (assocUnit R' S' S)).inv ▷ (assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) ◁ ((assocInvNat (𝟙 R) (braid S' R') (𝟙 S)).hom) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R')) ◁ ((varSrcFirst (whiskerRightEquivCounit (assocCounit R S' S) R') (pentagonator R S' S R')).hom ▷ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((assocNat (𝟙 R) (𝟙 S') (braid S R')).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((tensorIdLeft R S' (braid S R')).hom ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R')) ◁ ((varSrcFirst (assocCounit (R ⊗ S') R' S) ((pentagonator R S' R' S).symm)).hom ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ◁ ((whiskerLeftEquivUnit R (assocUnit S' R' S)).inv ▷ (assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((assocUnit R (S' ⊗ R') S).inv ▷ (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
            (whiskerRightEquivCounit (assocUnit R S' S).symm R').hom ▷ (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) ⊗≫
            𝟙 (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))) ⊗≫
        𝟙 (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) =
    𝟙 ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R')) ◁ ((cyclicShiftA5Pre R R' S S').hom ▷ ((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R')) ◁ ((tensorLeftIso₆₆ R (breenFramedIsoMirror S' S R')).hom ▷ ((𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ◁ ((whiskerLeftEquivCounit R (assocCounit R' S S')).hom ▷ ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ◁ ((whiskerLeftEquivCounit R (whiskerLeftEquivCounit R' (syllepsis S' S))).hom ▷ ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ◁ ((whiskerLeftEquivUnit R (assocUnit R' S' S)).inv ▷ (assocInv R (R' ⊗ S') S)) ⊗≫
            (cyclicShiftA5Post R R' S S').hom ⊗≫
            𝟙 (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) := by
  simp only [cyclicShiftA5Pre, cyclicShiftA5Post, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

set_option maxHeartbeats 1000000 in
/-- Region A4 at the level of the named segments: `A1Post ybL SSTail` = `A5Pre YB2 cRpSS killSSl uRpSSi A5Post`. -/
theorem cyclicShiftA4_top (R R' S S' : B) :
    𝟙 ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') ◁ ((cyclicShiftA1Post R R' S S').hom ▷ ((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ◁ ((tensorLeftIso₆₆ R (breenFramedIsoMirror S S' R')).inv ▷ (assocInv R (R' ⊗ S') S)) ⊗≫
            (cyclicShiftKillSSTail R R' S S').hom ⊗≫
            𝟙 (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) =
    𝟙 ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R')) ◁ ((cyclicShiftA5Pre R R' S S').hom ▷ ((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R')) ◁ ((tensorLeftIso₆₆ R (breenFramedIsoMirror S' S R')).hom ▷ ((𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ◁ ((whiskerLeftEquivCounit R (assocCounit R' S S')).hom ▷ ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ◁ ((whiskerLeftEquivCounit R (whiskerLeftEquivCounit R' (syllepsis S' S))).hom ▷ ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S)) ⊗≫
            ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ◁ ((whiskerLeftEquivUnit R (assocUnit R' S' S)).inv ▷ (assocInv R (R' ⊗ S') S)) ⊗≫
            (cyclicShiftA5Post R R' S S').hom ⊗≫
            𝟙 (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) := by
  rw [cyclicShiftA4_top_src, cyclicShiftA4_hom_eq_NF, cyclicShiftA4_top_tgt]

end BraidedMonoidalBicategory
end Cattrace
