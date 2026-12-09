import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterTransport
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20g
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b9k
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b7h
import Cattrace.Bicategory.HeadAction
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# Region 6f₄c₃: KYB#1 — the kill of `(R, S)` through the first Yang–Baxter — the window lemma `cyclicShiftA4_pentMate`

One window lemma of region A3 (`Region6f4c3W` imports this module; the move modules cite the lemma verbatim). The statement is FROZEN.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

private def cyclicShiftA4_pentMateFS1 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (headAct02 ((assocCounit (S ⊗ R) R' S').symm : 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')) ≅ assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S') (𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))

private def cyclicShiftA4_pentMateFS2 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (headAct02 (whiskerRightEquivUnit (assocUnit S R R') S' : 𝟙 (((S ⊗ R) ⊗ R') ⊗ S') ≅ (assoc S R R' ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S')) (assoc (S ⊗ R) R' S' ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))

private def cyclicShiftA4_pentMateFS3 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (headAct02 (assocUnit S (R ⊗ R') S' : 𝟙 ((S ⊗ (R ⊗ R')) ⊗ S') ≅ assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S') ((assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))))

private def cyclicShiftA4_pentMateFS4 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc S (R ⊗ R') S') (headAct02 (whiskerLeftEquivUnit S (assocUnit R R' S') : 𝟙 (S ⊗ ((R ⊗ R') ⊗ S')) ≅ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) (assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))))

private def cyclicShiftA4_pentMateFS5 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (headAct32 (pentagonator S R R' S' : (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≅ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S')) ((𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))

private def cyclicShiftA4_pentMateFS6 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (headAct20 (assocCounit (S ⊗ R) R' S' : assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S' ≅ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))

private def cyclicShiftA4_pentMateFS7 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assoc S R (R' ⊗ S')) (whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R R' S')) (whiskerLeftIso (assocInv S (R ⊗ R') S') (whiskerLeftIso ((assocInv S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc (S ⊗ R) R' S') (headAct02 (assocUnit S R (R' ⊗ S') : 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')) ≅ assoc S R (R' ⊗ S') ≫ assocInv S R (R' ⊗ S')) (𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))))))

private def cyclicShiftA4_pentMateFS8 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assoc S R (R' ⊗ S')) (whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R R' S')) (whiskerLeftIso (assocInv S (R ⊗ R') S') (whiskerLeftIso ((assocInv S R R' ⊗ₘ 𝟙 S')) (headAct23 ((pentagonator S R R' S').symm : assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≅ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S')) (assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))))))

private def cyclicShiftA4_pentMateFS9 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assoc S R (R' ⊗ S')) (whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R R' S')) (whiskerLeftIso (assocInv S (R ⊗ R') S') (headAct20 (whiskerRightEquivCounit (assocCounit S R R') S' : (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≅ 𝟙 ((S ⊗ (R ⊗ R')) ⊗ S')) (assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))))

private def cyclicShiftA4_pentMateFS10 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assoc S R (R' ⊗ S')) (whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R R' S')) (headAct20 (assocCounit S (R ⊗ R') S' : assocInv S (R ⊗ R') S' ≫ assoc S (R ⊗ R') S' ≅ 𝟙 (S ⊗ ((R ⊗ R') ⊗ S'))) ((𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))))

private def cyclicShiftA4_pentMateFS11 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assoc S R (R' ⊗ S')) (headAct20 (whiskerLeftEquivCounit S (assocCounit R R' S') : (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ assoc R R' S') ≅ 𝟙 (S ⊗ (R ⊗ (R' ⊗ S')))) (assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))

private def cyclicShiftA4_pentMateFS12 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (headAct20 ((assocUnit S R (R' ⊗ S')).symm : assoc S R (R' ⊗ S') ≫ assocInv S R (R' ⊗ S') ≅ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))) (𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))

private def cyclicShiftA4_pentMateFC1 (R R' S S' : B) :=
  cyclicShiftA4_pentMateFS1 R R' S S' ≪≫ cyclicShiftA4_pentMateFS2 R R' S S' ≪≫ cyclicShiftA4_pentMateFS3 R R' S S' ≪≫ cyclicShiftA4_pentMateFS4 R R' S S' ≪≫ cyclicShiftA4_pentMateFS5 R R' S S' ≪≫ cyclicShiftA4_pentMateFS6 R R' S S' ≪≫ cyclicShiftA4_pentMateFS7 R R' S S' ≪≫ cyclicShiftA4_pentMateFS8 R R' S S' ≪≫ cyclicShiftA4_pentMateFS9 R R' S S' ≪≫ cyclicShiftA4_pentMateFS10 R R' S S' ≪≫ cyclicShiftA4_pentMateFS11 R R' S S' ≪≫ cyclicShiftA4_pentMateFS12 R R' S S' ≪≫ Iso.refl _

private def cyclicShiftA4_pentMateFS13 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso (assoc (S ⊗ R) R' S') (whiskerLeftIso (assoc S R (R' ⊗ S')) (whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R R' S')) (whiskerLeftIso (assocInv S (R ⊗ R') S') (whiskerLeftIso ((assocInv S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc (S ⊗ R) R' S') (headAct02 (assocUnit S R (R' ⊗ S') : 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')) ≅ assoc S R (R' ⊗ S') ≫ assocInv S R (R' ⊗ S')) (𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))))))))

private def cyclicShiftA4_pentMateFS14 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (headAct20 (assocCounit (S ⊗ R) R' S' : assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S' ≅ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))

private theorem cyclicShiftA4_pentMateFM1 (R R' S S' : B) : cyclicShiftA4_pentMateFS6 R R' S S' ≪≫ cyclicShiftA4_pentMateFS7 R R' S S' = cyclicShiftA4_pentMateFS13 R R' S S' ≪≫ cyclicShiftA4_pentMateFS14 R R' S S' :=
  headAct_wl_pair _ (headAct20_nat _ _)

private def cyclicShiftA4_pentMateFS15 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc S (R ⊗ R') S') (whiskerLeftIso ((𝟙 S ⊗ₘ assoc R R' S')) (whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R R' S')) (whiskerLeftIso (assocInv S (R ⊗ R') S') (whiskerLeftIso ((assocInv S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc (S ⊗ R) R' S') (headAct02 (assocUnit S R (R' ⊗ S') : 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')) ≅ assoc S R (R' ⊗ S') ≫ assocInv S R (R' ⊗ S')) (𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))))))))))

private def cyclicShiftA4_pentMateFS16 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (headAct32 (pentagonator S R R' S' : (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≅ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S')) ((𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))

private theorem cyclicShiftA4_pentMateFM2 (R R' S S' : B) : cyclicShiftA4_pentMateFS5 R R' S S' ≪≫ cyclicShiftA4_pentMateFS13 R R' S S' = cyclicShiftA4_pentMateFS15 R R' S S' ≪≫ cyclicShiftA4_pentMateFS16 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct32_nat _ _))

private def cyclicShiftA4_pentMateFS17 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc S (R ⊗ R') S') (whiskerLeftIso (assocInv S (R ⊗ R') S') (whiskerLeftIso ((assocInv S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc (S ⊗ R) R' S') (headAct02 (assocUnit S R (R' ⊗ S') : 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')) ≅ assoc S R (R' ⊗ S') ≫ assocInv S R (R' ⊗ S')) (𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))))))))

private def cyclicShiftA4_pentMateFS18 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc S (R ⊗ R') S') (headAct02 (whiskerLeftEquivUnit S (assocUnit R R' S') : 𝟙 (S ⊗ ((R ⊗ R') ⊗ S')) ≅ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) (assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))))

private theorem cyclicShiftA4_pentMateFM3 (R R' S S' : B) : cyclicShiftA4_pentMateFS4 R R' S S' ≪≫ cyclicShiftA4_pentMateFS15 R R' S S' = cyclicShiftA4_pentMateFS17 R R' S S' ≪≫ cyclicShiftA4_pentMateFS18 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct02_nat _ _))))

private def cyclicShiftA4_pentMateFS19 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso ((assocInv S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc (S ⊗ R) R' S') (headAct02 (assocUnit S R (R' ⊗ S') : 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')) ≅ assoc S R (R' ⊗ S') ≫ assocInv S R (R' ⊗ S')) (𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))))))

private def cyclicShiftA4_pentMateFS20 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (headAct02 (assocUnit S (R ⊗ R') S' : 𝟙 ((S ⊗ (R ⊗ R')) ⊗ S') ≅ assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S') ((assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))))

private theorem cyclicShiftA4_pentMateFM4 (R R' S S' : B) : cyclicShiftA4_pentMateFS3 R R' S S' ≪≫ cyclicShiftA4_pentMateFS17 R R' S S' = cyclicShiftA4_pentMateFS19 R R' S S' ≪≫ cyclicShiftA4_pentMateFS20 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct02_nat _ _)))

private def cyclicShiftA4_pentMateFS21 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso (assoc (S ⊗ R) R' S') (headAct02 (assocUnit S R (R' ⊗ S') : 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')) ≅ assoc S R (R' ⊗ S') ≫ assocInv S R (R' ⊗ S')) (𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))))

private def cyclicShiftA4_pentMateFS22 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (headAct02 (whiskerRightEquivUnit (assocUnit S R R') S' : 𝟙 (((S ⊗ R) ⊗ R') ⊗ S') ≅ (assoc S R R' ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S')) (assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))

private theorem cyclicShiftA4_pentMateFM5 (R R' S S' : B) : cyclicShiftA4_pentMateFS2 R R' S S' ≪≫ cyclicShiftA4_pentMateFS19 R R' S S' = cyclicShiftA4_pentMateFS21 R R' S S' ≪≫ cyclicShiftA4_pentMateFS22 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct02_nat _ _))

private def cyclicShiftA4_pentMateFS23 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso (assoc (S ⊗ R) R' S') (whiskerLeftIso (assoc S R (R' ⊗ S')) (whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R R' S')) (whiskerLeftIso (assocInv S (R ⊗ R') S') (whiskerLeftIso ((assocInv S R R' ⊗ₘ 𝟙 S')) (headAct23 ((pentagonator S R R' S').symm : assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≅ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S')) (assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))))))))

private def cyclicShiftA4_pentMateFS24 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (headAct20 (assocCounit (S ⊗ R) R' S' : assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S' ≅ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))

private theorem cyclicShiftA4_pentMateFM6 (R R' S S' : B) : cyclicShiftA4_pentMateFS14 R R' S S' ≪≫ cyclicShiftA4_pentMateFS8 R R' S S' = cyclicShiftA4_pentMateFS23 R R' S S' ≪≫ cyclicShiftA4_pentMateFS24 R R' S S' :=
  headAct_wl_pair _ (headAct20_nat _ _)

private def cyclicShiftA4_pentMateFS25 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc S (R ⊗ R') S') (whiskerLeftIso ((𝟙 S ⊗ₘ assoc R R' S')) (whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R R' S')) (whiskerLeftIso (assocInv S (R ⊗ R') S') (whiskerLeftIso ((assocInv S R R' ⊗ₘ 𝟙 S')) (headAct23 ((pentagonator S R R' S').symm : assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≅ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S')) (assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))))))))

private def cyclicShiftA4_pentMateFS26 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (headAct32 (pentagonator S R R' S' : (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≅ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S')) ((𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))

private theorem cyclicShiftA4_pentMateFM7 (R R' S S' : B) : cyclicShiftA4_pentMateFS16 R R' S S' ≪≫ cyclicShiftA4_pentMateFS23 R R' S S' = cyclicShiftA4_pentMateFS25 R R' S S' ≪≫ cyclicShiftA4_pentMateFS26 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct32_nat _ _))

private def cyclicShiftA4_pentMateFS27 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc S (R ⊗ R') S') (whiskerLeftIso (assocInv S (R ⊗ R') S') (whiskerLeftIso ((assocInv S R R' ⊗ₘ 𝟙 S')) (headAct23 ((pentagonator S R R' S').symm : assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≅ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S')) (assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))))))

private def cyclicShiftA4_pentMateFS28 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc S (R ⊗ R') S') (headAct02 (whiskerLeftEquivUnit S (assocUnit R R' S') : 𝟙 (S ⊗ ((R ⊗ R') ⊗ S')) ≅ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) (assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))))

private theorem cyclicShiftA4_pentMateFM8 (R R' S S' : B) : cyclicShiftA4_pentMateFS18 R R' S S' ≪≫ cyclicShiftA4_pentMateFS25 R R' S S' = cyclicShiftA4_pentMateFS27 R R' S S' ≪≫ cyclicShiftA4_pentMateFS28 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct02_nat _ _))))

private def cyclicShiftA4_pentMateFS29 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso ((assocInv S R R' ⊗ₘ 𝟙 S')) (headAct23 ((pentagonator S R R' S').symm : assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≅ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S')) (assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))))

private def cyclicShiftA4_pentMateFS30 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (headAct02 (assocUnit S (R ⊗ R') S' : 𝟙 ((S ⊗ (R ⊗ R')) ⊗ S') ≅ assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S') ((assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))))

private theorem cyclicShiftA4_pentMateFM9 (R R' S S' : B) : cyclicShiftA4_pentMateFS20 R R' S S' ≪≫ cyclicShiftA4_pentMateFS27 R R' S S' = cyclicShiftA4_pentMateFS29 R R' S S' ≪≫ cyclicShiftA4_pentMateFS30 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct02_nat _ _)))

private def cyclicShiftA4_pentMateFS31 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (headAct23 ((pentagonator S R R' S').symm : assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≅ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S')) (assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))

private def cyclicShiftA4_pentMateFS32 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (headAct02 (whiskerRightEquivUnit (assocUnit S R R') S' : 𝟙 (((S ⊗ R) ⊗ R') ⊗ S') ≅ (assoc S R R' ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S')) ((assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))

private theorem cyclicShiftA4_pentMateFM10 (R R' S S' : B) : cyclicShiftA4_pentMateFS22 R R' S S' ≪≫ cyclicShiftA4_pentMateFS29 R R' S S' = cyclicShiftA4_pentMateFS31 R R' S S' ≪≫ cyclicShiftA4_pentMateFS32 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct02_nat _ _))

private def cyclicShiftA4_pentMateFS33 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso (assoc (S ⊗ R) R' S') (whiskerLeftIso (assoc S R (R' ⊗ S')) (whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R R' S')) (whiskerLeftIso (assocInv S (R ⊗ R') S') (headAct20 (whiskerRightEquivCounit (assocCounit S R R') S' : (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≅ 𝟙 ((S ⊗ (R ⊗ R')) ⊗ S')) (assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))))))

private def cyclicShiftA4_pentMateFS34 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (headAct20 (assocCounit (S ⊗ R) R' S' : assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S' ≅ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))

private theorem cyclicShiftA4_pentMateFM11 (R R' S S' : B) : cyclicShiftA4_pentMateFS24 R R' S S' ≪≫ cyclicShiftA4_pentMateFS9 R R' S S' = cyclicShiftA4_pentMateFS33 R R' S S' ≪≫ cyclicShiftA4_pentMateFS34 R R' S S' :=
  headAct_wl_pair _ (headAct20_nat _ _)

private def cyclicShiftA4_pentMateFS35 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc S (R ⊗ R') S') (whiskerLeftIso ((𝟙 S ⊗ₘ assoc R R' S')) (whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R R' S')) (whiskerLeftIso (assocInv S (R ⊗ R') S') (headAct20 (whiskerRightEquivCounit (assocCounit S R R') S' : (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≅ 𝟙 ((S ⊗ (R ⊗ R')) ⊗ S')) (assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))))))))

private def cyclicShiftA4_pentMateFS36 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (headAct32 (pentagonator S R R' S' : (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≅ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S')) ((𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))

private theorem cyclicShiftA4_pentMateFM12 (R R' S S' : B) : cyclicShiftA4_pentMateFS26 R R' S S' ≪≫ cyclicShiftA4_pentMateFS33 R R' S S' = cyclicShiftA4_pentMateFS35 R R' S S' ≪≫ cyclicShiftA4_pentMateFS36 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct32_nat _ _))

private def cyclicShiftA4_pentMateFS37 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc S (R ⊗ R') S') (whiskerLeftIso (assocInv S (R ⊗ R') S') (headAct20 (whiskerRightEquivCounit (assocCounit S R R') S' : (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≅ 𝟙 ((S ⊗ (R ⊗ R')) ⊗ S')) (assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))))))

private def cyclicShiftA4_pentMateFS38 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc S (R ⊗ R') S') (headAct02 (whiskerLeftEquivUnit S (assocUnit R R' S') : 𝟙 (S ⊗ ((R ⊗ R') ⊗ S')) ≅ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) (assocInv S (R ⊗ R') S' ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))))

private theorem cyclicShiftA4_pentMateFM13 (R R' S S' : B) : cyclicShiftA4_pentMateFS28 R R' S S' ≪≫ cyclicShiftA4_pentMateFS35 R R' S S' = cyclicShiftA4_pentMateFS37 R R' S S' ≪≫ cyclicShiftA4_pentMateFS38 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct02_nat _ _))))

private def cyclicShiftA4_pentMateFS39 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (headAct20 (whiskerRightEquivCounit (assocCounit S R R') S' : (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≅ 𝟙 ((S ⊗ (R ⊗ R')) ⊗ S')) (assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))))

private def cyclicShiftA4_pentMateFS40 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (headAct02 (assocUnit S (R ⊗ R') S' : 𝟙 ((S ⊗ (R ⊗ R')) ⊗ S') ≅ assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S') (assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))))

private theorem cyclicShiftA4_pentMateFM14 (R R' S S' : B) : cyclicShiftA4_pentMateFS30 R R' S S' ≪≫ cyclicShiftA4_pentMateFS37 R R' S S' = cyclicShiftA4_pentMateFS39 R R' S S' ≪≫ cyclicShiftA4_pentMateFS40 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct02_nat _ _)))

private theorem cyclicShiftA4_pentMateFM15 (R R' S S' : B) : cyclicShiftA4_pentMateFS32 R R' S S' ≪≫ cyclicShiftA4_pentMateFS39 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_zigzag_unit_counit (whiskerRightEquivUnit (assocUnit S R R') S') (whiskerRightEquivCounit (assocCounit S R R') S') (whiskerRightEquiv_assocUnit_assocCounit_left S R R' S') _))

private def cyclicShiftA4_pentMateFC2 (R R' S S' : B) :=
  cyclicShiftA4_pentMateFS1 R R' S S' ≪≫ cyclicShiftA4_pentMateFS21 R R' S S' ≪≫ cyclicShiftA4_pentMateFS31 R R' S S' ≪≫ cyclicShiftA4_pentMateFS40 R R' S S' ≪≫ cyclicShiftA4_pentMateFS38 R R' S S' ≪≫ cyclicShiftA4_pentMateFS36 R R' S S' ≪≫ cyclicShiftA4_pentMateFS34 R R' S S' ≪≫ cyclicShiftA4_pentMateFS10 R R' S S' ≪≫ cyclicShiftA4_pentMateFS11 R R' S S' ≪≫ cyclicShiftA4_pentMateFS12 R R' S S' ≪≫ Iso.refl _

private theorem cyclicShiftA4_pentMateFE16 (R R' S S' : B) : cyclicShiftA4_pentMateFC1 R R' S S' = cyclicShiftA4_pentMateFC2 R R' S S' := by
  unfold cyclicShiftA4_pentMateFC1
  rw [headAct_trans_pair (cyclicShiftA4_pentMateFM1 R R' S S')]
  rw [headAct_trans_pair (cyclicShiftA4_pentMateFM2 R R' S S')]
  rw [headAct_trans_pair (cyclicShiftA4_pentMateFM3 R R' S S')]
  rw [headAct_trans_pair (cyclicShiftA4_pentMateFM4 R R' S S')]
  rw [headAct_trans_pair (cyclicShiftA4_pentMateFM5 R R' S S')]
  rw [headAct_trans_pair (cyclicShiftA4_pentMateFM6 R R' S S')]
  rw [headAct_trans_pair (cyclicShiftA4_pentMateFM7 R R' S S')]
  rw [headAct_trans_pair (cyclicShiftA4_pentMateFM8 R R' S S')]
  rw [headAct_trans_pair (cyclicShiftA4_pentMateFM9 R R' S S')]
  rw [headAct_trans_pair (cyclicShiftA4_pentMateFM10 R R' S S')]
  rw [headAct_trans_pair (cyclicShiftA4_pentMateFM11 R R' S S')]
  rw [headAct_trans_pair (cyclicShiftA4_pentMateFM12 R R' S S')]
  rw [headAct_trans_pair (cyclicShiftA4_pentMateFM13 R R' S S')]
  rw [headAct_trans_pair (cyclicShiftA4_pentMateFM14 R R' S S')]
  rw [headAct_trans_pair_refl (cyclicShiftA4_pentMateFM15 R R' S S')]
  rfl

private def cyclicShiftA4_pentMateFS41 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso (assoc (S ⊗ R) R' S') (whiskerLeftIso (assoc S R (R' ⊗ S')) (whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R R' S')) (headAct20 (assocCounit S (R ⊗ R') S' : assocInv S (R ⊗ R') S' ≫ assoc S (R ⊗ R') S' ≅ 𝟙 (S ⊗ ((R ⊗ R') ⊗ S'))) ((𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))))))

private def cyclicShiftA4_pentMateFS42 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (headAct20 (assocCounit (S ⊗ R) R' S' : assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S' ≅ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))

private theorem cyclicShiftA4_pentMateFM17 (R R' S S' : B) : cyclicShiftA4_pentMateFS34 R R' S S' ≪≫ cyclicShiftA4_pentMateFS10 R R' S S' = cyclicShiftA4_pentMateFS41 R R' S S' ≪≫ cyclicShiftA4_pentMateFS42 R R' S S' :=
  headAct_wl_pair _ (headAct20_nat _ _)

private def cyclicShiftA4_pentMateFS43 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc S (R ⊗ R') S') (whiskerLeftIso ((𝟙 S ⊗ₘ assoc R R' S')) (whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R R' S')) (headAct20 (assocCounit S (R ⊗ R') S' : assocInv S (R ⊗ R') S' ≫ assoc S (R ⊗ R') S' ≅ 𝟙 (S ⊗ ((R ⊗ R') ⊗ S'))) ((𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))))))

private def cyclicShiftA4_pentMateFS44 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (headAct32 (pentagonator S R R' S' : (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≅ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S')) ((𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))

private theorem cyclicShiftA4_pentMateFM18 (R R' S S' : B) : cyclicShiftA4_pentMateFS36 R R' S S' ≪≫ cyclicShiftA4_pentMateFS41 R R' S S' = cyclicShiftA4_pentMateFS43 R R' S S' ≪≫ cyclicShiftA4_pentMateFS44 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct32_nat _ _))

private def cyclicShiftA4_pentMateFS45 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc S (R ⊗ R') S') (headAct20 (assocCounit S (R ⊗ R') S' : assocInv S (R ⊗ R') S' ≫ assoc S (R ⊗ R') S' ≅ 𝟙 (S ⊗ ((R ⊗ R') ⊗ S'))) ((𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))))

private def cyclicShiftA4_pentMateFS46 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc S (R ⊗ R') S') (headAct02 (whiskerLeftEquivUnit S (assocUnit R R' S') : 𝟙 (S ⊗ ((R ⊗ R') ⊗ S')) ≅ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ((𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))))

private theorem cyclicShiftA4_pentMateFM19 (R R' S S' : B) : cyclicShiftA4_pentMateFS38 R R' S S' ≪≫ cyclicShiftA4_pentMateFS43 R R' S S' = cyclicShiftA4_pentMateFS45 R R' S S' ≪≫ cyclicShiftA4_pentMateFS46 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct02_nat _ _))))

private theorem cyclicShiftA4_pentMateFM20 (R R' S S' : B) : cyclicShiftA4_pentMateFS40 R R' S S' ≪≫ cyclicShiftA4_pentMateFS45 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_zigzag_unit_counit (assocUnit S (R ⊗ R') S') (assocCounit S (R ⊗ R') S') (assocUnit_assocCounit_left S (R ⊗ R') S') _)))

private def cyclicShiftA4_pentMateFC3 (R R' S S' : B) :=
  cyclicShiftA4_pentMateFS1 R R' S S' ≪≫ cyclicShiftA4_pentMateFS21 R R' S S' ≪≫ cyclicShiftA4_pentMateFS31 R R' S S' ≪≫ cyclicShiftA4_pentMateFS46 R R' S S' ≪≫ cyclicShiftA4_pentMateFS44 R R' S S' ≪≫ cyclicShiftA4_pentMateFS42 R R' S S' ≪≫ cyclicShiftA4_pentMateFS11 R R' S S' ≪≫ cyclicShiftA4_pentMateFS12 R R' S S' ≪≫ Iso.refl _

private theorem cyclicShiftA4_pentMateFE21 (R R' S S' : B) : cyclicShiftA4_pentMateFC2 R R' S S' = cyclicShiftA4_pentMateFC3 R R' S S' := by
  unfold cyclicShiftA4_pentMateFC2
  rw [headAct_trans_pair (cyclicShiftA4_pentMateFM17 R R' S S')]
  rw [headAct_trans_pair (cyclicShiftA4_pentMateFM18 R R' S S')]
  rw [headAct_trans_pair (cyclicShiftA4_pentMateFM19 R R' S S')]
  rw [headAct_trans_pair_refl (cyclicShiftA4_pentMateFM20 R R' S S')]
  rfl

private def cyclicShiftA4_pentMateFS47 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso (assoc (S ⊗ R) R' S') (whiskerLeftIso (assoc S R (R' ⊗ S')) (headAct20 (whiskerLeftEquivCounit S (assocCounit R R' S') : (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ assoc R R' S') ≅ 𝟙 (S ⊗ (R ⊗ (R' ⊗ S')))) (assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))))

private def cyclicShiftA4_pentMateFS48 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (headAct20 (assocCounit (S ⊗ R) R' S' : assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S' ≅ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))) (assoc S R (R' ⊗ S') ≫ assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))

private theorem cyclicShiftA4_pentMateFM22 (R R' S S' : B) : cyclicShiftA4_pentMateFS42 R R' S S' ≪≫ cyclicShiftA4_pentMateFS11 R R' S S' = cyclicShiftA4_pentMateFS47 R R' S S' ≪≫ cyclicShiftA4_pentMateFS48 R R' S S' :=
  headAct_wl_pair _ (headAct20_nat _ _)

private def cyclicShiftA4_pentMateFS49 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc S (R ⊗ R') S') (whiskerLeftIso ((𝟙 S ⊗ₘ assoc R R' S')) (headAct20 (whiskerLeftEquivCounit S (assocCounit R R' S') : (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ assoc R R' S') ≅ 𝟙 (S ⊗ (R ⊗ (R' ⊗ S')))) (assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))))))

private def cyclicShiftA4_pentMateFS50 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (headAct32 (pentagonator S R R' S' : (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≅ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S')) (assocInv S R (R' ⊗ S') ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))

private theorem cyclicShiftA4_pentMateFM23 (R R' S S' : B) : cyclicShiftA4_pentMateFS44 R R' S S' ≪≫ cyclicShiftA4_pentMateFS47 R R' S S' = cyclicShiftA4_pentMateFS49 R R' S S' ≪≫ cyclicShiftA4_pentMateFS50 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct32_nat _ _))

private theorem cyclicShiftA4_pentMateFM24 (R R' S S' : B) : cyclicShiftA4_pentMateFS46 R R' S S' ≪≫ cyclicShiftA4_pentMateFS49 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_zigzag_unit_counit (whiskerLeftEquivUnit S (assocUnit R R' S')) (whiskerLeftEquivCounit S (assocCounit R R' S')) (whiskerLeftEquiv_assocUnit_assocCounit_left S R R' S') _))))

private def cyclicShiftA4_pentMateFC4 (R R' S S' : B) :=
  cyclicShiftA4_pentMateFS1 R R' S S' ≪≫ cyclicShiftA4_pentMateFS21 R R' S S' ≪≫ cyclicShiftA4_pentMateFS31 R R' S S' ≪≫ cyclicShiftA4_pentMateFS50 R R' S S' ≪≫ cyclicShiftA4_pentMateFS48 R R' S S' ≪≫ cyclicShiftA4_pentMateFS12 R R' S S' ≪≫ Iso.refl _

private theorem cyclicShiftA4_pentMateFE25 (R R' S S' : B) : cyclicShiftA4_pentMateFC3 R R' S S' = cyclicShiftA4_pentMateFC4 R R' S S' := by
  unfold cyclicShiftA4_pentMateFC3
  rw [headAct_trans_pair (cyclicShiftA4_pentMateFM22 R R' S S')]
  rw [headAct_trans_pair (cyclicShiftA4_pentMateFM23 R R' S S')]
  rw [headAct_trans_pair_refl (cyclicShiftA4_pentMateFM24 R R' S S')]
  rfl

private theorem cyclicShiftA4_pentMateFM26 (R R' S S' : B) : cyclicShiftA4_pentMateFS31 R R' S S' ≪≫ cyclicShiftA4_pentMateFS50 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct32_cancel' _ _))

private def cyclicShiftA4_pentMateFC5 (R R' S S' : B) :=
  cyclicShiftA4_pentMateFS1 R R' S S' ≪≫ cyclicShiftA4_pentMateFS21 R R' S S' ≪≫ cyclicShiftA4_pentMateFS48 R R' S S' ≪≫ cyclicShiftA4_pentMateFS12 R R' S S' ≪≫ Iso.refl _

private theorem cyclicShiftA4_pentMateFE27 (R R' S S' : B) : cyclicShiftA4_pentMateFC4 R R' S S' = cyclicShiftA4_pentMateFC5 R R' S S' := by
  unfold cyclicShiftA4_pentMateFC4
  rw [headAct_trans_pair_refl (cyclicShiftA4_pentMateFM26 R R' S S')]
  rfl

private def cyclicShiftA4_pentMateFS51 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (headAct20 (assocCounit (S ⊗ R) R' S' : assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S' ≅ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))) (𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))

private def cyclicShiftA4_pentMateFS52 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (headAct02 (assocUnit S R (R' ⊗ S') : 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')) ≅ assoc S R (R' ⊗ S') ≫ assocInv S R (R' ⊗ S')) (𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))

private theorem cyclicShiftA4_pentMateFM28 (R R' S S' : B) : cyclicShiftA4_pentMateFS21 R R' S S' ≪≫ cyclicShiftA4_pentMateFS48 R R' S S' = cyclicShiftA4_pentMateFS51 R R' S S' ≪≫ cyclicShiftA4_pentMateFS52 R R' S S' :=
  headAct_wl_pair _ ((headAct20_nat _ _).symm)

private theorem cyclicShiftA4_pentMateFM29 (R R' S S' : B) : cyclicShiftA4_pentMateFS1 R R' S S' ≪≫ cyclicShiftA4_pentMateFS51 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct20_cancel' _ _)

private def cyclicShiftA4_pentMateFC6 (R R' S S' : B) :=
  cyclicShiftA4_pentMateFS52 R R' S S' ≪≫ cyclicShiftA4_pentMateFS12 R R' S S' ≪≫ Iso.refl _

private theorem cyclicShiftA4_pentMateFE30 (R R' S S' : B) : cyclicShiftA4_pentMateFC5 R R' S S' = cyclicShiftA4_pentMateFC6 R R' S S' := by
  unfold cyclicShiftA4_pentMateFC5
  rw [headAct_trans_pair (cyclicShiftA4_pentMateFM28 R R' S S')]
  rw [headAct_trans_pair_refl (cyclicShiftA4_pentMateFM29 R R' S S')]
  rfl

private theorem cyclicShiftA4_pentMateFM31 (R R' S S' : B) : cyclicShiftA4_pentMateFS52 R R' S S' ≪≫ cyclicShiftA4_pentMateFS12 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct02_cancel _ _)

private def cyclicShiftA4_pentMateFC7 (R R' S S' : B) :=
  Iso.refl ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))

private theorem cyclicShiftA4_pentMateFE32 (R R' S S' : B) : cyclicShiftA4_pentMateFC6 R R' S S' = cyclicShiftA4_pentMateFC7 R R' S S' := by
  unfold cyclicShiftA4_pentMateFC6
  rw [headAct_trans_pair_refl (cyclicShiftA4_pentMateFM31 R R' S S')]
  rfl

private theorem cyclicShiftA4_pentMate_final (R R' S S' : B) : cyclicShiftA4_pentMateFC1 R R' S S' = cyclicShiftA4_pentMateFC7 R R' S S' := by
  rw [cyclicShiftA4_pentMateFE16 R R' S S', cyclicShiftA4_pentMateFE21 R R' S S', cyclicShiftA4_pentMateFE25 R R' S S', cyclicShiftA4_pentMateFE27 R R' S S', cyclicShiftA4_pentMateFE30 R R' S S', cyclicShiftA4_pentMateFE32 R R' S S']

private def cyclicShiftA4_pentMateGS1 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (headAct02 ((assocCounit (S ⊗ R) R' S').symm : 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')) ≅ assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S') (𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))

private def cyclicShiftA4_pentMateGS2 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (headAct02 (whiskerRightEquivUnit (assocUnit S R R') S' : 𝟙 (((S ⊗ R) ⊗ R') ⊗ S') ≅ (assoc S R R' ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S')) (assoc (S ⊗ R) R' S' ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))

private def cyclicShiftA4_pentMateGS3 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (headAct02 (assocUnit S (R ⊗ R') S' : 𝟙 ((S ⊗ (R ⊗ R')) ⊗ S') ≅ assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S') ((assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))))

private def cyclicShiftA4_pentMateGS4 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc S (R ⊗ R') S') (headAct02 (whiskerLeftEquivUnit S (assocUnit R R' S') : 𝟙 (S ⊗ ((R ⊗ R') ⊗ S')) ≅ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) (assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))))

private def cyclicShiftA4_pentMateGS5 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (headAct32 (pentagonator S R R' S' : (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≅ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S')) ((𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))

private def cyclicShiftA4_pentMateGS6 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (headAct20 (assocCounit (S ⊗ R) R' S' : assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S' ≅ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))

private def cyclicShiftA4_pentMateGS7 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (headAct02 ((assocCounit (S ⊗ R) R' S').symm : 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')) ≅ assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))

private def cyclicShiftA4_pentMateGS8 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (headAct23 ((pentagonator S R R' S').symm : assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≅ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S')) ((𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))

private def cyclicShiftA4_pentMateGS9 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc S (R ⊗ R') S') (headAct20 ((whiskerLeftEquivUnit S (assocUnit R R' S')).symm : (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≅ 𝟙 (S ⊗ ((R ⊗ R') ⊗ S'))) (assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))))

private def cyclicShiftA4_pentMateGS10 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (whiskerLeftIso ((assoc S R R' ⊗ₘ 𝟙 S')) (headAct20 ((assocUnit S (R ⊗ R') S').symm : assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S' ≅ 𝟙 ((S ⊗ (R ⊗ R')) ⊗ S')) ((assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))))

private def cyclicShiftA4_pentMateGS11 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerLeftIso (assocInv (S ⊗ R) R' S') (headAct20 ((whiskerRightEquivUnit (assocUnit S R R') S').symm : (assoc S R R' ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≅ 𝟙 (((S ⊗ R) ⊗ R') ⊗ S')) (assoc (S ⊗ R) R' S' ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))))

private def cyclicShiftA4_pentMateGS12 (R R' S S' : B) :=
  whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (headAct20 (assocCounit (S ⊗ R) R' S' : assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S' ≅ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))) (𝟙 ((S ⊗ R) ⊗ (R' ⊗ S'))))

private def cyclicShiftA4_pentMateGC1 (R R' S S' : B) :=
  cyclicShiftA4_pentMateGS1 R R' S S' ≪≫ cyclicShiftA4_pentMateGS2 R R' S S' ≪≫ cyclicShiftA4_pentMateGS3 R R' S S' ≪≫ cyclicShiftA4_pentMateGS4 R R' S S' ≪≫ cyclicShiftA4_pentMateGS5 R R' S S' ≪≫ cyclicShiftA4_pentMateGS6 R R' S S' ≪≫ cyclicShiftA4_pentMateGS7 R R' S S' ≪≫ cyclicShiftA4_pentMateGS8 R R' S S' ≪≫ cyclicShiftA4_pentMateGS9 R R' S S' ≪≫ cyclicShiftA4_pentMateGS10 R R' S S' ≪≫ cyclicShiftA4_pentMateGS11 R R' S S' ≪≫ cyclicShiftA4_pentMateGS12 R R' S S' ≪≫ Iso.refl _

private theorem cyclicShiftA4_pentMateGM1 (R R' S S' : B) : cyclicShiftA4_pentMateGS6 R R' S S' ≪≫ cyclicShiftA4_pentMateGS7 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct20_cancel _ _)

private theorem cyclicShiftA4_pentMateGM2 (R R' S S' : B) : cyclicShiftA4_pentMateGS5 R R' S S' ≪≫ cyclicShiftA4_pentMateGS8 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct32_cancel _ _))

private theorem cyclicShiftA4_pentMateGM3 (R R' S S' : B) : cyclicShiftA4_pentMateGS4 R R' S S' ≪≫ cyclicShiftA4_pentMateGS9 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct02_cancel _ _))))

private theorem cyclicShiftA4_pentMateGM4 (R R' S S' : B) : cyclicShiftA4_pentMateGS3 R R' S S' ≪≫ cyclicShiftA4_pentMateGS10 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct02_cancel _ _)))

private theorem cyclicShiftA4_pentMateGM5 (R R' S S' : B) : cyclicShiftA4_pentMateGS2 R R' S S' ≪≫ cyclicShiftA4_pentMateGS11 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct02_cancel _ _))

private theorem cyclicShiftA4_pentMateGM6 (R R' S S' : B) : cyclicShiftA4_pentMateGS1 R R' S S' ≪≫ cyclicShiftA4_pentMateGS12 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct20_cancel' _ _)

private def cyclicShiftA4_pentMateGC2 (R R' S S' : B) :=
  Iso.refl ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ 𝟙 ((S ⊗ R) ⊗ (R' ⊗ S')))

private theorem cyclicShiftA4_pentMateGE7 (R R' S S' : B) : cyclicShiftA4_pentMateGC1 R R' S S' = cyclicShiftA4_pentMateGC2 R R' S S' := by
  unfold cyclicShiftA4_pentMateGC1
  rw [headAct_trans_pair_refl (cyclicShiftA4_pentMateGM1 R R' S S')]
  rw [headAct_trans_pair_refl (cyclicShiftA4_pentMateGM2 R R' S S')]
  rw [headAct_trans_pair_refl (cyclicShiftA4_pentMateGM3 R R' S S')]
  rw [headAct_trans_pair_refl (cyclicShiftA4_pentMateGM4 R R' S S')]
  rw [headAct_trans_pair_refl (cyclicShiftA4_pentMateGM5 R R' S S')]
  rw [headAct_trans_pair_refl (cyclicShiftA4_pentMateGM6 R R' S S')]
  rfl

private theorem cyclicShiftA4_pentMate_inverse (R R' S S' : B) : cyclicShiftA4_pentMateGC1 R R' S S' = cyclicShiftA4_pentMateGC2 R R' S S' := by
  rw [cyclicShiftA4_pentMateGE7 R R' S S']

private def cyclicShiftA4_pentMateGI (R R' S S' : B) :=
  cyclicShiftA4_pentMateFS1 R R' S S' ≪≫ cyclicShiftA4_pentMateFS2 R R' S S' ≪≫ cyclicShiftA4_pentMateFS3 R R' S S' ≪≫ cyclicShiftA4_pentMateFS4 R R' S S' ≪≫ cyclicShiftA4_pentMateFS5 R R' S S' ≪≫ cyclicShiftA4_pentMateFS6 R R' S S' ≪≫ Iso.refl _

private def cyclicShiftA4_pentMateLC (R R' S S' : B) :=
  cyclicShiftA4_pentMateFS7 R R' S S' ≪≫ cyclicShiftA4_pentMateFS8 R R' S S' ≪≫ cyclicShiftA4_pentMateFS9 R R' S S' ≪≫ cyclicShiftA4_pentMateFS10 R R' S S' ≪≫ cyclicShiftA4_pentMateFS11 R R' S S' ≪≫ cyclicShiftA4_pentMateFS12 R R' S S' ≪≫ Iso.refl _

private def cyclicShiftA4_pentMateRC (R R' S S' : B) :=
  cyclicShiftA4_pentMateGS7 R R' S S' ≪≫ cyclicShiftA4_pentMateGS8 R R' S S' ≪≫ cyclicShiftA4_pentMateGS9 R R' S S' ≪≫ cyclicShiftA4_pentMateGS10 R R' S S' ≪≫ cyclicShiftA4_pentMateGS11 R R' S S' ≪≫ cyclicShiftA4_pentMateGS12 R R' S S' ≪≫ Iso.refl _

private theorem cyclicShiftA4_pentMate_chain (R R' S S' : B) : cyclicShiftA4_pentMateLC R R' S S' = cyclicShiftA4_pentMateRC R R' S S' := by
  have h3 := cyclicShiftA4_pentMate_final R R' S S'
  have h4 := cyclicShiftA4_pentMate_inverse R R' S S'
  have e3 : cyclicShiftA4_pentMateFC1 R R' S S' = cyclicShiftA4_pentMateGI R R' S S' ≪≫ cyclicShiftA4_pentMateLC R R' S S' := by
    unfold cyclicShiftA4_pentMateFC1 cyclicShiftA4_pentMateGI cyclicShiftA4_pentMateLC
    simp only [Iso.trans_assoc, Iso.refl_trans]
  have e4 : cyclicShiftA4_pentMateGC1 R R' S S' = cyclicShiftA4_pentMateGI R R' S S' ≪≫ cyclicShiftA4_pentMateRC R R' S S' := by
    unfold cyclicShiftA4_pentMateGC1 cyclicShiftA4_pentMateGI cyclicShiftA4_pentMateRC
    simp only [Iso.trans_assoc, Iso.refl_trans]
    rfl
  rw [e3] at h3
  rw [e4] at h4
  have h := h3.trans ((show cyclicShiftA4_pentMateFC7 R R' S S' = cyclicShiftA4_pentMateGC2 R R' S S' from rfl).trans h4.symm)
  have h' := congrArg (fun t => (cyclicShiftA4_pentMateGI R R' S S').symm ≪≫ t) h
  simpa only [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans] using h'

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem cyclicShiftA4_pentMate_left (R R' S S' : B) :
    𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S') ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S') ◁ ((assocUnit S R (R' ⊗ S')).hom) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S')) ◁ ((pentagonator S R R' S').inv ▷ (assocInv S R (R' ⊗ S'))) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S') ◁ ((whiskerRightEquivCounit (assocCounit S R R') S').hom ▷ (assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S'))) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ◁ ((assocCounit S (R ⊗ R') S').hom ▷ ((𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S'))) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) ◁ ((whiskerLeftEquivCounit S (assocCounit R R' S')).hom ▷ (assocInv S R (R' ⊗ S'))) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) ◁ ((assocUnit S R (R' ⊗ S')).inv) ⊗≫
            𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) =
    (𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S') ⊗≫ (cyclicShiftA4_pentMateLC R R' S S').hom ⊗≫ 𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')))) := by
  unfold cyclicShiftA4_pentMateLC cyclicShiftA4_pentMateFS7 cyclicShiftA4_pentMateFS8 cyclicShiftA4_pentMateFS9 cyclicShiftA4_pentMateFS10 cyclicShiftA4_pentMateFS11 cyclicShiftA4_pentMateFS12
  simp only [headAct02, headAct20, headAct23, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem cyclicShiftA4_pentMate_right (R R' S S' : B) :
    𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S') ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) ◁ ((assocCounit (S ⊗ R) R' S').inv ▷ (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S')) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S') ◁ ((pentagonator S R R' S').inv ▷ ((𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S')) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S') ◁ ((whiskerLeftEquivUnit S (assocUnit R R' S')).inv ▷ (assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S')) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ (assoc S R R' ⊗ₘ 𝟙 S')) ◁ ((assocUnit S (R ⊗ R') S').inv ▷ ((assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S')) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S') ◁ ((whiskerRightEquivUnit (assocUnit S R R') S').inv ▷ (assoc (S ⊗ R) R' S')) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) ◁ ((assocCounit (S ⊗ R) R' S').hom) ⊗≫
            𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) =
    (𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S') ⊗≫ (cyclicShiftA4_pentMateRC R R' S S').hom ⊗≫ 𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')))) := by
  unfold cyclicShiftA4_pentMateRC cyclicShiftA4_pentMateGS7 cyclicShiftA4_pentMateGS8 cyclicShiftA4_pentMateGS9 cyclicShiftA4_pentMateGS10 cyclicShiftA4_pentMateGS11 cyclicShiftA4_pentMateGS12
  simp only [headAct02, headAct20, headAct23, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

set_option maxHeartbeats 1000000 in
/-- **L1 — the mate of `π⁻¹_{S,R,R',S'}` computed two ways** (STATEMENT FROZEN; LOAN). On the letters `(b_{R,S} ⊗ 𝟙) · a_{S,R,R'⊗S'} · (S ⊗ a•_{R,R',S'}) · a•_{S,R⊗R',S'} · (a•_{S,R,R'} ⊗ S') · a_{S⊗R,R',S'}` (the first letter is context), both sides remove the last five letters. LEFT: the unit pair of `a_{S,R,R'⊗S'}` inserted at the right end, `π⁻¹` on `a_{S⊗R,R',S'} · a_{S,R,R'⊗S'}`, the three counits of `a_{S,R,R'} ⊗ S'`, `a_{S,R⊗R',S'}`, `S ⊗ a_{R,R',S'}` against the three letters on their left, the unit inverse on `a_{S,R,R'⊗S'} · a•_{S,R,R'⊗S'}`. RIGHT: the counit pair of `a_{S⊗R,R',S'}` inserted at the left end, `π⁻¹` on the inserted `a_{S⊗R,R',S'}` and the word's `a_{S,R,R'⊗S'}`, the three unit inverses of `S ⊗ a_{R,R',S'}`, `a_{S,R⊗R',S'}`, `a_{S,R,R'} ⊗ S'` against the three letters on their right, the counit on the inserted `a•_{S⊗R,R',S'}` and the word's `a_{S⊗R,R',S'}`. Proof: both are the full mate of `π⁻¹` under the five adjoint equivalences; move the three counits of the left side to unit inverses by the triangle identities (`assocUnit_assocCounit_left/right`, their `whiskerLeftEquiv`/`whiskerRightEquiv` forms, `zigzag_inv_of_left_triangle`), each time exchanging the cell with `π⁻¹`; the two inserted pairs then cancel by two more zigzags. -/
theorem cyclicShiftA4_pentMate (R R' S S' : B) :
    𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S') ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S') ◁ ((assocUnit S R (R' ⊗ S')).hom) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S')) ◁ ((pentagonator S R R' S').inv ▷ (assocInv S R (R' ⊗ S'))) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S') ◁ ((whiskerRightEquivCounit (assocCounit S R R') S').hom ▷ (assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S'))) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ◁ ((assocCounit S (R ⊗ R') S').hom ▷ ((𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S'))) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) ◁ ((whiskerLeftEquivCounit S (assocCounit R R' S')).hom ▷ (assocInv S R (R' ⊗ S'))) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) ◁ ((assocUnit S R (R' ⊗ S')).inv) ⊗≫
            𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) =
    𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S') ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) ◁ ((assocCounit (S ⊗ R) R' S').inv ▷ (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S')) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S') ◁ ((pentagonator S R R' S').inv ▷ ((𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S')) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S') ◁ ((whiskerLeftEquivUnit S (assocUnit R R' S')).inv ▷ (assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S')) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ (assoc S R R' ⊗ₘ 𝟙 S')) ◁ ((assocUnit S (R ⊗ R') S').inv ▷ ((assocInv S R R' ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S')) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S') ◁ ((whiskerRightEquivUnit (assocUnit S R R') S').inv ▷ (assoc (S ⊗ R) R' S')) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) ◁ ((assocCounit (S ⊗ R) R' S').hom) ⊗≫
            𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) := by
  rw [cyclicShiftA4_pentMate_left R R' S S', cyclicShiftA4_pentMate_right R R' S S', cyclicShiftA4_pentMate_chain R R' S S']

end BraidedMonoidalBicategory
end Cattrace
