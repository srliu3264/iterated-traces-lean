import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1a
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxterMirror

/-!
# Region 6f₁c: the canonical reduction of `Word₅` (M's fully opened `P ⊙ g'`) to the minimal word

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.B, §7.5.B''). `cyclicShiftOpenWord₅ R R' S S'` is
the braid word `σ₃ σ₂ σ₁ σ₂ σ₁ σ₃ σ₂` on `R S' S R'` (d1 = S×R', d2 = S'×R', d3 = R×R', d4 = R×S', d5 = R'×S', d6 = R×S, d7 = R'×S); it reduces to
`cyclicShiftMinWord` (`σ₁ σ₂ σ₃`) by six moves, each a library cell passed through the frame (the twin of Region6f1b):

* s1 `cyclicShiftReduce₅Step1`: frame D (`pentagonator R' R S' S` inverted, two unit cells), then `(breenFramedIsoMirror R S' R').symm` on (d2, d3, d4) under `− ⊗ S`;
* s2 `…Step2`: the kill of `{S', R'}` by `syllepsis S' R'` through `(− ⊗ R) ⊗ S` (the two crossings are adjacent);
* s3 `…Step3`: frame E (`pentagonator S' R' R S` inverted, a counit), `assocNat (𝟙 S') (braid R R') (𝟙 S)`, a unit pair, then `breenFramedIsoMirror R R' S` under `S' ⊗ −`;
* s4 `…Step4`: `assocNat` at the two crossings (with `tensorIdLeft`/`tensorIdRight`), frame F (`pentRev R S' R' S`, a unit), then `(braidInterchange R S S' R').symm`;
* s5 `…Step5`: `pentagonator S' R R' S`, `assocCounit`, `assocNat`, then the kill of `{S, R'}` by `syllepsis S R'` through `S' ⊗ (R ⊗ −)`;
* s6 `…Step6`: the final frame (`pentRev S' S R' R`, `assocCounit (S'⊗S) R' R`);
* `cyclicShiftReduce₅ := Step1 ≪≫ … ≪≫ Step6 : cyclicShiftOpenWord₅ ≅ cyclicShiftMinWord` — the frozen canonical reduction (§7.5.C).

The intermediate words `cyclicShiftWord₅₁ … cyclicShiftWord₅₅` are abbrevs; every step is a definition; the last glue names the minimal word explicitly.
Mirror (BB): as Region6f1b.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- Frame D: `a_{W,S',S} ⊙ a_{R',R,V} ⊙ (R' ⊗ a•_{R,S',S}) ⊙ a•_{R',Z,S} ≅ a_{R',R,S'} ⊗ S` (the pentagonator inverted, two unit cells). -/
def cyclicShiftFrameD (R R' S S' : B) :
    assoc (R' ⊗ R) S' S ≫ assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≅ assoc R' R S' ⊗ₘ 𝟙 S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentagonator R' R S' S).symm ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S) ≪⊗≫
    whiskerLeftIso ((assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S)
      (whiskerRightIso (whiskerLeftEquivCounit R' (assocUnit R S' S).symm) (assocInv R' (R ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc R' R S' ⊗ₘ 𝟙 S) (assocUnit R' (R ⊗ S') S).symm ≪⊗≫
    Iso.refl _

/-- Word₅ after s1. -/
abbrev cyclicShiftWord₅₁ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R R') ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R

/-- s1: frame D, then `(breenFramedIsoMirror R S' R').symm` on (d2, d3, d4) under `− ⊗ S`. -/
def cyclicShiftReduce₅Step1 (R R' S S' : B) : cyclicShiftOpenWord₅ R R' S S' ≅ cyclicShiftWord₅₁ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftFrameD R R' S S') (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)
      (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirror R S' R').symm S) (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- Word₅ after s2: the pair {S', R'} killed. -/
abbrev cyclicShiftWord₅₂ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R R') ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R

/-- s2: the kill of `{S', R'}` by `syllepsis S' R'` through `(− ⊗ R) ⊗ S` (the two crossings are adjacent). -/
def cyclicShiftReduce₅Step2 (R R' S S' : B) : cyclicShiftWord₅₁ R R' S S' ≅ cyclicShiftWord₅₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R R') ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S))
      (whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis S' R') R) S) (assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- Frame E: `(a•_{S',R',R} ⊗ S) ⊙ a_{S'⊗R',R,S} ⊙ a_{S',R',R⊗S} ≅ a_{S',R'⊗R,S} ⊙ (S' ⊗ a_{R',R,S})` (pentagonator inverted, a counit). -/
def cyclicShiftFrameE (R R' S S' : B) :
    (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≅ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv S' R' R ⊗ₘ 𝟙 S)) (pentagonator S' R' R S).symm ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocCounit S' R' R) S) (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S)) ≪⊗≫
    Iso.refl _

/-- Word₅ after s3. -/
abbrev cyclicShiftWord₅₃ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R

/-- s3: frame E, `assocNat (𝟙 S') (braid R R') (𝟙 S)`, the unit pair `(S' ⊗ a_{R,R',S}) ⊙ (S' ⊗ a•_{R,R',S})`, then
`breenFramedIsoMirror R R' S` (σ₁σ₂σ₁ → σ₂σ₁σ₂ on (R, R', S)) under `S' ⊗ −`. -/
def cyclicShiftReduce₅Step3 (R R' S S' : B) : cyclicShiftWord₅₂ R R' S S' ≅ cyclicShiftWord₅₃ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftFrameE R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S))
      (whiskerRightIso (assocNat (𝟙 S') (braid R R') (𝟙 S)) ((𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S)
      (whiskerRightIso (whiskerLeftEquivCounit S' (assocUnit R R' S).symm).symm
        ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S))
      (whiskerRightIso (tensorLeftIso₆₆ S' (breenFramedIsoMirror R R' S)) (assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- Frame F: `a_{R,S',R'⊗S} ⊙ (R ⊗ a•_{S',R',S}) ⊙ a•_{R,S'⊗R',S} ⊙ (a•_{R,S',R'} ⊗ S) ≅ a•_{Z,R',S}` (pentRev R S' R' S, a unit). -/
def cyclicShiftFrameF (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≅ assocInv (R ⊗ S') R' S :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc R S' (R' ⊗ S)) (pentRev R S' R' S) ≪⊗≫
    whiskerRightIso (assocUnit R S' (R' ⊗ S)).symm (assocInv (R ⊗ S') R' S) ≪⊗≫ Iso.refl _

/-- Word₅ after s4. -/
abbrev cyclicShiftWord₅₄ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R') ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R

/-- s4: `assocNat (𝟙 R) (𝟙 S') (braid S R')` (with `tensorIdLeft`), frame F, `assocInvNat (braid R S') (𝟙 R') (𝟙 S)` (with `tensorIdRight`),
then `(braidInterchange R S S' R').symm`. -/
def cyclicShiftReduce₅Step4 (R R' S S' : B) : cyclicShiftWord₅₃ R R' S S' ≅ cyclicShiftWord₅₄ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 R) (𝟙 S') (braid S R')).symm ≪≫ whiskerRightIso (tensorIdLeft R S' (braid S R')) (assoc R S' (R' ⊗ S)))
      ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (𝟙 (R ⊗ S') ⊗ₘ braid S R') (whiskerRightIso (cyclicShiftFrameF R R' S S') (((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (𝟙 (R ⊗ S') ⊗ₘ braid S R')
      (whiskerRightIso ((assocInvNat (braid R S') (𝟙 R') (𝟙 S)).symm ≪≫ whiskerRightIso (tensorIdRight (braid R S') R' S) (assocInv (S' ⊗ R) R' S))
        ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (braidInterchange R S S' R').symm (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

/-- Word₅ after s5: the pair {S, R'} killed. -/
abbrev cyclicShiftWord₅₅ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R

/-- s5: the pentagon frame (`pentagonator S' R R' S`, `assocCounit`), `assocNat (𝟙 S') (𝟙 R) (braid S R')` (with `tensorIdLeft`),
then the kill of `{S, R'}` by `syllepsis S R'` through `S' ⊗ (R ⊗ −)`. -/
def cyclicShiftReduce₅Step5 (R R' S S' : B) : cyclicShiftWord₅₄ R R' S S' ≅ cyclicShiftWord₅₅ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R') ≫ assocInv (S' ⊗ R) R' S)
      (whiskerRightIso (pentagonator S' R R' S) ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R'))
      (whiskerRightIso (assocCounit (S' ⊗ R) R' S) (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')))
      (whiskerRightIso (whiskerRightIso (tensorIdLeft S' R (braid S R')).symm (assoc S' R (R' ⊗ S)) ≪≫ assocNat (𝟙 S') (𝟙 R) (braid S R'))
        ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R'))
      (whiskerRightIso (whiskerLeftEquivCounit S' (whiskerLeftEquivCounit R (syllepsis S R'))) ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- s6: the final frame — `(S' ⊗ a•_{S,R',R}) ⊙ a•_{S',Q,R} ⊙ (a•_{S',S,R'} ⊗ R) ⊙ a_{V,R',R} ≅ a•_{S',S,W}` (pentRev S' S R' R, assocCounit). -/
def cyclicShiftReduce₅Step6 (R R' S S' : B) : cyclicShiftWord₅₅ R R' S S' ≅ cyclicShiftMinWord R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (pentRev S' S R' R) (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) (assocCounit (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))

/-- The canonical reduction of `Word₅` to the minimal word: s1 … s6. -/
def cyclicShiftReduce₅ (R R' S S' : B) : cyclicShiftOpenWord₅ R R' S S' ≅ cyclicShiftMinWord R R' S S' :=
  cyclicShiftReduce₅Step1 R R' S S' ≪≫ cyclicShiftReduce₅Step2 R R' S S' ≪≫ cyclicShiftReduce₅Step3 R R' S S' ≪≫
    cyclicShiftReduce₅Step4 R R' S S' ≪≫ cyclicShiftReduce₅Step5 R R' S S' ≪≫ cyclicShiftReduce₅Step6 R R' S S'

end BraidedMonoidalBicategory
end Cattrace
