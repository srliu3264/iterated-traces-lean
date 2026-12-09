import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5jc0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5jcar

/-!
# Region 6f₅jc (junction JC): Steps 3, 4, 5 and the frames of Step 8 against the first three slides of route LAST (STATEMENT STUB)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (statement G1 hand CS, 2026-12-02; `REMAINING_20261202.md` §4d). The two chains are
defined in Region6f₅jc₀ between `cyclicShiftBHW₂` and `cyclicShiftBJCWord`.

Cells. Path (57): `cyclicShiftBHStep₃` (six frame cells, then `(braidInterchange S R R' S').symm`), `cyclicShiftBHStep₄` (four, then
`braidInterchange R S' S R'`), `cyclicShiftBHStep₅` (eleven, then `tensorRightIso₆₆ (breenFramedIsoMirror R S R') S'`), `cyclicShiftBJEightFr`
(eight), `strandSlideWhiskerRight R S R' S'` (seven: `tensorRightIso₆₆ (breenFramedIsoMirror R S R').symm S'` second, `braidInterchange S R R' S'`
fifth), `strandSlideAssocInv R S R' S'` (eleven), `strandSlideWhiskerLeft R S S' R'` (seven: `(braidInterchange R S' S R').symm` third,
`tensorLeftIso₆₆ S (breenFramedIsoMirror R S' R').symm` sixth). Frame side (9): `cyclicShiftBJCFrame`.

Proof in words. (1) The eighth cell of `cyclicShiftBJEightFr`, `(assocInvNat (𝟙 R) (braid S R') (𝟙 S')).symm`, is the inverse of the first cell
of the first slide; its other seven cells act on the letters in front of `a•_{R,S⊗R',S'}` and commute with the Yang–Baxter cell of Step 5
(interchange); then `tensorRightIso₆₆ (breenFramedIsoMirror R S R') S'` meets its inverse (`tensorRightIso₆₆_symm`, BrickTransportR3). (2) Named
inverse pairs across the junction: Step 5's `(pentRev R S R' S').symm` and `pentVar₂ S R R' S'` against the first and the fifth cell of
`strandSlideAssocInv R S R' S'`; Step 3's `pentRev S R' S' R` against its last cell. (3) The far move of Step 3 against the fifth cell of the
first slide, the far move of Step 4 against the third cell of the third slide: bring each pair together through the frame cells between them
(interchanges where the frames act on other letters; `assocNat`/`assocInvNat` with `tensorIdLeft/Right` at the far move's two letters, the
`a•`-squares as mates of the `a`-squares: `assocInvNat_eq_counit_counitInv_assocNat`, `assocNat_inv_unitInv_eq_assocInvNat`). (4) Left over: on
`S'×S` the first four frame cells of Step 8, on `R×S` the first two cells of Step 4 (they are the first six cells of `cyclicShiftBJCFrame`);
on `R×R'` the slide's `pentVar₁ S R' R S'` with its unit and counit against `cyclicShiftFrameA` (`pentVar₃ S R' R S'` inverted — mates); the
Yang–Baxter cell `tensorLeftIso₆₆ S (breenFramedIsoMirror R S' R').symm` and `assocInvNat (𝟙 S) (braid S' R') (𝟙 R)` are the last two cells on
both sides. No coherence theorem is used; chain engines as for JT-1–3 (`BRIEF_JT_20261202.md`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Junction JC.** -/
theorem bJunctionC (R R' S S' : B) : cyclicShiftBJCPath R R' S S' = cyclicShiftBJCFrame R R' S S' := by
  have hl := jcRed_path_bridge R R' S S'
  have hr := jcRed_frame_bridge R R' S S'
  rw [jcRed_chain_eq R R' S S'] at hl
  exact hl.trans hr.symm

end BraidedMonoidalBicategory
end Cattrace
