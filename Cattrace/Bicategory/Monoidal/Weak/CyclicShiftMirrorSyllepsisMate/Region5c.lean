import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region5a

/-!
# Region 5c of the MIRROR mate identity: the two openings of each side agree up to the dressings (β₁ᵐ, β₂ᵐ)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (the mate identity `cyclicShiftMirrorBraid_swap_eq_vmate`,
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate`; G1 hand BB, 2026-11-17): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5c` (md5 7dda1eda) through the Region-5a dictionary
(`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region5a`, section DICTIONARY; generator
`lean/.sandbox/G1/direct_plans/BB/cs/gen_region5c_mirror.py`). Vocabulary from the mirror `Region5a`: `f'ᵐ = b_{Qᵐ,Zᵐ}`, `g'ᵐ = b_{Vᵐ,Wᵐ}`,
`Pᵐ = cyclicShiftMirror R R' S S'`, `P'ᵐ = cyclicShiftMirror S S' R R'`; the fully opened words `cyclicShiftMirrorOpenWord₀/₀Θ` of `f'ᵐ ⊙ P'ᵐ` and
`cyclicShiftMirrorOpenWord₅/₅Θ` of `Pᵐ ⊙ g'ᵐ`; Mᵐ's openings `cyclicShiftMirrorOpen₀`, `cyclicShiftMirrorOpen₅` (F's `OpenL`, G's `OpenNested`
for `P'ᵐ`, `OpenAssoc` for `Pᵐ`), Θ'ᵐ's openings `cyclicShiftMirrorOpen₀Θ`, `cyclicShiftMirrorOpen₅Θ` (F's `OpenR`, G's `OpenAssoc`/`OpenNested`);
the dressings `cyclicShiftMirrorDressing₀/₅` (`(blockBraidDressing …).symm` in the frame).

* (β₁ᵐ) `cyclicShiftMirrorOpen₀_dressing`: `O₀ᵐ ≪≫ D₀ᵐ = O₀Θᵐ`. Inputs: node F at `(R', S, S', R)`, `blockBraiding_openLeft_eq_openRight R' S S' R`
  (`OpenR ≪≫ Dressing = OpenL`, used as `OpenL.hom ≫ Dressing.inv = OpenR.hom`), and node G at `(S', R, R', S)`,
  `strandBlock_openNested_eq_openAssoc S' R R' S`. `O₀ᵐ` opens `f'ᵐ` on the first factor and `P'ᵐ` on the second; `D₀ᵐ` acts on the first
  factor again, so one interchange (`whisker_exchange`, arguments pinned) brings `D₀ᵐ` next to the opening of `f'ᵐ`, where F closes it;
  G identifies the two openings of `P'ᵐ`.
* (β₂ᵐ) `cyclicShiftMirrorOpen₅_dressing`: `O₅ᵐ ≪≫ D₅ᵐ = O₅Θᵐ`. Inputs: node F at `(S, S', R, R')` and node G at `(R', S, S', R)`. `g'ᵐ` is
  opened on the second factor and `D₅ᵐ` acts on the second factor too: no interchange, `whiskerLeft_comp` and F close it; G identifies the
  two openings of `Pᵐ`.

What is NOT a transcription of CR's text: the F identities are used inverted (`hF : OpenL.hom ≫ Dressing.inv = OpenR.hom`, by `Iso.comp_inv_eq`),
and `Iso.symm_hom` joins the simp set so that the dressing's `.symm` becomes `.inv`; the interchange stays in (β₁ᵐ), since the factor on
which the dressing acts is unchanged by the mirror. No axiom beyond the shuffle bricks F and G; the glue is `bicategory`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- (β₁ᵐ) The two full openings of `f'ᵐ ⊙ P'ᵐ` agree up to the dressing of `f'ᵐ`: `cyclicShiftMirrorOpen₀ ≪≫ cyclicShiftMirrorDressing₀ =
cyclicShiftMirrorOpen₀Θ`. Node F at `(R', S, S', R)` (`blockBraiding_openLeft_eq_openRight R' S S' R`, read in hom form as
`OpenL.hom ≫ Dressing.inv = OpenR.hom`, the dressing being inverted in the mirror) on the `f'ᵐ`-factor after one interchange of the dressing
with the opening of `P'ᵐ` (`whisker_exchange`); node G at `(S', R, R', S)` (`strandBlock_openNested_eq_openAssoc S' R R' S`) on the
`P'ᵐ`-factor; `bicategory` for the glue. The mirror of CR's `cyclicShiftOpen₀_dressing`, step for step. -/
theorem cyclicShiftMirrorOpen₀_dressing (R R' S S' : B) :
    cyclicShiftMirrorOpen₀ R R' S S' ≪≫ cyclicShiftMirrorDressing₀ R R' S S' = cyclicShiftMirrorOpen₀Θ R R' S S' := by
  -- F in hom form
  have hF : (blockBraidOpenL R' S S' R).hom ≫ (blockBraidDressing R' S S' R).inv =
      (blockBraidOpenR R' S S' R).hom := by
    rw [Iso.comp_inv_eq, ← Iso.trans_hom, blockBraiding_openLeft_eq_openRight R' S S' R]
  -- F in the frame of `Region5a`
  have hFr : blockBraidFront R' S S' R ◁ ((blockBraidOpenL R' S S' R).hom ▷ blockBraidBack R' S S' R) ≫
        blockBraidFront R' S S' R ◁ ((blockBraidDressing R' S S' R).inv ▷ blockBraidBack R' S S' R) =
      blockBraidFront R' S S' R ◁ ((blockBraidOpenR R' S S' R).hom ▷ blockBraidBack R' S S' R) := by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, hF]
  ext
  simp only [cyclicShiftMirrorOpen₀, cyclicShiftMirrorOpen₀Θ, cyclicShiftMirrorDressing₀, bicategoricalIsoComp, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, strandBlock_openNested_eq_openAssoc S' R R' S]
  calc _ = ((blockBraidFramedIso R' S S' R).hom ≫
            blockBraidFront R' S S' R ◁ ((blockBraidOpenL R' S S' R).hom ▷ blockBraidBack R' S S' R)) ▷
            cyclicShiftMirror S S' R R' ⊗≫
          ((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ◁
              ((cyclicShiftMirrorFramedLast S S' R R').hom ≫
                assocInv (S' ⊗ R) R' S ◁ ((strandBlockOpenAssoc S' R R' S).hom ▷ assocInv R R' (S ⊗ S'))) ≫
            (blockBraidFront R' S S' R ◁ ((blockBraidDressing R' S S' R).inv ▷ blockBraidBack R' S S' R)) ▷
              (assocInv (S' ⊗ R) R' S ≫ strandBlockWord S' R R' S ≫ assocInv R R' (S ⊗ S'))) ⊗≫
          𝟙 (cyclicShiftMirrorOpenWord₀Θ R R' S S') := by
        bicategory
    -- the interchange: the dressing of `f'` passes the opening of `P'`
    _ = ((blockBraidFramedIso R' S S' R).hom ≫
            blockBraidFront R' S S' R ◁ ((blockBraidOpenL R' S S' R).hom ▷ blockBraidBack R' S S' R)) ▷
            cyclicShiftMirror S S' R R' ⊗≫
          ((blockBraidFront R' S S' R ◁ ((blockBraidDressing R' S S' R).inv ▷ blockBraidBack R' S S' R)) ▷
              cyclicShiftMirror S S' R R' ≫
            (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ◁
              ((cyclicShiftMirrorFramedLast S S' R R').hom ≫
                assocInv (S' ⊗ R) R' S ◁ ((strandBlockOpenAssoc S' R R' S).hom ▷ assocInv R R' (S ⊗ S')))) ⊗≫
          𝟙 (cyclicShiftMirrorOpenWord₀Θ R R' S S') := by
        rw [whisker_exchange
          (blockBraidFront R' S S' R ◁ ((blockBraidDressing R' S S' R).inv ▷ blockBraidBack R' S S' R))
          ((cyclicShiftMirrorFramedLast S S' R R').hom ≫
            assocInv (S' ⊗ R) R' S ◁ ((strandBlockOpenAssoc S' R R' S).hom ▷ assocInv R R' (S ⊗ S')))]
    _ = ((blockBraidFramedIso R' S S' R).hom ≫
            (blockBraidFront R' S S' R ◁ ((blockBraidOpenL R' S S' R).hom ▷ blockBraidBack R' S S' R) ≫
              blockBraidFront R' S S' R ◁ ((blockBraidDressing R' S S' R).inv ▷ blockBraidBack R' S S' R))) ▷
            cyclicShiftMirror S S' R R' ⊗≫
          (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ◁
            ((cyclicShiftMirrorFramedLast S S' R R').hom ≫
              assocInv (S' ⊗ R) R' S ◁ ((strandBlockOpenAssoc S' R R' S).hom ▷ assocInv R R' (S ⊗ S'))) ⊗≫
          𝟙 (cyclicShiftMirrorOpenWord₀Θ R R' S S') := by
        bicategory
    _ = _ := by
        rw [hFr]
        bicategory

set_option maxHeartbeats 1000000 in
/-- (β₂ᵐ) The two full openings of `Pᵐ ⊙ g'ᵐ` agree up to the dressing of `g'ᵐ`: `cyclicShiftMirrorOpen₅ ≪≫ cyclicShiftMirrorDressing₅ =
cyclicShiftMirrorOpen₅Θ`. Node F at `(S, S', R, R')` (`blockBraiding_openLeft_eq_openRight S S' R R'`, as `OpenL.hom ≫ Dressing.inv = OpenR.hom`)
on the `g'ᵐ`-factor, which the dressing acts on as well (no interchange: `whiskerLeft_comp`); node G at `(R', S, S', R)`
(`strandBlock_openNested_eq_openAssoc R' S S' R`) on the `Pᵐ`-factor; `bicategory` for the glue. The mirror of CR's `cyclicShiftOpen₅_dressing`. -/
theorem cyclicShiftMirrorOpen₅_dressing (R R' S S' : B) :
    cyclicShiftMirrorOpen₅ R R' S S' ≪≫ cyclicShiftMirrorDressing₅ R R' S S' = cyclicShiftMirrorOpen₅Θ R R' S S' := by
  -- F′ in hom form
  have hF : (blockBraidOpenL S S' R R').hom ≫ (blockBraidDressing S S' R R').inv =
      (blockBraidOpenR S S' R R').hom := by
    rw [Iso.comp_inv_eq, ← Iso.trans_hom, blockBraiding_openLeft_eq_openRight S S' R R']
  -- F′ in the frame of `Region5a`
  have hFr : blockBraidFront S S' R R' ◁ ((blockBraidOpenL S S' R R').hom ▷ blockBraidBack S S' R R') ≫
        blockBraidFront S S' R R' ◁ ((blockBraidDressing S S' R R').inv ▷ blockBraidBack S S' R R') =
      blockBraidFront S S' R R' ◁ ((blockBraidOpenR S S' R R').hom ▷ blockBraidBack S S' R R') := by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, hF]
  ext
  simp only [cyclicShiftMirrorOpen₅, cyclicShiftMirrorOpen₅Θ, cyclicShiftMirrorDressing₅, bicategoricalIsoComp, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, strandBlock_openNested_eq_openAssoc R' S S' R]
  calc _ = ((cyclicShiftMirrorFramedLast R R' S S').hom ≫
            assocInv (R' ⊗ S) S' R ◁ ((strandBlockOpenAssoc R' S S' R).hom ▷ assocInv S S' (R ⊗ R'))) ▷
            braid (S ⊗ S') (R ⊗ R') ⊗≫
          (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) ◁
            ((blockBraidFramedIso S S' R R').hom ≫
              (blockBraidFront S S' R R' ◁ ((blockBraidOpenL S S' R R').hom ▷ blockBraidBack S S' R R') ≫
                blockBraidFront S S' R R' ◁ ((blockBraidDressing S S' R R').inv ▷ blockBraidBack S S' R R'))) ⊗≫
          𝟙 (cyclicShiftMirrorOpenWord₅Θ R R' S S') := by
        bicategory
    _ = _ := by
        rw [hFr]
        bicategory

end BraidedMonoidalBicategory

end Cattrace
