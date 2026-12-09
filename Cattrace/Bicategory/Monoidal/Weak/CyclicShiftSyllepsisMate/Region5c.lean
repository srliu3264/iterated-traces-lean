import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5a

/-!
# Region 5c of the lower mate identity: the two openings of each side agree up to the dressings (β₁, β₂)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (the mate identity `cyclicShiftBraid_swap_eq_vmate`,
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate`; design `lean/.sandbox/G1/direct_plans/CS/DESIGN57.md` §3; G1 hand CR,
2026-11-17). Vocabulary from `Region5a`: `f' = b_{Z,Q}`, `g' = b_{W,V}`, `P = cyclicShift R R' S S'`, `P' = cyclicShift S S' R R'`; the fully
opened words `cyclicShiftOpenWord₀/₀Θ` of `f' ⊙ P'` and `cyclicShiftOpenWord₅/₅Θ` of `P ⊙ g'`; M's openings `cyclicShiftOpen₀`,
`cyclicShiftOpen₅`, Θ''s openings `cyclicShiftOpen₀Θ`, `cyclicShiftOpen₅Θ`; the dressings `cyclicShiftDressing₀`, `cyclicShiftDressing₅`
(`blockBraidDressing` in the frame, the interchange of the two middle crossings).

* (β₁) `cyclicShiftOpen₀_dressing`: `O₀ ≪≫ D₀ = O₀Θ`. Inputs: node F at `(R, S', S, R')`, `blockBraiding_openLeft_eq_openRight R S' S R'`
  (the R-first full opening of `f'` followed by `blockBraidDressing` is the S-first one), and node G″ at `(S, R', R, S')`,
  `blockStrand_openNested_eq_openAssoc S R' R S'` (the two openings of `P'`'s block braiding agree). `O₀` opens `f'` on the first factor and
  `P'` on the second; `D₀` acts on the first factor again, so one interchange (`whisker_exchange`, arguments pinned) brings `D₀` next to
  the opening of `f'`, where F closes it; G″ identifies the two openings of `P'`.
* (β₂) `cyclicShiftOpen₅_dressing`: `O₅ ≪≫ D₅ = O₅Θ`. Inputs: node F′ at `(R', R, S', S)` and node G′ at `(R, S', S, R')`. Here `g'` is opened on the
  second factor and `D₅` acts on the second factor too: no interchange, `whiskerLeft_comp` and F′ close it; G′ identifies the two
  openings of `P`'s block braiding.

In the assembly (Region7) these two turn `O₀ ⊙ X_M ⊙ O₅⁻¹` into `O₀Θ ⊙ X_Θ ⊙ O₅Θ⁻¹` once (γ) `X_M = D₀ ⊙ X_Θ ⊙ D₅⁻¹` is known. No axiom
beyond the shuffle bricks F, F′, G′, G″; the glue is `bicategory`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- (β₁) The two full openings of `f' ⊙ P'` agree up to the dressing of `f'`: `cyclicShiftOpen₀ ≪≫ cyclicShiftDressing₀ = cyclicShiftOpen₀Θ`.
Node F at `(R, S', S, R')` (`blockBraiding_openLeft_eq_openRight R S' S R'`, in hom form `OpenR.hom ≫ Dressing.hom = OpenL.hom`) on the `f'`-factor
after one interchange of the dressing with the opening of `P'` (`whisker_exchange`); node G″ at `(S, R', R, S')`
(`blockStrand_openNested_eq_openAssoc S R' R S'`) on the `P'`-factor; `bicategory` for the glue. -/
theorem cyclicShiftOpen₀_dressing (R R' S S' : B) :
    cyclicShiftOpen₀ R R' S S' ≪≫ cyclicShiftDressing₀ R R' S S' = cyclicShiftOpen₀Θ R R' S S' := by
  -- F in hom form
  have hF : (blockBraidOpenR R S' S R').hom ≫ (blockBraidDressing R S' S R').hom =
      (blockBraidOpenL R S' S R').hom := by
    rw [← blockBraiding_openLeft_eq_openRight R S' S R', Iso.trans_hom]
  -- F in the frame of `Region5a`
  have hFr : blockBraidFront R S' S R' ◁ ((blockBraidOpenR R S' S R').hom ▷ blockBraidBack R S' S R') ≫
        blockBraidFront R S' S R' ◁ ((blockBraidDressing R S' S R').hom ▷ blockBraidBack R S' S R') =
      blockBraidFront R S' S R' ◁ ((blockBraidOpenL R S' S R').hom ▷ blockBraidBack R S' S R') := by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, hF]
  ext
  simp only [cyclicShiftOpen₀, cyclicShiftOpen₀Θ, cyclicShiftDressing₀, bicategoricalIsoComp, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, blockStrand_openNested_eq_openAssoc S R' R S']
  calc _ = ((blockBraidFramedIso R S' S R').hom ≫
            blockBraidFront R S' S R' ◁ ((blockBraidOpenR R S' S R').hom ▷ blockBraidBack R S' S R')) ▷
            cyclicShift S S' R R' ⊗≫
          ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁
              ((cyclicShiftFramedLast S S' R R').hom ≫
                assoc S R' (R ⊗ S') ◁ ((blockStrandOpenAssoc S R' R S').hom ▷ assoc (S' ⊗ S) R' R)) ≫
            (blockBraidFront R S' S R' ◁ ((blockBraidDressing R S' S R').hom ▷ blockBraidBack R S' S R')) ▷
              (assoc S R' (R ⊗ S') ≫ blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R)) ⊗≫
          𝟙 (cyclicShiftOpenWord₀Θ R R' S S') := by
        bicategory
    -- the interchange: the dressing of `f'` passes the opening of `P'`
    _ = ((blockBraidFramedIso R S' S R').hom ≫
            blockBraidFront R S' S R' ◁ ((blockBraidOpenR R S' S R').hom ▷ blockBraidBack R S' S R')) ▷
            cyclicShift S S' R R' ⊗≫
          ((blockBraidFront R S' S R' ◁ ((blockBraidDressing R S' S R').hom ▷ blockBraidBack R S' S R')) ▷
              cyclicShift S S' R R' ≫
            (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ◁
              ((cyclicShiftFramedLast S S' R R').hom ≫
                assoc S R' (R ⊗ S') ◁ ((blockStrandOpenAssoc S R' R S').hom ▷ assoc (S' ⊗ S) R' R))) ⊗≫
          𝟙 (cyclicShiftOpenWord₀Θ R R' S S') := by
        rw [whisker_exchange
          (blockBraidFront R S' S R' ◁ ((blockBraidDressing R S' S R').hom ▷ blockBraidBack R S' S R'))
          ((cyclicShiftFramedLast S S' R R').hom ≫
            assoc S R' (R ⊗ S') ◁ ((blockStrandOpenAssoc S R' R S').hom ▷ assoc (S' ⊗ S) R' R))]
    _ = ((blockBraidFramedIso R S' S R').hom ≫
            (blockBraidFront R S' S R' ◁ ((blockBraidOpenR R S' S R').hom ▷ blockBraidBack R S' S R') ≫
              blockBraidFront R S' S R' ◁ ((blockBraidDressing R S' S R').hom ▷ blockBraidBack R S' S R'))) ▷
            cyclicShift S S' R R' ⊗≫
          (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ◁
            ((cyclicShiftFramedLast S S' R R').hom ≫
              assoc S R' (R ⊗ S') ◁ ((blockStrandOpenAssoc S R' R S').hom ▷ assoc (S' ⊗ S) R' R)) ⊗≫
          𝟙 (cyclicShiftOpenWord₀Θ R R' S S') := by
        bicategory
    _ = _ := by
        rw [hFr]
        bicategory

set_option maxHeartbeats 1000000 in
/-- (β₂) The two full openings of `P ⊙ g'` agree up to the dressing of `g'`: `cyclicShiftOpen₅ ≪≫ cyclicShiftDressing₅ = cyclicShiftOpen₅Θ`.
Node F′ at `(R', R, S', S)` (`blockBraiding_openLeft_eq_openRight R' R S' S`) on the `g'`-factor, which the dressing acts on as well (no
interchange: `whiskerLeft_comp`); node G′ at `(R, S', S, R')` (`blockStrand_openNested_eq_openAssoc R S' S R'`) on the `P`-factor; `bicategory`
for the glue. -/
theorem cyclicShiftOpen₅_dressing (R R' S S' : B) :
    cyclicShiftOpen₅ R R' S S' ≪≫ cyclicShiftDressing₅ R R' S S' = cyclicShiftOpen₅Θ R R' S S' := by
  -- F′ in hom form
  have hF : (blockBraidOpenR R' R S' S).hom ≫ (blockBraidDressing R' R S' S).hom =
      (blockBraidOpenL R' R S' S).hom := by
    rw [← blockBraiding_openLeft_eq_openRight R' R S' S, Iso.trans_hom]
  -- F′ in the frame of `Region5a`
  have hFr : blockBraidFront R' R S' S ◁ ((blockBraidOpenR R' R S' S).hom ▷ blockBraidBack R' R S' S) ≫
        blockBraidFront R' R S' S ◁ ((blockBraidDressing R' R S' S).hom ▷ blockBraidBack R' R S' S) =
      blockBraidFront R' R S' S ◁ ((blockBraidOpenL R' R S' S).hom ▷ blockBraidBack R' R S' S) := by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, hF]
  ext
  simp only [cyclicShiftOpen₅, cyclicShiftOpen₅Θ, cyclicShiftDressing₅, bicategoricalIsoComp, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, blockStrand_openNested_eq_openAssoc R S' S R']
  calc _ = ((cyclicShiftFramedLast R R' S S').hom ≫
            assoc R S' (S ⊗ R') ◁ ((blockStrandOpenAssoc R S' S R').hom ▷ assoc (R' ⊗ R) S' S)) ▷
            braid (R' ⊗ R) (S' ⊗ S) ⊗≫
          (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) ◁
            ((blockBraidFramedIso R' R S' S).hom ≫
              (blockBraidFront R' R S' S ◁ ((blockBraidOpenR R' R S' S).hom ▷ blockBraidBack R' R S' S) ≫
                blockBraidFront R' R S' S ◁ ((blockBraidDressing R' R S' S).hom ▷ blockBraidBack R' R S' S))) ⊗≫
          𝟙 (cyclicShiftOpenWord₅Θ R R' S S') := by
        bicategory
    _ = _ := by
        rw [hFr]
        bicategory

end BraidedMonoidalBicategory

end Cattrace
