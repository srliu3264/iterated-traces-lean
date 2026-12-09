import Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkRegions
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk

/-!
# The comparison of the two forms of ζ from its three regions: `zigzagBraidedEqSnkGen_of_regions`

Five abbreviations of 1-cells and one theorem, proved, no `sorry` (proved by SHEAF G4 hand UC, 2026-12-02), in the namespace `Cattrace.ZigzagBraided`, over a symmetric
weak monoidal bicategory: three 0-cells `Y`, `A'`, `X`, a raw source `c : I ⟶ A' ⊗ X` and a raw sink `e : Y ⊗ A' ⟶ I` (arbitrary 1-cells; no triangle
2-cell enters). Notation: `I` is the unit 0-cell, `U_Y` the identity 1-cell of `Y`, `b` the braiding and `b_{(f,g)} = braidNat f g` its
pseudonaturality cell, `ν` the syllepsis, `a`, `a•` the associator and its adjoint inverse, `L`, `R` the unitors and `L•`, `R•` their adjoint
inverses, `⊙` composition in diagrammatic order.

**The letters.** (ζ-snk) is the proposition `ZigzagBraidedEqSnkGen c e` of `Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`, for a source
`c : I ⟶ A' ⊗ X` and a sink `e : Y ⊗ A' ⟶ I`: `zigzagBraidedGen c e = zigzagBraidedSnkGen c e` — the cell ζ at three 0-cells built through the source
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen`) equals the cell built through the sink. (UR) is `SyllepsisUnitRight Y`, the syllepsis at
the unit in the second slot; (ZA) is `ZbSrcGenEqSnk Y c`, the source pass; (ZB) is `SinkSlideUpEqSnk X e`, the sink pass; (ZC) is
`ZbThetaEqSnk Y A' X`, the middle region on three 0-cells — three propositions of `Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkRegions`.
The declaration docstring below uses these names.

* `zsP c Y = R•_Y ⊙ (U_Y ⊗ c)`, `zsL c Y = L•_Y ⊙ (c ⊗ U_Y)`, `zsQ e X = (e ⊗ U_X) ⊙ L_X`, `zsQ' e X = (U_X ⊗ e) ⊙ R_X`,
  `zsM Y A' X = (b_{A',X} ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ b_{A',Y})` — abbreviations for the heads, the feet and the middle of the two zigzag words.
* `zigzagBraidedEqSnkGen_of_regions c e hA hB hC : ZigzagBraidedEqSnkGen c e`, for `hA : ZbSrcGenEqSnk Y c`, `hB : SinkSlideUpEqSnk X e`,
  `hC : ZbThetaEqSnk Y A' X` — (ζ-snk) at three 0-cells from (ZA), (ZB), (ZC).

**Proof.** The two sides are unfolded (`zigzagBraidedGen` and its middle `zbMidGen`, `Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen`;
`zigzagBraidedSnkGen`, `Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`); `hA` and `hB` are rewritten into the left side and `hC` is used
as an equation of 2-cells. Three interchanges (`whisker_exchange`) — the source cell `zbSrcSnk Y c` past the middle and the sink cell, the middle cell
`zbThetaSnk Y A' X` past the sink cell `zbSnkGen X e`, the two tensorators past each other — and coherence do the rest. No fact of the classes is used
beyond the three hypotheses.

**The class.** Everything binds `SymmetricMonoidalBicategoryWeak B`, as the propositions do in their modules.

**Source.** No document states it; it is the interchange law applied to the three regions.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ZigzagBraided

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A' X Y : B}

/-- The head of the upper zigzag word: `R•_Y ⊙ (U_Y ⊗ c)`. -/
abbrev zsP (c : unitObj B ⟶ A' ⊗ X) (Y : B) : Y ⟶ Y ⊗ (A' ⊗ X) := runitInv Y ≫ (𝟙 Y ⊗ₘ c)

/-- The head of the lower zigzag word before the pair braiding is merged: `L•_Y ⊙ (c ⊗ U_Y)`. -/
abbrev zsL (c : unitObj B ⟶ A' ⊗ X) (Y : B) : Y ⟶ (A' ⊗ X) ⊗ Y := lunitInv Y ≫ (c ⊗ₘ 𝟙 Y)

/-- The foot of the upper zigzag word: `(e ⊗ U_X) ⊙ L_X`. -/
abbrev zsQ (e : Y ⊗ A' ⟶ unitObj B) (X : B) : (Y ⊗ A') ⊗ X ⟶ X := (e ⊗ₘ 𝟙 X) ≫ lunit X

/-- The foot of the lower zigzag word before the pair braiding is merged: `(U_X ⊗ e) ⊙ R_X`. -/
abbrev zsQ' (e : Y ⊗ A' ⟶ unitObj B) (X : B) : X ⊗ (Y ⊗ A') ⟶ X := (𝟙 X ⊗ₘ e) ≫ runit X

/-- The middle of the lower zigzag word: `(b_{A',X} ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ b_{A',Y})`. -/
abbrev zsM (Y A' X : B) : (A' ⊗ X) ⊗ Y ⟶ X ⊗ (Y ⊗ A') :=
  (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y)

/-- **(ζ-snk) at three 0-cells from its regions** (ZA), (ZB), (ZC): the interchange law three times and coherence of `⊙`. -/
theorem zigzagBraidedEqSnkGen_of_regions (c : unitObj B ⟶ A' ⊗ X) (e : Y ⊗ A' ⟶ unitObj B)
    (hA : ZbSrcGenEqSnk Y c) (hB : SinkSlideUpEqSnk X e) (hC : ZbThetaEqSnk Y A' X) :
    ZigzagBraidedEqSnkGen c e := by
  unfold ZigzagBraidedEqSnkGen zigzagBraidedGen zigzagBraidedSnkGen zbMidGen
  unfold ZbSrcGenEqSnk at hA
  unfold SinkSlideUpEqSnk at hB
  unfold ZbThetaEqSnk at hC
  rw [hA, hB]
  apply Iso.ext
  -- the middle region on 2-cells
  have hC' : 𝟙 (assocInv Y A' X) ⊗≫ (syllepsis Y (A' ⊗ X)).inv ▷ assocInv Y A' X ⊗≫
        braid Y (A' ⊗ X) ◁ (zbTheta A' X Y).hom =
      𝟙 (assocInv Y A' X) ⊗≫ assocInv Y A' X ◁ (syllepsis (Y ⊗ A') X).inv ⊗≫
        (zbThetaSnk Y A' X).hom ▷ braid X (Y ⊗ A') ⊗≫
        𝟙 (braid Y (A' ⊗ X) ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ braid X (Y ⊗ A')) :=
    congrArg Iso.hom hC
  -- the three interchanges
  have ex1 := whisker_exchange (zbSrcSnk Y c).hom
    (𝟙 (braid (A' ⊗ X) Y ≫ assocInv Y A' X ≫ zsQ e X) ⊗≫ (zbTheta A' X Y).hom ▷ zsQ e X ⊗≫
      zsM Y A' X ◁ (zbSnkGen X e).hom ⊗≫ 𝟙 (zsM Y A' X ≫ zsQ' e X))
  have ex2 := whisker_exchange (zbThetaSnk Y A' X).hom (zbSnkGen X e).hom
  have ex3 := whisker_exchange (lunitInv Y ◁ (tensorRightComp c (braid A' X) Y).hom ▷ assoc X A' Y)
    ((tensorLeftComp X (braid A' Y) e).hom ▷ runit X)
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (runitInv Y ≫ (𝟙 Y ⊗ₘ c) ≫ assocInv Y A' X ≫ (e ⊗ₘ 𝟙 X) ≫ lunit X) ⊗≫
          zsP c Y ◁ (syllepsis Y (A' ⊗ X)).inv ▷ (assocInv Y A' X ≫ zsQ e X) ⊗≫
          ((zbSrcSnk Y c).hom ▷ (braid (A' ⊗ X) Y ≫ assocInv Y A' X ≫ zsQ e X) ≫
            (lunitInv Y ≫ (c ⊗ₘ 𝟙 Y)) ◁
              (𝟙 (braid (A' ⊗ X) Y ≫ assocInv Y A' X ≫ zsQ e X) ⊗≫ (zbTheta A' X Y).hom ▷ zsQ e X ⊗≫
                zsM Y A' X ◁ (zbSnkGen X e).hom ⊗≫ 𝟙 (zsM Y A' X ≫ zsQ' e X))) ⊗≫
          ((lunitInv Y ≫ ((c ⊗ₘ 𝟙 Y) ≫ (braid A' X ⊗ₘ 𝟙 Y)) ≫ assoc X A' Y) ◁
              ((tensorLeftComp X (braid A' Y) e).hom ▷ runit X) ≫
            (lunitInv Y ◁ (tensorRightComp c (braid A' X) Y).hom ▷ assoc X A' Y) ▷
              ((𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X)) ⊗≫
          𝟙 (lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X) := by
        bicategory
    _ = 𝟙 (runitInv Y ≫ (𝟙 Y ⊗ₘ c) ≫ assocInv Y A' X ≫ (e ⊗ₘ 𝟙 X) ≫ lunit X) ⊗≫
          zsP c Y ◁ (syllepsis Y (A' ⊗ X)).inv ▷ (assocInv Y A' X ≫ zsQ e X) ⊗≫
          ((runitInv Y ≫ ((𝟙 Y ⊗ₘ c) ≫ braid Y (A' ⊗ X))) ◁
              (𝟙 (braid (A' ⊗ X) Y ≫ assocInv Y A' X ≫ zsQ e X) ⊗≫ (zbTheta A' X Y).hom ▷ zsQ e X ⊗≫
                zsM Y A' X ◁ (zbSnkGen X e).hom ⊗≫ 𝟙 (zsM Y A' X ≫ zsQ' e X)) ≫
            (zbSrcSnk Y c).hom ▷ (zsM Y A' X ≫ zsQ' e X)) ⊗≫
          ((lunitInv Y ◁ (tensorRightComp c (braid A' X) Y).hom ▷ assoc X A' Y) ▷
              (((𝟙 X ⊗ₘ braid A' Y) ≫ (𝟙 X ⊗ₘ e)) ≫ runit X) ≫
            (lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y) ≫ assoc X A' Y) ◁
              ((tensorLeftComp X (braid A' Y) e).hom ▷ runit X)) ⊗≫
          𝟙 (lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X) := by
        rw [ex1, ex3]
    _ = 𝟙 (runitInv Y ≫ (𝟙 Y ⊗ₘ c) ≫ assocInv Y A' X ≫ (e ⊗ₘ 𝟙 X) ≫ lunit X) ⊗≫
          zsP c Y ◁ (𝟙 (assocInv Y A' X) ⊗≫ (syllepsis Y (A' ⊗ X)).inv ▷ assocInv Y A' X ⊗≫
            braid Y (A' ⊗ X) ◁ (zbTheta A' X Y).hom) ▷ zsQ e X ⊗≫
          (zsP c Y ≫ braid Y (A' ⊗ X) ≫ zsM Y A' X) ◁ (zbSnkGen X e).hom ⊗≫
          (zbSrcSnk Y c).hom ▷ (zsM Y A' X ≫ zsQ' e X) ⊗≫
          ((lunitInv Y ◁ (tensorRightComp c (braid A' X) Y).hom ▷ assoc X A' Y) ▷
              (((𝟙 X ⊗ₘ braid A' Y) ≫ (𝟙 X ⊗ₘ e)) ≫ runit X) ≫
            (lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y) ≫ assoc X A' Y) ◁
              ((tensorLeftComp X (braid A' Y) e).hom ▷ runit X)) ⊗≫
          𝟙 (lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X) := by
        bicategory
    _ = 𝟙 (runitInv Y ≫ (𝟙 Y ⊗ₘ c) ≫ assocInv Y A' X ≫ (e ⊗ₘ 𝟙 X) ≫ lunit X) ⊗≫
          zsP c Y ◁ (𝟙 (assocInv Y A' X) ⊗≫ assocInv Y A' X ◁ (syllepsis (Y ⊗ A') X).inv ⊗≫
            (zbThetaSnk Y A' X).hom ▷ braid X (Y ⊗ A') ⊗≫
            𝟙 (braid Y (A' ⊗ X) ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ braid X (Y ⊗ A'))) ▷
              zsQ e X ⊗≫
          (zsP c Y ≫ braid Y (A' ⊗ X) ≫ zsM Y A' X) ◁ (zbSnkGen X e).hom ⊗≫
          (zbSrcSnk Y c).hom ▷ (zsM Y A' X ≫ zsQ' e X) ⊗≫
          ((lunitInv Y ◁ (tensorRightComp c (braid A' X) Y).hom ▷ assoc X A' Y) ▷
              (((𝟙 X ⊗ₘ braid A' Y) ≫ (𝟙 X ⊗ₘ e)) ≫ runit X) ≫
            (lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y) ≫ assoc X A' Y) ◁
              ((tensorLeftComp X (braid A' Y) e).hom ▷ runit X)) ⊗≫
          𝟙 (lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X) := by
        rw [hC']
    _ = 𝟙 (runitInv Y ≫ (𝟙 Y ⊗ₘ c) ≫ assocInv Y A' X ≫ (e ⊗ₘ 𝟙 X) ≫ lunit X) ⊗≫
          (zsP c Y ≫ assocInv Y A' X) ◁ (syllepsis (Y ⊗ A') X).inv ▷ zsQ e X ⊗≫
          zsP c Y ◁ ((zbThetaSnk Y A' X).hom ▷ (braid X (Y ⊗ A') ≫ (e ⊗ₘ 𝟙 X) ≫ lunit X) ≫
            (braid Y (A' ⊗ X) ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y)) ◁ (zbSnkGen X e).hom) ⊗≫
          (zbSrcSnk Y c).hom ▷ (zsM Y A' X ≫ zsQ' e X) ⊗≫
          ((lunitInv Y ◁ (tensorRightComp c (braid A' X) Y).hom ▷ assoc X A' Y) ▷
              (((𝟙 X ⊗ₘ braid A' Y) ≫ (𝟙 X ⊗ₘ e)) ≫ runit X) ≫
            (lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y) ≫ assoc X A' Y) ◁
              ((tensorLeftComp X (braid A' Y) e).hom ▷ runit X)) ⊗≫
          𝟙 (lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X) := by
        bicategory
    _ = 𝟙 (runitInv Y ≫ (𝟙 Y ⊗ₘ c) ≫ assocInv Y A' X ≫ (e ⊗ₘ 𝟙 X) ≫ lunit X) ⊗≫
          (zsP c Y ≫ assocInv Y A' X) ◁ (syllepsis (Y ⊗ A') X).inv ▷ zsQ e X ⊗≫
          zsP c Y ◁ ((assocInv Y A' X ≫ braid (Y ⊗ A') X) ◁ (zbSnkGen X e).hom ≫
            (zbThetaSnk Y A' X).hom ▷ ((𝟙 X ⊗ₘ e) ≫ runit X)) ⊗≫
          (zbSrcSnk Y c).hom ▷ (zsM Y A' X ≫ zsQ' e X) ⊗≫
          ((lunitInv Y ◁ (tensorRightComp c (braid A' X) Y).hom ▷ assoc X A' Y) ▷
              (((𝟙 X ⊗ₘ braid A' Y) ≫ (𝟙 X ⊗ₘ e)) ≫ runit X) ≫
            (lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y) ≫ assoc X A' Y) ◁
              ((tensorLeftComp X (braid A' Y) e).hom ▷ runit X)) ⊗≫
          𝟙 (lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X) := by
        rw [ex2]
    _ = _ := by bicategory

end Cattrace.ZigzagBraided
