import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.ComponentModification

/-!
# The sink carried over the block is the unit-level cell followed by the pseudonaturality at the sink: `sinkOverTensorNat`

Two theorems, proved, no `sorry` (proved by SHEAF G4 hand UG, 2026-12-02): `Cattrace.overTensorNat_abs` for any bicategory, `sinkOverTensorNat` in the
namespace `Cattrace.BraidedMonoidalBicategory` over a symmetric weak monoidal bicategory. Throughout, `V`, `R`, `R'` are 0-cells and `e : V ⟶ I`,
`f : R ⊗ R' ⟶ I` arbitrary 1-cells (two sinks; no triangle 2-cell is assumed). Notation: `I` is the unit 0-cell, `U_X` the identity 1-cell of `X`,
`a`, `a•` the associator and its adjoint inverse, `b` the braiding and `b_{(f,g)} = braidNat f g` its pseudonaturality cell, `lunit`, `runit` the
unitors, `u_X = braidUnitUIso X : b_{I,X} ⊙ runit X ≅ lunit X` the unit cell of the braiding (`Cattrace.Bicategory.Monoidal.BraidingUnit`), `ν` the
syllepsis, `⊙` composition in diagrammatic order.

**The letters.** (N-χ) is the proposition `SinkChiSquare e f` of the statement module
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi`), the sink square at `χ`: `sinkOverTensor e f` (the sink `e` carried over the block
`R ⊗ R'`) followed by `chiStep V R R'` equals `sinkChiRhs e f` (the sink carried over `R`, then `ν_{R,R'}⁻¹`, then `R ⊗ sink` carried back over `R'`),
where `chiStep V R R' : a_{V,R,R'} ⊙ b_{V,R⊗R'} ≅ (b_{V,R} ⊗ U_{R'}) ⊙ chiTail V R R'` is the cell `χ`. (N-L) is `SinkOverTensorNat e f`, (N-R) is
`SinkChiRhsNat e f`, (S1) is `SinkUnitSquare g`, (S3) is `SinkChiUnitCore R R'` and (U) is `SinkChiUnitSquare f` — the five propositions of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells`, the sub-squares into which (N-χ) is cut; (S2) is the modification property
of `χ` in its variable `V` (`chiStep_isModif`, `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.Assembly`). The declaration docstrings
use these names.

* `Cattrace.overTensorNat_abs hA hP hN` (any bicategory; one letter per cell) — the statement (N-L) on free letters, from three hypotheses: `hA`, the
  modification axiom (`IsModif`, `Cattrace.Bicategory.ComponentModification`) of a unit `ηI`, `ηV` against the pasting of two squares; `hP`, a pasting
  `squarePaste bn1 bnf` of two squares written as one square between two mergers; `hN`, a square along a 2-isomorphism `tid`. Its proof uses three
  interchanges (`whisker_exchange`) and coherence.
* `sinkOverTensorNat e f : SinkOverTensorNat e f` — (N-L): `sinkOverTensor e f` is the unit-level cell `sinkOverTensorUnit f` followed by the
  pseudonaturality cell `chiSrcNat e R R'` of `a_{−,R,R'} ⊙ b_{−,R⊗R'}` and the merger `sinkMerge f e` (the three of
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells`). Proof: `overTensorNat_abs` at the units of `a_{V,R,R'}`, `a_{I,R,R'}`,
  `leftTwoUnitorAssocInv R R'` (`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`), `lunitNat f` and `braidUnitLunitIso`, with `hA` the landed
  `assocUnit_isModif e (𝟙 R) (𝟙 R')` (`Cattrace.Bicategory.Monoidal.ModificationAxioms`), `hP` the landed `braidNat_paste_unit₁ e f`
  (`Cattrace.Bicategory.Monoidal.SlotRemovalSteps`) and `hN` the landed `braidNat_natural` (`Cattrace.Bicategory.Monoidal.BraidingNaturality`) at the
  unit constraint of `(R, R')`; the two ends are matched by unfolding the definitions.

**The class.** The declarations of the namespace `Cattrace.BraidedMonoidalBicategory` bind `SymmetricMonoidalBicategoryWeak B`, as the statement
module does. `overTensorNat_abs` is stated for any bicategory. No syllepsis and no hexagon enters.

**Source.** No document states them; the proposition (N-L) is that of `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells`,
unchanged.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory

/-- **(N-L), abstractly** (any bicategory; one letter per cell). `hA`: the modification axiom of the unit of `a`; `hP`: the pasting of
the two one-sided squares of `b`; `hN`: the square of `b` along the unit constraint. -/
theorem overTensorNat_abs {C : Type u} [Bicategory.{w, v} C] {A₀ A₁ VW IW W i ii WI WV : C}
    {E : A₀ ⟶ A₁} {lr : A₁ ⟶ W} {f : W ⟶ i} {aV : A₀ ⟶ VW} {aV' : VW ⟶ A₀} {aI : A₁ ⟶ IW} {aI' : IW ⟶ A₁}
    {e0 e1 : VW ⟶ IW} {LW : IW ⟶ W} {G : IW ⟶ ii} {LI : ii ⟶ i} {ef : VW ⟶ ii} {bI : ii ⟶ ii} {bV : VW ⟶ WV}
    {bIW : IW ⟶ WI} {fe : WV ⟶ ii} {G' : WI ⟶ ii} {y0 y1 : WV ⟶ WI}
    {ηV : 𝟙 A₀ ≅ aV ≫ aV'} {ηI : 𝟙 A₁ ≅ aI ≫ aI'} {an : E ≫ aI ≅ aV ≫ e0} {ain : e0 ≫ aI' ≅ aV' ≫ E}
    {tid : e0 ≅ e1} {tidL : y0 ≅ y1} {Lam : aI' ≫ lr ≅ LW} {ln : G ≫ LI ≅ LW ≫ f} {bum : e1 ≫ G ≅ ef}
    {βL : bI ≫ LI ≅ LI} {bn : ef ≫ bI ≅ bV ≫ fe} {bn1 : e1 ≫ bIW ≅ bV ≫ y1} {bn0 : e0 ≫ bIW ≅ bV ≫ y0}
    {bnf : G ≫ bI ≅ bIW ≫ G'} {ubm : y1 ≫ G' ≅ fe}
    (hA : IsModif (idNat E) (compNat an ain) ηI.hom ηV.hom)
    (hP : squarePaste bn1 bnf = whiskerRightIso bum bI ≪≫ bn ≪≫ whiskerLeftIso bV ubm.symm)
    (hN : tid.hom ▷ bIW ≫ bn1.hom = bn0.hom ≫ bV ◁ tidL.hom) :
    Iso.refl (E ≫ lr ≫ f) ≪⊗≫ whiskerRightIso ηV (E ≫ lr ≫ f) ≪⊗≫
        whiskerLeftIso aV (whiskerRightIso (ain.symm ≪≫ whiskerRightIso tid aI') (lr ≫ f)) ≪⊗≫
        whiskerLeftIso (aV ≫ e1) (whiskerRightIso Lam f) ≪⊗≫ whiskerLeftIso (aV ≫ e1) ln.symm ≪⊗≫
        whiskerLeftIso aV (whiskerRightIso bum LI) ≪⊗≫ whiskerLeftIso (aV ≫ ef) βL.symm ≪⊗≫
        whiskerLeftIso aV (whiskerRightIso bn LI) ≪⊗≫ Iso.refl ((aV ≫ bV) ≫ fe ≫ LI) =
      natPaste E
        (Iso.refl (lr ≫ f) ≪⊗≫ whiskerRightIso ηI (lr ≫ f) ≪⊗≫ whiskerLeftIso aI (whiskerRightIso Lam f) ≪⊗≫
          whiskerLeftIso aI ln.symm ≪⊗≫ whiskerLeftIso (aI ≫ G) βL.symm ≪⊗≫ whiskerLeftIso aI (whiskerRightIso bnf LI) ≪⊗≫
          Iso.refl ((aI ≫ bIW) ≫ G' ≫ LI))
        (compNat an bn0) (whiskerRightIso tidL G' ≪≫ ubm) := by
  have hA' := hA
  unfold IsModif at hA'
  simp only [compNat_hom, idNat_hom, Category.assoc] at hA'
  have hP' := congrArg Iso.hom hP
  simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at hP'
  have key₁ : 𝟙 E ⊗≫ ηV.hom ▷ E ⊗≫ aV ◁ ain.inv ⊗≫ 𝟙 (aV ≫ e0 ≫ aI') =
      𝟙 E ⊗≫ E ◁ ηI.hom ⊗≫ an.hom ▷ aI' ⊗≫ 𝟙 (aV ≫ e0 ≫ aI') := by
    calc 𝟙 E ⊗≫ ηV.hom ▷ E ⊗≫ aV ◁ ain.inv ⊗≫ 𝟙 (aV ≫ e0 ≫ aI')
        = 𝟙 E ⊗≫ ((ρ_ E).hom ≫ (λ_ E).inv ≫ ηV.hom ▷ E) ⊗≫ aV ◁ ain.inv ⊗≫ 𝟙 (aV ≫ e0 ≫ aI') := by
          bicategory
      _ = 𝟙 E ⊗≫ (E ◁ ηI.hom ≫ (α_ E aI aI').inv ≫ an.hom ▷ aI' ≫ (α_ aV e0 aI').hom ≫ aV ◁ ain.hom ≫
            (α_ aV aV' E).inv) ⊗≫ aV ◁ ain.inv ⊗≫ 𝟙 (aV ≫ e0 ≫ aI') := by
          rw [hA']
      _ = 𝟙 E ⊗≫ E ◁ ηI.hom ⊗≫ an.hom ▷ aI' ⊗≫ aV ◁ (ain.hom ≫ ain.inv) ⊗≫ 𝟙 (aV ≫ e0 ≫ aI') := by
          bicategory
      _ = _ := by
          rw [Iso.hom_inv_id]
          bicategory
  have key₂ : 𝟙 (e1 ≫ G ≫ bI) ⊗≫ e1 ◁ bnf.hom ⊗≫ bn1.hom ▷ G' ⊗≫ bV ◁ ubm.hom ⊗≫ 𝟙 (bV ≫ fe) =
      𝟙 (e1 ≫ G ≫ bI) ⊗≫ bum.hom ▷ bI ⊗≫ bn.hom ⊗≫ 𝟙 (bV ≫ fe) := by
    calc 𝟙 (e1 ≫ G ≫ bI) ⊗≫ e1 ◁ bnf.hom ⊗≫ bn1.hom ▷ G' ⊗≫ bV ◁ ubm.hom ⊗≫ 𝟙 (bV ≫ fe)
        = 𝟙 (e1 ≫ G ≫ bI) ⊗≫ ((α_ e1 G bI).hom ≫ e1 ◁ bnf.hom ≫ (α_ e1 bIW G').inv ≫ bn1.hom ▷ G' ≫
            (α_ bV y1 G').hom) ⊗≫ bV ◁ ubm.hom ⊗≫ 𝟙 (bV ≫ fe) := by
          bicategory
      _ = 𝟙 (e1 ≫ G ≫ bI) ⊗≫ (bum.hom ▷ bI ≫ bn.hom ≫ bV ◁ ubm.inv) ⊗≫ bV ◁ ubm.hom ⊗≫ 𝟙 (bV ≫ fe) := by
          rw [hP']
      _ = 𝟙 (e1 ≫ G ≫ bI) ⊗≫ bum.hom ▷ bI ⊗≫ bn.hom ⊗≫ bV ◁ (ubm.inv ≫ ubm.hom) ⊗≫ 𝟙 (bV ≫ fe) := by
          bicategory
      _ = _ := by
          rw [Iso.inv_hom_id]
          bicategory
  apply Iso.ext
  simp only [natPaste, compNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    bicategoricalIsoComp]
  calc _ = (𝟙 E ⊗≫ ηV.hom ▷ E ⊗≫ aV ◁ ain.inv ⊗≫ 𝟙 (aV ≫ e0 ≫ aI')) ▷ (lr ≫ f) ⊗≫
          aV ◁ (tid.hom ▷ (aI' ≫ lr ≫ f)) ⊗≫ (aV ≫ e1) ◁ (Lam.hom ▷ f) ⊗≫ (aV ≫ e1) ◁ ln.inv ⊗≫
          aV ◁ (bum.hom ▷ LI ≫ ef ◁ βL.inv) ⊗≫ aV ◁ (bn.hom ▷ LI) ⊗≫ 𝟙 ((aV ≫ bV) ≫ fe ≫ LI) := by
        bicategory
    _ = (𝟙 E ⊗≫ E ◁ ηI.hom ⊗≫ an.hom ▷ aI' ⊗≫ 𝟙 (aV ≫ e0 ≫ aI')) ▷ (lr ≫ f) ⊗≫
          aV ◁ (tid.hom ▷ (aI' ≫ lr ≫ f)) ⊗≫ (aV ≫ e1) ◁ (Lam.hom ▷ f) ⊗≫ (aV ≫ e1) ◁ ln.inv ⊗≫
          aV ◁ ((e1 ≫ G) ◁ βL.inv ≫ bum.hom ▷ (bI ≫ LI)) ⊗≫ aV ◁ (bn.hom ▷ LI) ⊗≫ 𝟙 ((aV ≫ bV) ≫ fe ≫ LI) := by
        rw [key₁, ← whisker_exchange]
    _ = (𝟙 E ⊗≫ E ◁ ηI.hom ⊗≫ an.hom ▷ aI' ⊗≫ 𝟙 (aV ≫ e0 ≫ aI')) ▷ (lr ≫ f) ⊗≫
          aV ◁ (tid.hom ▷ (aI' ≫ lr ≫ f)) ⊗≫ (aV ≫ e1) ◁ (Lam.hom ▷ f) ⊗≫ (aV ≫ e1) ◁ ln.inv ⊗≫
          (aV ≫ e1 ≫ G) ◁ βL.inv ⊗≫
          aV ◁ ((𝟙 (e1 ≫ G ≫ bI) ⊗≫ bum.hom ▷ bI ⊗≫ bn.hom ⊗≫ 𝟙 (bV ≫ fe)) ▷ LI) ⊗≫ 𝟙 ((aV ≫ bV) ≫ fe ≫ LI) := by
        bicategory
    _ = (𝟙 E ⊗≫ E ◁ ηI.hom ⊗≫ an.hom ▷ aI' ⊗≫ 𝟙 (aV ≫ e0 ≫ aI')) ▷ (lr ≫ f) ⊗≫
          aV ◁ (tid.hom ▷ (aI' ≫ lr ≫ f)) ⊗≫ (aV ≫ e1) ◁ (Lam.hom ▷ f) ⊗≫ (aV ≫ e1) ◁ ln.inv ⊗≫
          (aV ≫ e1 ≫ G) ◁ βL.inv ⊗≫
          aV ◁ ((𝟙 (e1 ≫ G ≫ bI) ⊗≫ e1 ◁ bnf.hom ⊗≫ bn1.hom ▷ G' ⊗≫ bV ◁ ubm.hom ⊗≫ 𝟙 (bV ≫ fe)) ▷ LI) ⊗≫
          𝟙 ((aV ≫ bV) ≫ fe ≫ LI) := by
        rw [← key₂]
    _ = (𝟙 E ⊗≫ E ◁ ηI.hom ⊗≫ an.hom ▷ aI' ⊗≫ 𝟙 (aV ≫ e0 ≫ aI')) ▷ (lr ≫ f) ⊗≫
          aV ◁ (tid.hom ▷ (aI' ≫ lr ≫ f) ≫
            e1 ◁ (𝟙 (aI' ≫ lr ≫ f) ⊗≫ Lam.hom ▷ f ⊗≫ ln.inv ⊗≫ G ◁ βL.inv ⊗≫ bnf.hom ▷ LI ⊗≫ 𝟙 (bIW ≫ G' ≫ LI))) ⊗≫
          aV ◁ (bn1.hom ▷ (G' ≫ LI)) ⊗≫ (aV ≫ bV) ◁ (ubm.hom ▷ LI) ⊗≫ 𝟙 ((aV ≫ bV) ≫ fe ≫ LI) := by
        bicategory
    _ = (𝟙 E ⊗≫ E ◁ ηI.hom ⊗≫ an.hom ▷ aI' ⊗≫ 𝟙 (aV ≫ e0 ≫ aI')) ▷ (lr ≫ f) ⊗≫
          aV ◁ (e0 ◁ (𝟙 (aI' ≫ lr ≫ f) ⊗≫ Lam.hom ▷ f ⊗≫ ln.inv ⊗≫ G ◁ βL.inv ⊗≫ bnf.hom ▷ LI ⊗≫ 𝟙 (bIW ≫ G' ≫ LI)) ≫
            tid.hom ▷ (bIW ≫ G' ≫ LI)) ⊗≫
          aV ◁ (bn1.hom ▷ (G' ≫ LI)) ⊗≫ (aV ≫ bV) ◁ (ubm.hom ▷ LI) ⊗≫ 𝟙 ((aV ≫ bV) ≫ fe ≫ LI) := by
        rw [← whisker_exchange]
    _ = (𝟙 E ⊗≫ E ◁ ηI.hom ⊗≫ an.hom ▷ aI' ⊗≫ 𝟙 (aV ≫ e0 ≫ aI')) ▷ (lr ≫ f) ⊗≫
          (aV ≫ e0) ◁ (𝟙 (aI' ≫ lr ≫ f) ⊗≫ Lam.hom ▷ f ⊗≫ ln.inv ⊗≫ G ◁ βL.inv ⊗≫ bnf.hom ▷ LI ⊗≫ 𝟙 (bIW ≫ G' ≫ LI)) ⊗≫
          aV ◁ ((tid.hom ▷ bIW ≫ bn1.hom) ▷ (G' ≫ LI)) ⊗≫ (aV ≫ bV) ◁ (ubm.hom ▷ LI) ⊗≫
          𝟙 ((aV ≫ bV) ≫ fe ≫ LI) := by
        bicategory
    _ = (𝟙 E ⊗≫ E ◁ ηI.hom ⊗≫ an.hom ▷ aI' ⊗≫ 𝟙 (aV ≫ e0 ≫ aI')) ▷ (lr ≫ f) ⊗≫
          (aV ≫ e0) ◁ (𝟙 (aI' ≫ lr ≫ f) ⊗≫ Lam.hom ▷ f ⊗≫ ln.inv ⊗≫ G ◁ βL.inv ⊗≫ bnf.hom ▷ LI ⊗≫ 𝟙 (bIW ≫ G' ≫ LI)) ⊗≫
          aV ◁ ((bn0.hom ≫ bV ◁ tidL.hom) ▷ (G' ≫ LI)) ⊗≫ (aV ≫ bV) ◁ (ubm.hom ▷ LI) ⊗≫
          𝟙 ((aV ≫ bV) ≫ fe ≫ LI) := by
        rw [hN]
    _ = 𝟙 (E ≫ lr ≫ f) ⊗≫ E ◁ (ηI.hom ▷ (lr ≫ f)) ⊗≫
          (an.hom ▷ (aI' ≫ lr ≫ f) ≫
            (aV ≫ e0) ◁ (𝟙 (aI' ≫ lr ≫ f) ⊗≫ Lam.hom ▷ f ⊗≫ ln.inv ⊗≫ G ◁ βL.inv ⊗≫ bnf.hom ▷ LI ⊗≫
              𝟙 (bIW ≫ G' ≫ LI))) ⊗≫
          aV ◁ (bn0.hom ▷ (G' ≫ LI)) ⊗≫ (aV ≫ bV) ◁ ((tidL.hom ▷ G' ≫ ubm.hom) ▷ LI) ⊗≫
          𝟙 ((aV ≫ bV) ≫ fe ≫ LI) := by
        bicategory
    _ = 𝟙 (E ≫ lr ≫ f) ⊗≫ E ◁ (ηI.hom ▷ (lr ≫ f)) ⊗≫
          ((E ≫ aI) ◁ (𝟙 (aI' ≫ lr ≫ f) ⊗≫ Lam.hom ▷ f ⊗≫ ln.inv ⊗≫ G ◁ βL.inv ⊗≫ bnf.hom ▷ LI ⊗≫
              𝟙 (bIW ≫ G' ≫ LI)) ≫
            an.hom ▷ (bIW ≫ G' ≫ LI)) ⊗≫
          aV ◁ (bn0.hom ▷ (G' ≫ LI)) ⊗≫ (aV ≫ bV) ◁ ((tidL.hom ▷ G' ≫ ubm.hom) ▷ LI) ⊗≫
          𝟙 ((aV ≫ bV) ≫ fe ≫ LI) := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
variable {V R R' : B} (e : V ⟶ unitObj B) (f : R ⊗ R' ⟶ unitObj B)

/-- **(N-L)** the sink `e` carried over the block `R ⊗ R'` is the unit-level cell `sinkOverTensorUnit f` followed by the
pseudonaturality cell `chiSrcNat e R R'` of `a_{−,R,R'} ⊙ b_{−,R⊗R'}` and the merger `sinkMerge f e`. -/
theorem sinkOverTensorNat : SinkOverTensorNat e f := by
  unfold SinkOverTensorNat
  have hN : (tensorIdRight e R R').hom ▷ braid (unitObj B) (R ⊗ R') ≫ (braidNat e (𝟙 (R ⊗ R'))).hom =
      (braidNat e (𝟙 R ⊗ₘ 𝟙 R')).hom ≫ braid V (R ⊗ R') ◁ (tensorIdLeft R R' e).hom :=
    braidNat_natural (𝟙 e) ((tensorFun B).mapId (R, R')).hom
  refine Eq.trans ?_ ((overTensorNat_abs (ηV := assocUnit V R R') (ηI := assocUnit (unitObj B) R R')
    (Lam := leftTwoUnitorAssocInv R R') (ln := lunitNat f) (βL := braidUnitLunitIso (B := B))
    (assocUnit_isModif e (𝟙 R) (𝟙 R')) (braidNat_paste_unit₁ e f) hN).trans ?_)
  · apply Iso.ext
    simp only [sinkOverTensor, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      bicategoricalIsoComp]
  · apply Iso.ext
    simp only [sinkOverTensorUnit, chiSrcNat, sinkMerge, natPaste, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]

end BraidedMonoidalBicategory

end Cattrace
