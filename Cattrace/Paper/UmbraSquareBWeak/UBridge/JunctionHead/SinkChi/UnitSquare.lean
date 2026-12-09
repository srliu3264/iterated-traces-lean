import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.EquivalenceCancelSection
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence

/-!
# The unit cell of the braiding is natural at a sink, and the unit-level square of the sink square from its unit core

Five theorems and one definition, proved, no `sorry` (proved by SHEAF G4 hand UG, 2026-12-02): `Cattrace.sinkUnit_abs` and `Cattrace.unitSquare_abs`
for any bicategory, the others in the namespace `Cattrace.BraidedMonoidalBicategory` over a symmetric weak monoidal bicategory. Throughout, `V`, `R`,
`R'` are 0-cells and `e : V ⟶ I`, `f : R ⊗ R' ⟶ I` arbitrary 1-cells (two sinks; no triangle 2-cell is assumed). Notation: `I` is the unit 0-cell,
`U_X` the identity 1-cell of `X`, `a`, `a•` the associator and its adjoint inverse, `b` the braiding and `b_{(f,g)} = braidNat f g` its
pseudonaturality cell, `lunit`, `runit` the unitors, `u_X = braidUnitUIso X : b_{I,X} ⊙ runit X ≅ lunit X` the unit cell of the braiding
(`Cattrace.Bicategory.Monoidal.BraidingUnit`), `ν` the syllepsis, `⊙` composition in diagrammatic order.

**The letters.** (N-χ) is the proposition `SinkChiSquare e f` of the statement module
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi`), the sink square at `χ`: `sinkOverTensor e f` (the sink `e` carried over the block
`R ⊗ R'`) followed by `chiStep V R R'` equals `sinkChiRhs e f` (the sink carried over `R`, then `ν_{R,R'}⁻¹`, then `R ⊗ sink` carried back over `R'`),
where `chiStep V R R' : a_{V,R,R'} ⊙ b_{V,R⊗R'} ≅ (b_{V,R} ⊗ U_{R'}) ⊙ chiTail V R R'` is the cell `χ`. (N-L) is `SinkOverTensorNat e f`, (N-R) is
`SinkChiRhsNat e f`, (S1) is `SinkUnitSquare g`, (S3) is `SinkChiUnitCore R R'` and (U) is `SinkChiUnitSquare f` — the five propositions of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells`, the sub-squares into which (N-χ) is cut; (S2) is the modification property
of `χ` in its variable `V` (`chiStep_isModif`, `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.Assembly`). The declaration docstrings
use these names.

* `Cattrace.sinkUnit_abs ha hb` (any bicategory; one letter per cell) — (S1) on free letters: from `ha` (the unit cell `uI` in front of a square `ln`
  is the pasting of two squares `bn`, `rn` followed by the unit cell `uW`) and `hb` (a cell `β` in front of `RI` is `uI` followed by `υ` and a
  unitor), the `β`-form of the carried unit cell is its `u`-form.
* `Cattrace.unitSquare_abs h1 hSU hCL h3` (any bicategory) — (U) from (S1) and (S3) on free letters: `h1`, the two forms `SB = SU` of the carried unit
  cell; `hSU`, `hCL`, the texts of `SU` and of the left side `CL` of the core; `h3`, the core `CL = CR`. One interchange.
* **(S1)** `sinkUnitSquare g : SinkUnitSquare g`, for any sink `g : W ⟶ I` — `sinkUnitBeta g = sinkUnitU g`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells`): the unit cell `u_W` carried along `g` through `braidUnitLunitIso` is
  the one carried through `u_W⁻¹` and `unitorsAgreeIso⁻¹`. Proof: `sinkUnit_abs` with `ha` the landed `braidUnitU_naturality g`
  (`Cattrace.Bicategory.Monoidal.BraidingUnit`) and `hb` the section identity `Bicategory.Equivalence.whiskerRight_rightCancel`
  (`Cattrace.Bicategory.EquivalenceCancelSection`) at the right unitor of `I`, which is how `braidUnitBetaIso` is defined.
* `sinkUnitHead R R' : lunit R ⊗ U_{R'} ≅ a_{I,R,R'} ⊙ lunit (R ⊗ R')` — the unit of `a_{I,R,R'}`, then `leftTwoUnitorAssocInv R R'`
  (`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`): the cells of the unit-level chains in front of the unit cell `u_{R⊗R'}`.
* `sinkChiUnitSquare_of_core f h1 h3 : SinkChiUnitSquare f`, for `h1 : SinkUnitSquare f`, `h3 : SinkChiUnitCore R R'` — (U) from (S1) and (S3):
  `unitSquare_abs` at `sinkUnitHead R R'` and `chiStep I R R'`; the ends are matched by unfolding the definitions and coherence.
* **(U)** `sinkChiUnitSquare_of_unitCore f h3 : SinkChiUnitSquare f`, for `h3 : SinkChiUnitCore R R'` — the previous theorem at `sinkUnitSquare f`.

**The class.** The declarations of the namespace `Cattrace.BraidedMonoidalBicategory` bind `SymmetricMonoidalBicategoryWeak B`, as the statement
module does. The two abstract lemmas are stated for any bicategory. No syllepsis axiom and no hexagon is used here.

**Source.** No document states them; the propositions (S1) and (U) are those of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells`, unchanged.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory

/-- **(S1), abstractly** (any bicategory; one letter per cell): from the modification axiom `ha` of `u` at the sink and the section
identity `hb` of `β`, the `β`-form of the carried unit cell is its `u`-form. -/
theorem sinkUnit_abs {C : Type u} [Bicategory.{w, v} C] {i ii x ix xi : C} {G : ix ⟶ ii} {bI : ii ⟶ ii} {LI RI : ii ⟶ i}
    {LW : ix ⟶ x} {RW : xi ⟶ x} {bW : ix ⟶ xi} {g : x ⟶ i} {G' : xi ⟶ ii}
    {uI : bI ≫ RI ≅ LI} {uW : bW ≫ RW ≅ LW} {υ : LI ≅ RI} {β : bI ≅ 𝟙 ii} {ln : G ≫ LI ≅ LW ≫ g} {rn : G' ≫ RI ≅ RW ≫ g}
    {bn : G ≫ bI ≅ bW ≫ G'}
    (ha : G ◁ uI.hom ≫ ln.hom = (compNat bn rn).hom ≫ uW.hom ▷ g)
    (hb : β.hom ▷ RI = uI.hom ≫ υ.hom ≫ (λ_ RI).inv) :
    ln.symm ≪⊗≫ whiskerLeftIso G (whiskerRightIso β LI ≪≫ λ_ LI).symm ≪⊗≫ whiskerRightIso bn LI ≪⊗≫
        Iso.refl (bW ≫ G' ≫ LI) =
      whiskerRightIso uW.symm g ≪⊗≫ whiskerLeftIso bW rn.symm ≪⊗≫ whiskerLeftIso (bW ≫ G') υ.symm ≪⊗≫
        Iso.refl (bW ≫ G' ≫ LI) := by
  have hβ : whiskerRightIso β LI ≪≫ λ_ LI = whiskerLeftIso bI υ ≪≫ uI := by
    apply Iso.ext
    show β.hom ▷ LI ≫ (λ_ LI).hom = bI ◁ υ.hom ≫ uI.hom
    have h1 : bI ◁ υ.hom ≫ β.hom ▷ RI = β.hom ▷ LI ≫ 𝟙 ii ◁ υ.hom := whisker_exchange _ _
    calc β.hom ▷ LI ≫ (λ_ LI).hom = β.hom ▷ LI ≫ 𝟙 ii ◁ υ.hom ≫ (λ_ RI).hom ≫ υ.inv := by
          rw [leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
      _ = bI ◁ υ.hom ≫ β.hom ▷ RI ≫ (λ_ RI).hom ≫ υ.inv := by
          rw [← Category.assoc, ← h1, Category.assoc]
      _ = bI ◁ υ.hom ≫ (uI.hom ≫ υ.hom ≫ (λ_ RI).inv) ≫ (λ_ RI).hom ≫ υ.inv := by
          rw [hb]
      _ = bI ◁ υ.hom ≫ uI.hom := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
  have hln : ln.hom = G ◁ uI.inv ≫ (compNat bn rn).hom ≫ uW.hom ▷ g := by
    rw [← ha, ← Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id, Category.id_comp]
  rw [hβ]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, bicategoricalIsoComp]
  rw [Iso.inv_comp_eq, hln, compNat_hom]
  symm
  calc _ = G ◁ uI.inv ⊗≫ bn.hom ▷ RI ⊗≫ bW ◁ rn.hom ⊗≫ (uW.hom ≫ uW.inv) ▷ g ⊗≫ bW ◁ rn.inv ⊗≫
          (bW ≫ G') ◁ υ.inv ⊗≫ 𝟙 (bW ≫ G' ≫ LI) := by
        bicategory
    _ = G ◁ uI.inv ⊗≫ bn.hom ▷ RI ⊗≫ bW ◁ (rn.hom ≫ rn.inv) ⊗≫ (bW ≫ G') ◁ υ.inv ⊗≫ 𝟙 (bW ≫ G' ≫ LI) := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = G ◁ uI.inv ⊗≫ (bn.hom ▷ RI ≫ (bW ≫ G') ◁ υ.inv) ⊗≫ 𝟙 (bW ≫ G' ≫ LI) := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = G ◁ uI.inv ⊗≫ ((G ≫ bI) ◁ υ.inv ≫ bn.hom ▷ LI) ⊗≫ 𝟙 (bW ≫ G' ≫ LI) := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- **(U) from (S1) and (S3), abstractly** (any bicategory): `Λ` the cells before the unit cell, `SB`, `SU` the two forms of the carried
unit cell, `CL`, `CR` the two sides of the unit core. One interchange. -/
theorem unitSquare_abs {C : Type u} [Bicategory.{w, v} C] {A W IW WI ii i : C} {lr : A ⟶ W} {f : W ⟶ i} {a : A ⟶ IW}
    {LW : IW ⟶ W} {bW : IW ⟶ WI} {G' : WI ⟶ ii} {LI RI : ii ⟶ i} {RW : WI ⟶ W} {t : A ⟶ WI}
    {Λ : lr ≅ a ≫ LW} {SB SU : LW ≫ f ≅ bW ≫ G' ≫ LI} {uW : bW ≫ RW ≅ LW} {rn : G' ≫ RI ≅ RW ≫ f} {υ : LI ≅ RI}
    {χ : a ≫ bW ≅ t} {CL CR : lr ≅ t ≫ RW}
    (h1 : SB = SU)
    (hSU : SU = whiskerRightIso uW.symm f ≪⊗≫ whiskerLeftIso bW rn.symm ≪⊗≫ whiskerLeftIso (bW ≫ G') υ.symm ≪⊗≫
      Iso.refl (bW ≫ G' ≫ LI))
    (hCL : CL = Λ ≪⊗≫ whiskerLeftIso a uW.symm ≪⊗≫ whiskerRightIso χ RW ≪⊗≫ Iso.refl (t ≫ RW))
    (h3 : CL = CR) :
    (whiskerRightIso Λ f ≪⊗≫ whiskerLeftIso a SB ≪⊗≫ Iso.refl ((a ≫ bW) ≫ G' ≫ LI)) ≪≫ whiskerRightIso χ (G' ≫ LI) =
      whiskerRightIso CR f ≪⊗≫ whiskerLeftIso t rn.symm ≪⊗≫ whiskerLeftIso (t ≫ G') υ.symm ≪⊗≫ Iso.refl (t ≫ G' ≫ LI) := by
  subst hSU
  subst h1
  subst hCL
  subst h3
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, bicategoricalIsoComp]
  calc _ = Λ.hom ▷ f ⊗≫ a ◁ uW.inv ▷ f ⊗≫ ((a ≫ bW) ◁ (rn.inv ≫ G' ◁ υ.inv) ≫ χ.hom ▷ (G' ≫ LI)) := by
        bicategory
    _ = Λ.hom ▷ f ⊗≫ a ◁ uW.inv ▷ f ⊗≫ (χ.hom ▷ (RW ≫ f) ≫ t ◁ (rn.inv ≫ G' ◁ υ.inv)) := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(S1), `u` is natural at a sink**: for any `g : W ⟶ I`, the `β_I`-form of the carried unit cell is its `u`-form. -/
theorem sinkUnitSquare {W : B} (g : W ⟶ unitObj B) : SinkUnitSquare g := by
  have hb : (braidUnitBetaIso (B := B)).hom ▷ runit (unitObj B) =
      (braidUnitUIso (unitObj B)).hom ≫ (unitorsAgreeIso (B := B)).hom ≫ (λ_ (runit (unitObj B))).inv :=
    Bicategory.Equivalence.whiskerRight_rightCancel (Pseudofunctor.AdjEquiv.app (runitEquiv B) (unitObj B))
      (braidUnitThetaIso (B := B)).hom
  unfold SinkUnitSquare sinkUnitBeta sinkUnitU braidUnitLunitIso
  exact sinkUnit_abs (braidUnitU_naturality g) hb

/-- The cells of the unit-level chains before the unit cell `u_{R⊗R'}`: the unit of `a_{I,R,R'}` and `leftTwoUnitorAssocInv R R'`. -/
def sinkUnitHead (R R' : B) : lunit R ⊗ₘ 𝟙 R' ≅ assoc (unitObj B) R R' ≫ lunit (R ⊗ R') :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocUnit (unitObj B) R R') (lunit R ⊗ₘ 𝟙 R') ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) R R') (leftTwoUnitorAssocInv R R') ≪⊗≫
    Iso.refl (assoc (unitObj B) R R' ≫ lunit (R ⊗ R'))

variable {R R' : B} (f : R ⊗ R' ⟶ unitObj B)

/-- **(U) from (S1) and the unit core (S3)**. -/
theorem sinkChiUnitSquare_of_core (h1 : SinkUnitSquare f) (h3 : SinkChiUnitCore R R') : SinkChiUnitSquare f := by
  unfold SinkUnitSquare at h1
  unfold SinkChiUnitCore at h3
  unfold SinkChiUnitSquare
  refine Eq.trans ?_ ((unitSquare_abs (Λ := sinkUnitHead R R') (χ := chiStep (unitObj B) R R') h1 rfl ?_ h3).trans ?_)
  · apply Iso.ext
    simp only [sinkOverTensorUnit, sinkUnitBeta, sinkUnitHead, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  · apply Iso.ext
    simp only [sinkChiUnitLhs, sinkUnitHead, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  · apply Iso.ext
    simp only [sinkChiRhsUnit, sinkChiUnitRhs, sinkBackTailUnit, nuStep, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory

/-- **(U) from the unit core**: the unit-level square of (N-χ), given (S3). -/
theorem sinkChiUnitSquare_of_unitCore (h3 : SinkChiUnitCore R R') : SinkChiUnitSquare f :=
  sinkChiUnitSquare_of_core f (sinkUnitSquare f) h3

end BraidedMonoidalBicategory

end Cattrace
