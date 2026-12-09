import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.JunctionDefectCells
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.UnitCoreDefect
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.Assembly
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitSquare
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.OverTensorNat
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.RhsNat
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.ComponentModification

/-!
# The sink square at `χ` up to the unit defect, with no hypothesis

Nine theorems, proved, no `sorry` (proved by SHEAF G4 hand UV, 2026-12-02; the statement is hand UN's). Two are over an ARBITRARY
bicategory; the others are on three 0-cells `V, R, R'` and arbitrary 1-cells `e : V ⟶ I`, `f : R ⊗ R' ⟶ I` of a weak symmetric monoidal
bicategory, typed over `[SymmetricMonoidalBicategoryWeak B]`, the class they bind. No datum, no triangle 2-cell. Letters: `I` the
unit 0-cell, `U_X` the identity 1-cell, `L`, `R` the unitors, `ν` the syllepsis.

The main theorem:

`sinkChiSquare_defect e f : SinkChiSquareDefect e f`

The proposition is that of its statement module
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.JunctionDefectCells`): the sink `e` carried over the block `R ⊗ R'`
(`sinkOverTensor e f`) and then `χ(V,R,R')` (`chiStep V R R'`) is the inverse of the defect cell `sinkChiUnitDefect R R'`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.UnitCoreDefect`), whiskered at the letter `L_R ⊗ U_{R'}` of the common
source, followed by the slide side `sinkChiRhs e f` (the sink carried over `R`, `ν_{R,R'}⁻¹`, `R ⊗ sink` carried back over `R'`;
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi`). It is the sink square at `χ`, `SinkChiSquare e f`, without its
hypothesis `BraidNatRunitTensorWeak R R'` (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor`; the theorem names call that
hypothesis "the leaf") and up to one automorphism.

## The theorems

* `natPaste_defect` (any bicategory): `natPaste E (D ≪≫ P) σ m = whiskerLeftIso E D ≪≫ natPaste E P σ m` — an automorphism `D` in front
  of the unit-level cell `P` of a pasting `natPaste`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells`) comes out whiskered by the carried 1-cell `E`.
* `unitSquare_defect_abs` (any bicategory): the abstract lemma `unitSquare_abs`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitSquare`) with the hypothesis `h3 : CL = D ≪≫ CR` in the place of
  `CL = CR`; the automorphism `D` comes out whiskered by the sink `f` in front of the right side.
* `sinkChiUnitSquare_upTo f δ` — the sink square at the unit 0-cell in the place of `V`, without the 1-cell `e`:
  `sinkOverTensorUnit f` followed by `chiStep I R R'` is `δ ▷ f` followed by `sinkChiRhsUnit f`, for every automorphism `δ` of
  `L_R ⊗ U_{R'}` with `sinkChiUnitLhs R R' = δ ≪≫ sinkChiUnitRhs R R'` (the unit core up to `δ`). From `unitSquare_defect_abs` and
  `sinkUnitSquare f` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitSquare`).
* `sinkChiSquare_upTo e f δ : (sinkChiUnitLhs R R' = δ ≪≫ sinkChiUnitRhs R R') → SinkChiSquareUpTo δ e f`. Both sides of the square
  are pastings of their unit-level cells with a pseudonaturality square at `e` — `sinkOverTensorNat e f`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.OverTensorNat`) and `sinkChiRhsNat e f`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.RhsNat`); `natPaste_square` with the modification axiom
  `chiStep_isModif e R R'` of `χ` at the sink `e` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.Assembly`) carries
  the unit-level square to the square, and `natPaste_defect` brings `δ` out. It is the assembly of `sinkChiSquare_of_parts` (in the
  module last named) with one automorphism.
* `sinkChiRhs_eq_of_upTo δ e f : SinkChiSquareUpTo δ⁻¹ e f → sinkChiRhs e f = (δ at the letter L_R ⊗ U_{R'}) ≪≫ sinkOverTensor e f ≪≫
  (chiStep V R R', whiskered)` — the same square read from the slide side.
* `sinkChiSquare_defect e f` — `sinkChiSquare_upTo` at `δ = (sinkChiUnitDefect R R')⁻¹` with `sinkChiUnitCore_defect R R'`, the unit
  core up to its defect; `sinkChiSquare_defect_rhs e f` — the same read from the slide side: the slide side is the defect cell itself
  followed by the sink carried over the block and `χ(V,R,R')`.
* `sinkChiSquareUpTo_refl_iff e f : SinkChiSquareUpTo (Iso.refl _) e f ↔ SinkChiSquare e f`, and
  `sinkChiSquareDefect_iff_of_runitTensor e f : BraidNatRunitTensorWeak R R' → (SinkChiSquareDefect e f ↔ SinkChiSquare e f)`, by
  `sinkChiUnitDefect_eq_refl_of_runitTensor`: the statement with the hypothesis is the special case.

**Source.** No document states it. The sink square at `χ` is one of the four sink squares of the junction, a step of the direct route
for the weak big square; this form needs no hypothesis about the braiding at the unit object.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-- **An automorphism in front of the unit-level cell of a `natPaste`** (any bicategory) comes out whiskered by `E`. -/
theorem natPaste_defect {C : Type u} [Bicategory.{w, v} C] {A₀ A₁ B₀ B₁ M Z : C} (E : A₀ ⟶ A₁) {s₀ : A₁ ⟶ Z}
    {sI : A₁ ⟶ B₁} {sV : A₀ ⟶ B₀} {y : B₀ ⟶ B₁} {g : B₁ ⟶ M} {g' : B₀ ⟶ M} {l : M ⟶ Z}
    (D : s₀ ≅ s₀) (P : s₀ ≅ sI ≫ g ≫ l) (σ : E ≫ sI ≅ sV ≫ y) (m : y ≫ g ≅ g') :
    natPaste E (D ≪≫ P) σ m = whiskerLeftIso E D ≪≫ natPaste E P σ m := by
  apply Iso.ext
  simp only [natPaste, Iso.trans_hom, whiskerLeftIso_hom, bicategoricalIsoComp, Bicategory.whiskerLeft_comp, Category.assoc]

/-- **The unit-level square from `h1` and the unit core UP TO AN AUTOMORPHISM `D`, abstractly** (any bicategory): `unitSquare_abs` with
`h3 : CL = D ≪≫ CR` in the place of `CL = CR`; `D` comes out whiskered by the sink `f` in front of the right side. -/
theorem unitSquare_defect_abs {C : Type u} [Bicategory.{w, v} C] {A W IW WI ii i : C} {lr : A ⟶ W} {f : W ⟶ i}
    {a : A ⟶ IW} {LW : IW ⟶ W} {bW : IW ⟶ WI} {G' : WI ⟶ ii} {LI RI : ii ⟶ i} {RW : WI ⟶ W} {t : A ⟶ WI}
    {Λ : lr ≅ a ≫ LW} {SB SU : LW ≫ f ≅ bW ≫ G' ≫ LI} {uW : bW ≫ RW ≅ LW} {rn : G' ≫ RI ≅ RW ≫ f} {υ : LI ≅ RI}
    {χ : a ≫ bW ≅ t} {CL CR : lr ≅ t ≫ RW} {D : lr ≅ lr}
    (h1 : SB = SU)
    (hSU : SU = whiskerRightIso uW.symm f ≪⊗≫ whiskerLeftIso bW rn.symm ≪⊗≫ whiskerLeftIso (bW ≫ G') υ.symm ≪⊗≫
      Iso.refl (bW ≫ G' ≫ LI))
    (hCL : CL = Λ ≪⊗≫ whiskerLeftIso a uW.symm ≪⊗≫ whiskerRightIso χ RW ≪⊗≫ Iso.refl (t ≫ RW))
    (h3 : CL = D ≪≫ CR) :
    (whiskerRightIso Λ f ≪⊗≫ whiskerLeftIso a SB ≪⊗≫ Iso.refl ((a ≫ bW) ≫ G' ≫ LI)) ≪≫ whiskerRightIso χ (G' ≫ LI) =
      whiskerRightIso D f ≪≫
        (whiskerRightIso CR f ≪⊗≫ whiskerLeftIso t rn.symm ≪⊗≫ whiskerLeftIso (t ≫ G') υ.symm ≪⊗≫
          Iso.refl (t ≫ G' ≫ LI)) := by
  refine (unitSquare_abs (CR := CL) h1 hSU hCL rfl).trans ?_
  rw [h3]
  apply Iso.ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, bicategoricalIsoComp, comp_whiskerRight, Category.assoc]

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {V R R' : B}

/-- **The unit-level square of the sink square at `χ`, up to `δ`**, given the unit core up to an automorphism `δ` of the letter `L_R ⊗ U_{R'}`. -/
theorem sinkChiUnitSquare_upTo (f : R ⊗ R' ⟶ unitObj B) (δ : lunit R ⊗ₘ 𝟙 R' ≅ lunit R ⊗ₘ 𝟙 R')
    (hcore : sinkChiUnitLhs R R' = δ ≪≫ sinkChiUnitRhs R R') :
    sinkOverTensorUnit f ≪≫
        whiskerRightIso (chiStep (unitObj B) R R') ((f ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) =
      whiskerRightIso δ f ≪≫ sinkChiRhsUnit f := by
  have h1 := sinkUnitSquare f
  unfold SinkUnitSquare at h1
  refine Eq.trans ?_ ((unitSquare_defect_abs (Λ := sinkUnitHead R R') (χ := chiStep (unitObj B) R R') h1 rfl ?_
    hcore).trans ?_)
  · apply Iso.ext
    simp only [sinkOverTensorUnit, sinkUnitBeta, sinkUnitHead, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  · apply Iso.ext
    simp only [sinkChiUnitLhs, sinkUnitHead, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  · refine congrArg (fun x => whiskerRightIso δ f ≪≫ x) ?_
    apply Iso.ext
    simp only [sinkChiRhsUnit, sinkChiUnitRhs, sinkBackTailUnit, nuStep, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory

/-- **The sink square at `χ` up to `δ`**, given the unit core up to an automorphism `δ` of the letter `L_R ⊗ U_{R'}`. The assembly of
`sinkChiSquare_of_parts`: `sinkOverTensorNat`, `sinkChiRhsNat`, the unit-level square, the modification axiom of `χ` at the sink `e`. -/
theorem sinkChiSquare_upTo (e : V ⟶ unitObj B) (f : R ⊗ R' ⟶ unitObj B) (δ : lunit R ⊗ₘ 𝟙 R' ≅ lunit R ⊗ₘ 𝟙 R')
    (hcore : sinkChiUnitLhs R R' = δ ≪≫ sinkChiUnitRhs R R') : SinkChiSquareUpTo δ e f := by
  have hL := sinkOverTensorNat e f
  have hR := sinkChiRhsNat e f
  unfold SinkOverTensorNat at hL
  unfold SinkChiRhsNat at hR
  unfold SinkChiSquareUpTo
  rw [hL, hR]
  exact (natPaste_square (sinkChiUnitSquare_upTo f δ hcore) (chiStep_isModif e R R')).trans (natPaste_defect _ _ _ _ _)

/-- The sink square at `χ` up to `δ⁻¹`, read from the slide side: the slide side is `δ` at the letter `L_R ⊗ U_{R'}`, followed by the other side. -/
theorem sinkChiRhs_eq_of_upTo (δ : lunit R ⊗ₘ 𝟙 R' ≅ lunit R ⊗ₘ 𝟙 R') (e : V ⟶ unitObj B) (f : R ⊗ R' ⟶ unitObj B)
    (h : SinkChiSquareUpTo δ.symm e f) :
    sinkChiRhs e f =
      whiskerLeftIso ((e ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') (whiskerRightIso δ f) ≪≫ sinkOverTensor e f ≪≫
        whiskerRightIso (chiStep V R R') ((f ⊗ₘ e) ≫ lunit (unitObj B)) := by
  unfold SinkChiSquareUpTo at h
  rw [h]
  apply Iso.ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [← Category.assoc, ← Bicategory.whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
    Bicategory.whiskerLeft_id, Category.id_comp]

/-- **The sink square at `χ` up to the unit defect — NO hypothesis.** The sink `e` carried over the block
`R ⊗ R'` and then `χ(V,R,R')` is the inverse of the defect cell at the letter `L_R ⊗ U_{R'}`, followed by the slide side. -/
theorem sinkChiSquare_defect (e : V ⟶ unitObj B) (f : R ⊗ R' ⟶ unitObj B) : SinkChiSquareDefect e f :=
  sinkChiSquare_upTo e f (sinkChiUnitDefect R R').symm (sinkChiUnitCore_defect R R')

/-- **The sink square at `χ` up to the unit defect, read from the slide side — NO hypothesis**: the slide side is the defect cell itself
at the letter `L_R ⊗ U_{R'}`, followed by the sink carried over the block and `χ(V,R,R')`. -/
theorem sinkChiSquare_defect_rhs (e : V ⟶ unitObj B) (f : R ⊗ R' ⟶ unitObj B) :
    sinkChiRhs e f =
      whiskerLeftIso ((e ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') (whiskerRightIso (sinkChiUnitDefect R R') f) ≪≫ sinkOverTensor e f ≪≫
        whiskerRightIso (chiStep V R R') ((f ⊗ₘ e) ≫ lunit (unitObj B)) :=
  sinkChiRhs_eq_of_upTo (sinkChiUnitDefect R R') e f (sinkChiSquare_defect e f)

/-- At the identity, the sink square at `χ` up to `δ` is `SinkChiSquare e f`. -/
theorem sinkChiSquareUpTo_refl_iff (e : V ⟶ unitObj B) (f : R ⊗ R' ⟶ unitObj B) :
    SinkChiSquareUpTo (Iso.refl (lunit R ⊗ₘ 𝟙 R')) e f ↔ SinkChiSquare e f := by
  unfold SinkChiSquareUpTo SinkChiSquare
  have h : whiskerLeftIso ((e ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') (whiskerRightIso (Iso.refl (lunit R ⊗ₘ 𝟙 R')) f) =
      Iso.refl (((e ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (lunit R ⊗ₘ 𝟙 R') ≫ f) := by
    apply Iso.ext
    simp only [whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Bicategory.whiskerLeft_id]
  rw [h, Iso.refl_trans]

/-- With `BraidNatRunitTensorWeak R R'`, the sink square at `χ` up to the unit defect is `SinkChiSquare e f`: the statement with the
hypothesis is the special case. -/
theorem sinkChiSquareDefect_iff_of_runitTensor (e : V ⟶ unitObj B) (f : R ⊗ R' ⟶ unitObj B)
    (hleaf : BraidNatRunitTensorWeak R R') : SinkChiSquareDefect e f ↔ SinkChiSquare e f := by
  unfold SinkChiSquareDefect
  rw [sinkChiUnitDefect_eq_refl_of_runitTensor R R' hleaf, Iso.refl_symm]
  exact sinkChiSquareUpTo_refl_iff e f

end BraidedMonoidalBicategory

end Cattrace
