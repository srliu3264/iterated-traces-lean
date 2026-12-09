import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCore
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisDefectForms
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct

/-!
# The unit core of the sink square at `χ`, up to its defect and without hypothesis

Two definitions and seven theorems, proved, no `sorry` (statements by hand UN, proofs by SHEAF G4 hand UV, 2026-12-02). The first
half is over an ARBITRARY bicategory (Mathlib only, one letter per 1-cell and per 2-isomorphism); the second half is on two 0-cells
`R, R'` of a weak symmetric monoidal bicategory, typed over `[SymmetricMonoidalBicategoryWeak B]`, the class its theorems bind: no
1-cell parameter, no datum, no event, no triangle 2-cell. Letters: `I` the unit 0-cell, `U_X` the identity 1-cell, `b` the braiding,
`a`, `a•` the associator and its adjoint inverse, `L`, `R` the unitors, `u_R = braidUnitUIso R : b_{I,R} ⊙ R_R ≅ L_R` the unit cell of
the braiding, `ν` the syllepsis.

The unit core of the sink square at `χ` is the proposition `SinkChiUnitCore R R' : sinkChiUnitLhs R R' = sinkChiUnitRhs R R'`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells`), an equation of two 2-isomorphisms from `L_R ⊗ U_{R'}`. It
is proved in `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCore` (`sinkChiUnitCore_of_runitTensor`) from ONE hypothesis,
`BraidNatRunitTensorWeak R R'` (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor`): the pseudonaturality square
`braidNat (runit R) (𝟙 R')` of the braiding at the right unitor, whiskered by `a•_{I,R,R'} ⊙ (b_{I,R} ⊗ U_{R'})`, is the split chain
`braidNatRunitTensorSplitW R R'`. The theorem names call that hypothesis "the leaf". Without it the whiskered
square is the split chain preceded by an automorphism, `unitUTensorDefectAtRunitTensor R R'` (`braidNatRunitTensor_defect_form`,
`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisDefectForms`). This module rewrites the whiskered square by that form: the core
holds, with no hypothesis, up to ONE explicit automorphism of the letter `L_R ⊗ U_{R'}`.

## Over an arbitrary bicategory

* `unitCoreDefectAbs η TU ν D : lr ≅ lr` — an automorphism `D` of `(a' ≫ c) ≫ (d ≫ p)` read on the letter `lr`, for `η : 𝟙 ≅ a ≫ a'`,
  `TU : c ≫ d ≅ lr`, `ν : p ≫ q ≅ 𝟙`: `ν⁻¹` behind `lr`, then `η`, then the conjugate of `D` by `a' ◁ (TU ▷ p)` whiskered by `a` in front
  and `q` behind, then `η⁻¹` and `ν`. `unitCoreDefectAbs_refl`: at `D = 𝟙` it is the identity.
* `unitCore_right_abs` (no hypothesis): the right chain of the core — `TU⁻¹`, `ν⁻¹`, the square `nb : d ≫ p ≅ k ≫ h`, `ε2⁻¹`, `ρ2⁻¹`,
  `rq⁻¹` — with the square conjugated by the unit `η`. An interchange and coherence.
* `unitCore_split_abs`: the left chain of the core — `η`, `Lam`, `uW⁻¹`, `HR`, `NU⁻¹`, `η2`, `HS⁻¹`, `η⁻¹` — is the same pasting with
  the split chain `Lam`, `uW⁻¹`, `HR`, `rp⁻¹`, `ρ2`, `HS⁻¹` in the place of the square. Hypotheses: `hRN`, the pseudonaturality of the
  right unitor at the counit `ν`; `hT`, the left triangle identity of the adjoint equivalence `(a2, a2')`. The proof uses
  `unitCore_mid` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCore`) and two interchanges.
* `unitCore_defect_abs`: if the whiskered square `(a' ≫ c) ◁ nb` is `D` followed by the split chain (hypothesis `hL`), then the
  right chain is `unitCoreDefectAbs η TU ν D` followed by the left chain. From the two lemmas above; `η⁻¹ ≫ η` and `ν ≫ ν⁻¹` cancel.

## In the monoidal bicategory

* `sinkChiUnitDefect R R' : L_R ⊗ U_{R'} ≅ L_R ⊗ U_{R'}` — the defect cell: `unitCoreDefectAbs` at `η = assocUnit I R R'`, the unit of
  `a_{I,R,R'}`; `TU = trComp₂₁ (braidUnitUIso R) R'`, the cell `u_R ⊗ U_{R'}` (`Cattrace.Bicategory.Monoidal.NecklaceMoves`,
  `Cattrace.Bicategory.Monoidal.BraidingUnit`); `ν = ν_{R,R'}`; `D = unitUTensorDefectAtRunitTensor R R'`. It is explicit, not the ratio of the
  two sides of the core, and it holds `ν_{R,R'}⁻¹` and `ν_{R,R'}` once each (a conjugation).
* `sinkChiUnitDefect_eq_refl_of_runitTensor : BraidNatRunitTensorWeak R R' → sinkChiUnitDefect R R' = Iso.refl _` — by
  `unitUTensorDefectAtRunitTensor_eq_refl_of_runitTensor` (`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisDefectForms`) and
  `unitCoreDefectAbs_refl`.
* `sinkChiUnitCore_defect_rhs R R' : sinkChiUnitRhs R R' = sinkChiUnitDefect R R' ≪≫ sinkChiUnitLhs R R'` — no hypothesis.
  `unitCore_defect_abs` at `Lam = leftTwoUnitorAssocInv R R'`, `uW = braidUnitUIso (R ⊗ R')`, `HR = hexRVar₁ I R R'`,
  `HS = hexSVar₁ R I R'` (`Cattrace.Bicategory.Monoidal.Weak.Braided`), `NU = whiskerRightEquivCounit (syllepsis R R') I`,
  `η2 = assocUnit R' R I`, `ε2 = assocCounit R' R I`, `ρ2 = rightTwoUnitor R' R`, `rp = runitNat (braid R R')`,
  `rq = runitNat (braid R' R)`, `nb = braidNat (runit R) (𝟙 R')`, with `hL` from `braidNatRunitTensor_defect_form R R'`, `hRN` from
  `runit_whiskerRightEquivCounit (syllepsis R R')` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCore`) and `hT`
  the landed `assocUnit_assocCounit_left R' R I` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles`). The square
  `braidNat (runit R) (𝟙 R')` stands in the right chain of the core, so the defect cell precedes the left side.
* `sinkChiUnitCore_defect R R' : sinkChiUnitLhs R R' = (sinkChiUnitDefect R R').symm ≪≫ sinkChiUnitRhs R R'` — the same read from the
  left side. With `BraidNatRunitTensorWeak R R'` the cell is the identity and this is `SinkChiUnitCore R R'`.

**Source.** No document states it. It is the unit core of the sink square at `χ` of the junction (a step of the direct route for the
weak big square) in the form that needs no hypothesis about the braiding at the unit object; the sink square up to the same cell is
`sinkChiSquare_defect` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.SinkChiSquareDefect`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-- **An automorphism of `(a' ⊙ c) ⊙ (d ⊙ p)` read on the letter `lr`** (any bicategory): `ν⁻¹` behind `lr`, the unit of `(a, a')`, the
conjugate of `D` by `a' ◁ (TU ▷ p)` whiskered by `a` in front and `q` behind, the unit inverted, `ν`. -/
def unitCoreDefectAbs {C : Type u} [Bicategory.{w, v} C] {A IW W X1 W' : C} {lr : A ⟶ W} {a : A ⟶ IW} {a' : IW ⟶ A}
    {c : A ⟶ X1} {d : X1 ⟶ W} {p : W ⟶ W'} {q : W' ⟶ W} (η : 𝟙 A ≅ a ≫ a') (TU : c ≫ d ≅ lr) (ν : p ≫ q ≅ 𝟙 W)
    (D : (a' ≫ c) ≫ (d ≫ p) ≅ (a' ≫ c) ≫ (d ≫ p)) : lr ≅ lr :=
  Iso.refl lr ≪⊗≫ whiskerLeftIso lr ν.symm ≪⊗≫ whiskerRightIso η ((lr ≫ p) ≫ q) ≪⊗≫
    whiskerLeftIso a (whiskerRightIso
      (whiskerLeftIso a' (whiskerRightIso TU.symm p) ≪⊗≫ D ≪⊗≫ whiskerLeftIso a' (whiskerRightIso TU p)) q) ≪⊗≫
    whiskerRightIso η.symm ((lr ≫ p) ≫ q) ≪⊗≫ whiskerLeftIso lr ν ≪⊗≫ Iso.refl lr

/-- The identity read on the letter `lr` is the identity. -/
theorem unitCoreDefectAbs_refl {C : Type u} [Bicategory.{w, v} C] {A IW W X1 W' : C} {lr : A ⟶ W} {a : A ⟶ IW}
    {a' : IW ⟶ A} {c : A ⟶ X1} {d : X1 ⟶ W} {p : W ⟶ W'} {q : W' ⟶ W} (η : 𝟙 A ≅ a ≫ a') (TU : c ≫ d ≅ lr)
    (ν : p ≫ q ≅ 𝟙 W) :
    unitCoreDefectAbs η TU ν (Iso.refl ((a' ≫ c) ≫ (d ≫ p))) = Iso.refl lr := by
  apply Iso.ext
  simp only [unitCoreDefectAbs, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    bicategoricalIsoComp]
  calc _ = 𝟙 lr ⊗≫ lr ◁ ν.inv ⊗≫ η.hom ▷ ((lr ≫ p) ≫ q) ⊗≫ a ◁ ((a' ◁ ((TU.inv ≫ TU.hom) ▷ p)) ▷ q) ⊗≫
          η.inv ▷ ((lr ≫ p) ≫ q) ⊗≫ lr ◁ ν.hom ⊗≫ 𝟙 lr := by
        bicategory
    _ = 𝟙 lr ⊗≫ lr ◁ ν.inv ⊗≫ (η.hom ≫ η.inv) ▷ ((lr ≫ p) ≫ q) ⊗≫ lr ◁ ν.hom ⊗≫ 𝟙 lr := by
        rw [Iso.inv_hom_id]
        bicategory
    _ = 𝟙 lr ⊗≫ lr ◁ (ν.inv ≫ ν.hom) ⊗≫ 𝟙 lr := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory

/-- **The right chain of the unit core, with the square conjugated by the unit of `(a, a')`** (any bicategory; no hypothesis). -/
theorem unitCore_right_abs {C : Type u} [Bicategory.{w, v} C] {A IW W WI X1 W' W'I X2 : C}
    {lr : A ⟶ W} {a : A ⟶ IW} {a' : IW ⟶ A} {RW : WI ⟶ W} {c : A ⟶ X1} {d : X1 ⟶ W}
    {p : W ⟶ W'} {q : W' ⟶ W} {k : X1 ⟶ X2} {h : X2 ⟶ W'} {a2' : X2 ⟶ W'I} {a2 : W'I ⟶ X2} {q' : W'I ⟶ WI}
    {RW' : W'I ⟶ W'}
    (η : 𝟙 A ≅ a ≫ a') (TU : c ≫ d ≅ lr) (ν : p ≫ q ≅ 𝟙 W) (ε2 : a2' ≫ a2 ≅ 𝟙 X2) (ρ2 : RW' ≅ a2 ≫ h)
    (rq : q' ≫ RW ≅ RW' ≫ q) (nb : d ≫ p ≅ k ≫ h) :
    (TU.symm ≪⊗≫ whiskerLeftIso (c ≫ d) ν.symm ≪⊗≫ whiskerLeftIso c (whiskerRightIso nb q) ≪⊗≫
        whiskerLeftIso (c ≫ k) (whiskerRightIso ε2.symm (h ≫ q)) ≪⊗≫
        whiskerLeftIso (c ≫ k ≫ a2') (whiskerRightIso ρ2.symm q) ≪⊗≫ whiskerLeftIso (c ≫ k ≫ a2') rq.symm ≪⊗≫
        Iso.refl ((c ≫ k ≫ a2' ≫ q') ≫ RW)).hom =
      𝟙 lr ⊗≫ lr ◁ ν.inv ⊗≫ η.hom ▷ ((lr ≫ p) ≫ q) ⊗≫ a ◁ ((a' ◁ (TU.inv ▷ p ⊗≫ c ◁ nb.hom)) ▷ q) ⊗≫
        η.inv ▷ ((c ≫ k ≫ h) ≫ q) ⊗≫
        (c ≫ k) ◁ (ε2.inv ▷ (h ≫ q)) ⊗≫ (c ≫ k ≫ a2') ◁ (ρ2.inv ▷ q) ⊗≫ (c ≫ k ≫ a2') ◁ rq.inv ⊗≫
        𝟙 ((c ≫ k ≫ a2' ≫ q') ≫ RW) := by
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
  calc _ = 𝟙 lr ⊗≫ (lr ◁ ν.inv ≫ TU.inv ▷ (p ≫ q)) ⊗≫ c ◁ (nb.hom ▷ q) ⊗≫ (c ≫ k) ◁ (ε2.inv ▷ (h ≫ q)) ⊗≫
          (c ≫ k ≫ a2') ◁ (ρ2.inv ▷ q) ⊗≫ (c ≫ k ≫ a2') ◁ rq.inv ⊗≫ 𝟙 ((c ≫ k ≫ a2' ≫ q') ≫ RW) := by
        rw [whisker_exchange]
        bicategory
    _ = 𝟙 lr ⊗≫ lr ◁ ν.inv ⊗≫
          (η.hom ▷ (lr ≫ p) ≫ (a ≫ a') ◁ (TU.inv ▷ p ⊗≫ c ◁ nb.hom) ≫ η.inv ▷ (c ≫ k ≫ h)) ▷ q ⊗≫
          (c ≫ k) ◁ (ε2.inv ▷ (h ≫ q)) ⊗≫ (c ≫ k ≫ a2') ◁ (ρ2.inv ▷ q) ⊗≫ (c ≫ k ≫ a2') ◁ rq.inv ⊗≫
          𝟙 ((c ≫ k ≫ a2' ≫ q') ≫ RW) := by
        rw [← whisker_exchange_assoc, hom_inv_whiskerRight, Category.comp_id]
        bicategory
    _ = _ := by
        bicategory

/-- **The left chain of the unit core is the pasting of the split chain** (any bicategory; no hypothesis on the square). `hRN`: the
right unitor is pseudonatural at the counit `ν` (hom form); `hT`: the left triangle identity of `(a2, a2')`. -/
theorem unitCore_split_abs {C : Type u} [Bicategory.{w, v} C] {A IW W WI X1 Y1 Y2 W' W'I X2 : C}
    {lr : A ⟶ W} {a : A ⟶ IW} {a' : IW ⟶ A} {LW : IW ⟶ W} {bW : IW ⟶ WI} {RW : WI ⟶ W} {c : A ⟶ X1}
    {p : W ⟶ W'} {q : W' ⟶ W} {k : X1 ⟶ X2} {h : X2 ⟶ W'} {a2' : X2 ⟶ W'I} {a2 : W'I ⟶ X2} {q' : W'I ⟶ WI}
    {p' : WI ⟶ W'I} {RW' : W'I ⟶ W'} {m₁ : X1 ⟶ Y1} {m₂ : Y1 ⟶ Y2} {m₃ : Y2 ⟶ WI}
    {η : 𝟙 A ≅ a ≫ a'} {Lam : a' ≫ lr ≅ LW} {uW : bW ≫ RW ≅ LW}
    {HR : bW ≅ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃} {HS : k ≅ m₁ ≫ m₂ ≫ m₃ ≫ p' ≫ a2} {NU : p' ≫ q' ≅ 𝟙 WI} {ν : p ≫ q ≅ 𝟙 W}
    {η2 : 𝟙 W'I ≅ a2 ≫ a2'} {ε2 : a2' ≫ a2 ≅ 𝟙 X2} {ρ2 : RW' ≅ a2 ≫ h} {rp : p' ≫ RW' ≅ RW ≫ p}
    {rq : q' ≫ RW ≅ RW' ≫ q}
    (hRN : NU.hom ▷ RW = (α_ p' q' RW).hom ≫ p' ◁ rq.hom ≫ (α_ p' RW' q).inv ≫ rp.hom ▷ q ≫ (α_ RW p q).hom ≫
      RW ◁ ν.hom ≫ (ρ_ RW).hom ≫ (λ_ RW).inv)
    (hT : η2.hom ▷ a2 ≫ (α_ a2 a2' a2).hom ≫ a2 ◁ ε2.hom = (λ_ a2).hom ≫ (ρ_ a2).inv) :
    (Iso.refl lr ≪⊗≫ whiskerRightIso η lr ≪⊗≫ whiskerLeftIso a Lam ≪⊗≫ whiskerLeftIso a uW.symm ≪⊗≫
        whiskerLeftIso a (whiskerRightIso HR RW) ≪⊗≫
        whiskerLeftIso (a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) (whiskerRightIso NU.symm RW) ≪⊗≫
        whiskerLeftIso (a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p') (whiskerRightIso η2 (q' ≫ RW)) ≪⊗≫
        whiskerLeftIso (a ≫ a' ≫ c) (whiskerRightIso HS.symm (a2' ≫ q' ≫ RW)) ≪⊗≫
        whiskerRightIso η.symm (c ≫ k ≫ a2' ≫ q' ≫ RW) ≪⊗≫ Iso.refl ((c ≫ k ≫ a2' ≫ q') ≫ RW)).hom =
      𝟙 lr ⊗≫ lr ◁ ν.inv ⊗≫ η.hom ▷ ((lr ≫ p) ≫ q) ⊗≫
        a ◁ ((𝟙 (a' ≫ lr ≫ p) ⊗≫ Lam.hom ▷ p ⊗≫ uW.inv ▷ p ⊗≫ HR.hom ▷ (RW ≫ p) ⊗≫
          (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ◁ rp.inv ⊗≫ (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p') ◁ ρ2.hom ⊗≫ (a' ≫ c) ◁ (HS.inv ▷ h) ⊗≫
          𝟙 (a' ≫ c ≫ k ≫ h)) ▷ q) ⊗≫
        η.inv ▷ ((c ≫ k ≫ h) ≫ q) ⊗≫
        (c ≫ k) ◁ (ε2.inv ▷ (h ≫ q)) ⊗≫ (c ≫ k ≫ a2') ◁ (ρ2.inv ▷ q) ⊗≫ (c ≫ k ≫ a2') ◁ rq.inv ⊗≫
        𝟙 ((c ≫ k ≫ a2' ≫ q') ≫ RW) := by
  have hΨ := unitCore_mid (h := h) (ρ2 := ρ2) hRN hT
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
  symm
  calc _ = 𝟙 lr ⊗≫ (lr ◁ ν.inv ≫
            (𝟙 lr ⊗≫ η.hom ▷ lr ⊗≫ a ◁ Lam.hom ⊗≫ a ◁ uW.inv ⊗≫ a ◁ (HR.hom ▷ RW) ⊗≫
              𝟙 ((a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ≫ RW)) ▷ (p ≫ q)) ⊗≫
          (a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ◁ (rp.inv ▷ q) ⊗≫ (a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p') ◁ (ρ2.hom ▷ q) ⊗≫
          (a ≫ a' ≫ c) ◁ (HS.inv ▷ (h ≫ q)) ⊗≫ η.inv ▷ ((c ≫ k ≫ h) ≫ q) ⊗≫
          (c ≫ k) ◁ (ε2.inv ▷ (h ≫ q)) ⊗≫ (c ≫ k ≫ a2') ◁ (ρ2.inv ▷ q) ⊗≫ (c ≫ k ≫ a2') ◁ rq.inv ⊗≫
          𝟙 ((c ≫ k ≫ a2' ≫ q') ≫ RW) := by
        bicategory
    _ = 𝟙 lr ⊗≫ ((𝟙 lr ⊗≫ η.hom ▷ lr ⊗≫ a ◁ Lam.hom ⊗≫ a ◁ uW.inv ⊗≫ a ◁ (HR.hom ▷ RW) ⊗≫
              𝟙 ((a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ≫ RW)) ▷ 𝟙 W ≫
            ((a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ≫ RW) ◁ ν.inv) ⊗≫
          (a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ◁ (rp.inv ▷ q) ⊗≫ (a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p') ◁ (ρ2.hom ▷ q) ⊗≫
          (a ≫ a' ≫ c) ◁ (HS.inv ▷ (h ≫ q)) ⊗≫ η.inv ▷ ((c ≫ k ≫ h) ≫ q) ⊗≫
          (c ≫ k) ◁ (ε2.inv ▷ (h ≫ q)) ⊗≫ (c ≫ k ≫ a2') ◁ (ρ2.inv ▷ q) ⊗≫ (c ≫ k ≫ a2') ◁ rq.inv ⊗≫
          𝟙 ((c ≫ k ≫ a2' ≫ q') ≫ RW) := by
        rw [← whisker_exchange]
    _ = 𝟙 lr ⊗≫ η.hom ▷ lr ⊗≫ a ◁ Lam.hom ⊗≫ a ◁ uW.inv ⊗≫ a ◁ (HR.hom ▷ RW) ⊗≫
          (a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ◁ (RW ◁ ν.inv) ⊗≫ (a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ◁ (rp.inv ▷ q) ⊗≫
          (a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p') ◁ (ρ2.hom ▷ q) ⊗≫
          ((𝟙 (a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p' ≫ a2) ⊗≫ (a ≫ a' ≫ c) ◁ HS.inv ⊗≫ η.inv ▷ (c ≫ k) ⊗≫ 𝟙 (c ≫ k)) ▷ (h ≫ q) ≫
            (c ≫ k) ◁ (𝟙 (h ≫ q) ⊗≫ ε2.inv ▷ (h ≫ q) ⊗≫ a2' ◁ (ρ2.inv ▷ q) ⊗≫ a2' ◁ rq.inv ⊗≫ 𝟙 (a2' ≫ q' ≫ RW))) ⊗≫
          𝟙 ((c ≫ k ≫ a2' ≫ q') ≫ RW) := by
        bicategory
    _ = 𝟙 lr ⊗≫ η.hom ▷ lr ⊗≫ a ◁ Lam.hom ⊗≫ a ◁ uW.inv ⊗≫ a ◁ (HR.hom ▷ RW) ⊗≫
          (a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ◁ (RW ◁ ν.inv) ⊗≫ (a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ◁ (rp.inv ▷ q) ⊗≫
          (a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p') ◁ (ρ2.hom ▷ q) ⊗≫
          ((a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p' ≫ a2) ◁
              (𝟙 (h ≫ q) ⊗≫ ε2.inv ▷ (h ≫ q) ⊗≫ a2' ◁ (ρ2.inv ▷ q) ⊗≫ a2' ◁ rq.inv ⊗≫ 𝟙 (a2' ≫ q' ≫ RW)) ≫
            (𝟙 (a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p' ≫ a2) ⊗≫ (a ≫ a' ≫ c) ◁ HS.inv ⊗≫ η.inv ▷ (c ≫ k) ⊗≫ 𝟙 (c ≫ k)) ▷
              (a2' ≫ q' ≫ RW)) ⊗≫
          𝟙 ((c ≫ k ≫ a2' ≫ q') ≫ RW) := by
        rw [← whisker_exchange]
    _ = 𝟙 lr ⊗≫ η.hom ▷ lr ⊗≫ a ◁ Lam.hom ⊗≫ a ◁ uW.inv ⊗≫ a ◁ (HR.hom ▷ RW) ⊗≫
          (a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ◁
            (𝟙 RW ⊗≫ RW ◁ ν.inv ⊗≫ rp.inv ▷ q ⊗≫ p' ◁ (ρ2.hom ▷ q) ⊗≫
              (p' ≫ a2) ◁ (ε2.inv ▷ (h ≫ q) ⊗≫ a2' ◁ (ρ2.inv ▷ q) ⊗≫ a2' ◁ rq.inv) ⊗≫ 𝟙 (p' ≫ a2 ≫ a2' ≫ q' ≫ RW)) ⊗≫
          (a ≫ a' ≫ c) ◁ (HS.inv ▷ (a2' ≫ q' ≫ RW)) ⊗≫ η.inv ▷ (c ≫ k ≫ a2' ≫ q' ≫ RW) ⊗≫
          𝟙 ((c ≫ k ≫ a2' ≫ q') ≫ RW) := by
        bicategory
    _ = 𝟙 lr ⊗≫ η.hom ▷ lr ⊗≫ a ◁ Lam.hom ⊗≫ a ◁ uW.inv ⊗≫ a ◁ (HR.hom ▷ RW) ⊗≫
          (a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ◁
            ((λ_ RW).inv ≫ NU.inv ▷ RW ⊗≫ p' ◁ (η2.hom ▷ (q' ≫ RW)) ⊗≫ 𝟙 (p' ≫ a2 ≫ a2' ≫ q' ≫ RW)) ⊗≫
          (a ≫ a' ≫ c) ◁ (HS.inv ▷ (a2' ≫ q' ≫ RW)) ⊗≫ η.inv ▷ (c ≫ k ≫ a2' ≫ q' ≫ RW) ⊗≫
          𝟙 ((c ≫ k ≫ a2' ≫ q') ≫ RW) := by
        rw [hΨ]
    _ = _ := by
        bicategory

/-- **The unit core up to a defect, abstractly** (any bicategory; one letter per cell). `hL`: the square `nb` behind `a' ≫ c` is the
automorphism `D` followed by the split chain `TU`, `Lam`, `uW⁻¹`, `HR`, `rp⁻¹`, `ρ2`, `HS⁻¹`. Then the right chain is `D` read on the
letter `lr`, followed by the left chain. -/
theorem unitCore_defect_abs {C : Type u} [Bicategory.{w, v} C] {A IW W WI X1 Y1 Y2 W' W'I X2 : C}
    {lr : A ⟶ W} {a : A ⟶ IW} {a' : IW ⟶ A} {LW : IW ⟶ W} {bW : IW ⟶ WI} {RW : WI ⟶ W} {c : A ⟶ X1} {d : X1 ⟶ W}
    {p : W ⟶ W'} {q : W' ⟶ W} {k : X1 ⟶ X2} {h : X2 ⟶ W'} {a2' : X2 ⟶ W'I} {a2 : W'I ⟶ X2} {q' : W'I ⟶ WI}
    {p' : WI ⟶ W'I} {RW' : W'I ⟶ W'} {m₁ : X1 ⟶ Y1} {m₂ : Y1 ⟶ Y2} {m₃ : Y2 ⟶ WI}
    {η : 𝟙 A ≅ a ≫ a'} {Lam : a' ≫ lr ≅ LW} {uW : bW ≫ RW ≅ LW} {TU : c ≫ d ≅ lr}
    {HR : bW ≅ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃} {HS : k ≅ m₁ ≫ m₂ ≫ m₃ ≫ p' ≫ a2} {NU : p' ≫ q' ≅ 𝟙 WI} {ν : p ≫ q ≅ 𝟙 W}
    {η2 : 𝟙 W'I ≅ a2 ≫ a2'} {ε2 : a2' ≫ a2 ≅ 𝟙 X2} {ρ2 : RW' ≅ a2 ≫ h} {rp : p' ≫ RW' ≅ RW ≫ p}
    {rq : q' ≫ RW ≅ RW' ≫ q} {nb : d ≫ p ≅ k ≫ h} {D : (a' ≫ c) ≫ (d ≫ p) ≅ (a' ≫ c) ≫ (d ≫ p)}
    (hL : whiskerLeftIso (a' ≫ c) nb = D ≪≫
      (Iso.refl ((a' ≫ c) ≫ (d ≫ p)) ≪⊗≫ whiskerLeftIso a' (whiskerRightIso TU p) ≪⊗≫ whiskerRightIso Lam p ≪⊗≫
        whiskerRightIso uW.symm p ≪⊗≫ whiskerRightIso HR (RW ≫ p) ≪⊗≫
        whiskerLeftIso (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) rp.symm ≪⊗≫ whiskerLeftIso (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p') ρ2 ≪⊗≫
        whiskerLeftIso (a' ≫ c) (whiskerRightIso HS.symm h) ≪⊗≫ Iso.refl ((a' ≫ c) ≫ (k ≫ h))))
    (hRN : NU.hom ▷ RW = (α_ p' q' RW).hom ≫ p' ◁ rq.hom ≫ (α_ p' RW' q).inv ≫ rp.hom ▷ q ≫ (α_ RW p q).hom ≫
      RW ◁ ν.hom ≫ (ρ_ RW).hom ≫ (λ_ RW).inv)
    (hT : η2.hom ▷ a2 ≫ (α_ a2 a2' a2).hom ≫ a2 ◁ ε2.hom = (λ_ a2).hom ≫ (ρ_ a2).inv) :
    TU.symm ≪⊗≫ whiskerLeftIso (c ≫ d) ν.symm ≪⊗≫ whiskerLeftIso c (whiskerRightIso nb q) ≪⊗≫
        whiskerLeftIso (c ≫ k) (whiskerRightIso ε2.symm (h ≫ q)) ≪⊗≫
        whiskerLeftIso (c ≫ k ≫ a2') (whiskerRightIso ρ2.symm q) ≪⊗≫ whiskerLeftIso (c ≫ k ≫ a2') rq.symm ≪⊗≫
        Iso.refl ((c ≫ k ≫ a2' ≫ q') ≫ RW) =
      unitCoreDefectAbs η TU ν D ≪≫
        (Iso.refl lr ≪⊗≫ whiskerRightIso η lr ≪⊗≫ whiskerLeftIso a Lam ≪⊗≫ whiskerLeftIso a uW.symm ≪⊗≫
          whiskerLeftIso a (whiskerRightIso HR RW) ≪⊗≫
          whiskerLeftIso (a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) (whiskerRightIso NU.symm RW) ≪⊗≫
          whiskerLeftIso (a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p') (whiskerRightIso η2 (q' ≫ RW)) ≪⊗≫
          whiskerLeftIso (a ≫ a' ≫ c) (whiskerRightIso HS.symm (a2' ≫ q' ≫ RW)) ≪⊗≫
          whiskerRightIso η.symm (c ≫ k ≫ a2' ≫ q' ≫ RW) ≪⊗≫ Iso.refl ((c ≫ k ≫ a2' ≫ q') ≫ RW)) := by
  have hA := unitCore_right_abs η TU ν ε2 ρ2 rq nb
  have hB := unitCore_split_abs (lr := lr) (a := a) (a' := a') (c := c) (k := k) (h := h) (η := η) (Lam := Lam) (uW := uW)
    (HR := HR) (HS := HS) (η2 := η2) (ε2 := ε2) (ρ2 := ρ2) hRN hT
  have hL' := congrArg Iso.hom hL
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp] at hL'
  have hL₁ : (a' ≫ c) ◁ nb.hom = D.hom ≫
      (𝟙 ((a' ≫ c) ≫ (d ≫ p)) ⊗≫ a' ◁ (TU.hom ▷ p) ⊗≫ Lam.hom ▷ p ⊗≫ uW.inv ▷ p ⊗≫ HR.hom ▷ (RW ≫ p) ⊗≫
        (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ◁ rp.inv ⊗≫ (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p') ◁ ρ2.hom ⊗≫ (a' ≫ c) ◁ (HS.inv ▷ h) ⊗≫
        𝟙 ((a' ≫ c) ≫ (k ≫ h))) := by
    rw [hL']
    bicategory
  have hL₂ : a' ◁ (TU.inv ▷ p ⊗≫ c ◁ nb.hom) =
      (a' ◁ (TU.inv ▷ p) ⊗≫ D.hom ⊗≫ a' ◁ (TU.hom ▷ p) ⊗≫ 𝟙 (a' ≫ lr ≫ p)) ≫
        (𝟙 (a' ≫ lr ≫ p) ⊗≫ Lam.hom ▷ p ⊗≫ uW.inv ▷ p ⊗≫ HR.hom ▷ (RW ≫ p) ⊗≫ (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ◁ rp.inv ⊗≫
          (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p') ◁ ρ2.hom ⊗≫ (a' ≫ c) ◁ (HS.inv ▷ h) ⊗≫ 𝟙 (a' ≫ c ≫ k ≫ h)) := by
    calc a' ◁ (TU.inv ▷ p ⊗≫ c ◁ nb.hom)
        = a' ◁ (TU.inv ▷ p) ⊗≫ (a' ≫ c) ◁ nb.hom ⊗≫ 𝟙 (a' ≫ c ≫ k ≫ h) := by
          bicategory
      _ = a' ◁ (TU.inv ▷ p) ⊗≫ (D.hom ≫
            (𝟙 ((a' ≫ c) ≫ (d ≫ p)) ⊗≫ a' ◁ (TU.hom ▷ p) ⊗≫ Lam.hom ▷ p ⊗≫ uW.inv ▷ p ⊗≫ HR.hom ▷ (RW ≫ p) ⊗≫
              (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ◁ rp.inv ⊗≫ (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p') ◁ ρ2.hom ⊗≫ (a' ≫ c) ◁ (HS.inv ▷ h) ⊗≫
              𝟙 ((a' ≫ c) ≫ (k ≫ h)))) ⊗≫ 𝟙 (a' ≫ c ≫ k ≫ h) := by
          rw [hL₁]
      _ = _ := by
          bicategory
  apply Iso.ext
  rw [Iso.trans_hom, hA, hB, hL₂]
  simp only [unitCoreDefectAbs, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    bicategoricalIsoComp]
  symm
  calc _ = 𝟙 lr ⊗≫ lr ◁ ν.inv ⊗≫ η.hom ▷ ((lr ≫ p) ≫ q) ⊗≫
          a ◁ ((a' ◁ (TU.inv ▷ p) ⊗≫ D.hom ⊗≫ a' ◁ (TU.hom ▷ p) ⊗≫ 𝟙 (a' ≫ lr ≫ p)) ▷ q) ⊗≫
          η.inv ▷ ((lr ≫ p) ≫ q) ⊗≫ lr ◁ (ν.hom ≫ ν.inv) ⊗≫ η.hom ▷ ((lr ≫ p) ≫ q) ⊗≫
          a ◁ ((𝟙 (a' ≫ lr ≫ p) ⊗≫ Lam.hom ▷ p ⊗≫ uW.inv ▷ p ⊗≫ HR.hom ▷ (RW ≫ p) ⊗≫
            (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ◁ rp.inv ⊗≫ (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p') ◁ ρ2.hom ⊗≫ (a' ≫ c) ◁ (HS.inv ▷ h) ⊗≫
            𝟙 (a' ≫ c ≫ k ≫ h)) ▷ q) ⊗≫
          η.inv ▷ ((c ≫ k ≫ h) ≫ q) ⊗≫
          (c ≫ k) ◁ (ε2.inv ▷ (h ≫ q)) ⊗≫ (c ≫ k ≫ a2') ◁ (ρ2.inv ▷ q) ⊗≫ (c ≫ k ≫ a2') ◁ rq.inv ⊗≫
          𝟙 ((c ≫ k ≫ a2' ≫ q') ≫ RW) := by
        bicategory
    _ = 𝟙 lr ⊗≫ lr ◁ ν.inv ⊗≫ η.hom ▷ ((lr ≫ p) ≫ q) ⊗≫
          a ◁ ((a' ◁ (TU.inv ▷ p) ⊗≫ D.hom ⊗≫ a' ◁ (TU.hom ▷ p) ⊗≫ 𝟙 (a' ≫ lr ≫ p)) ▷ q) ⊗≫
          (η.inv ≫ η.hom) ▷ ((lr ≫ p) ≫ q) ⊗≫
          a ◁ ((𝟙 (a' ≫ lr ≫ p) ⊗≫ Lam.hom ▷ p ⊗≫ uW.inv ▷ p ⊗≫ HR.hom ▷ (RW ≫ p) ⊗≫
            (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ◁ rp.inv ⊗≫ (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p') ◁ ρ2.hom ⊗≫ (a' ≫ c) ◁ (HS.inv ▷ h) ⊗≫
            𝟙 (a' ≫ c ≫ k ≫ h)) ▷ q) ⊗≫
          η.inv ▷ ((c ≫ k ≫ h) ≫ q) ⊗≫
          (c ≫ k) ◁ (ε2.inv ▷ (h ≫ q)) ⊗≫ (c ≫ k ≫ a2') ◁ (ρ2.inv ▷ q) ⊗≫ (c ≫ k ≫ a2') ◁ rq.inv ⊗≫
          𝟙 ((c ≫ k ≫ a2' ≫ q') ≫ RW) := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

noncomputable section

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The defect of `u` at `R ⊗ R'`, read on the source letter `L_R ⊗ U_{R'}` of the unit core of the sink square at `χ`.** The cell
`unitUTensorDefectAtRunitTensor R R'` — the automorphism of `(a•_{I,R,R'} ⊙ (b_{I,R} ⊗ U_{R'})) ⊙ ((R_R ⊗ U_{R'}) ⊙ b_{R,R'})` by which the whiskered
square `braidNat (runit R) (𝟙 R')` differs from its split chain — conjugated by `u_R ⊗ U_{R'}` (`trComp₂₁ (braidUnitUIso R) R'`, to
read `(b_{I,R} ⊗ U_{R'}) ⊙ (R_R ⊗ U_{R'})` as `L_R ⊗ U_{R'}`), whiskered by `b_{R',R}` behind and by `a_{I,R,R'}` in front, and conjugated
by `ν_{R,R'}⁻¹` behind the letter and the unit of `a_{I,R,R'}` in front of it. Explicit: not the ratio of the two sides of the core.
With the hypothesis `BraidNatRunitTensorWeak R R'` it is the identity. Syllepsis: `ν_{R,R'}⁻¹`, `ν_{R,R'}` (a conjugation). -/
def sinkChiUnitDefect (R R' : B) : lunit R ⊗ₘ 𝟙 R' ≅ lunit R ⊗ₘ 𝟙 R' :=
  unitCoreDefectAbs (assocUnit (unitObj B) R R') (trComp₂₁ (braidUnitUIso R) R') (syllepsis R R')
    (unitUTensorDefectAtRunitTensor R R')

/-- With the hypothesis `BraidNatRunitTensorWeak R R'` the defect of the unit core is the identity. -/
theorem sinkChiUnitDefect_eq_refl_of_runitTensor (R R' : B) (h : BraidNatRunitTensorWeak R R') :
    sinkChiUnitDefect R R' = Iso.refl (lunit R ⊗ₘ 𝟙 R') := by
  unfold sinkChiUnitDefect
  rw [unitUTensorDefectAtRunitTensor_eq_refl_of_runitTensor R R' h]
  exact unitCoreDefectAbs_refl _ _ _

/-- **The unit core of the sink square at `χ` up to its defect — NO hypothesis** (the form the calc gives): the right chain of the
core is the defect cell followed by the left chain. The whiskered square is rewritten by `braidNatRunitTensor_defect_form R R'`. -/
theorem sinkChiUnitCore_defect_rhs (R R' : B) :
    sinkChiUnitRhs R R' = sinkChiUnitDefect R R' ≪≫ sinkChiUnitLhs R R' := by
  unfold sinkChiUnitDefect
  refine Eq.trans ?_ ((unitCore_defect_abs (η := assocUnit (unitObj B) R R') (Lam := leftTwoUnitorAssocInv R R')
    (uW := braidUnitUIso (R ⊗ R')) (TU := trComp₂₁ (braidUnitUIso R) R') (HR := hexRVar₁ (unitObj B) R R')
    (HS := hexSVar₁ R (unitObj B) R') (NU := whiskerRightEquivCounit (syllepsis R R') (unitObj B)) (ν := syllepsis R R')
    (η2 := assocUnit R' R (unitObj B)) (ε2 := assocCounit R' R (unitObj B)) (ρ2 := rightTwoUnitor R' R)
    (rp := runitNat (braid R R')) (rq := runitNat (braid R' R)) (nb := braidNat (runit R) (𝟙 R'))
    (D := unitUTensorDefectAtRunitTensor R R')
    ?_ (runit_whiskerRightEquivCounit (syllepsis R R')) (assocUnit_assocCounit_left R' R (unitObj B))).trans ?_)
  · apply Iso.ext
    simp only [sinkChiUnitRhs, chiTail, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, bicategoricalIsoComp]
  · rw [braidNatRunitTensor_defect_form R R']
    refine congrArg (fun x => unitUTensorDefectAtRunitTensor R R' ≪≫ x) ?_
    apply Iso.ext
    simp only [braidNatRunitTensorSplitW, leftTwoUnitorAssocInv, varTgtFirst, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
  · refine congrArg (fun x => unitCoreDefectAbs (assocUnit (unitObj B) R R') (trComp₂₁ (braidUnitUIso R) R')
      (syllepsis R R') (unitUTensorDefectAtRunitTensor R R') ≪≫ x) ?_
    apply Iso.ext
    simp only [sinkChiUnitLhs, chiStep, chiBlock, chiTail, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory

/-- **The unit core up to its defect, read from the left side — NO hypothesis**: the left chain of the core is the INVERSE of the
defect cell followed by the right chain. With `BraidNatRunitTensorWeak R R'` (`sinkChiUnitDefect_eq_refl_of_runitTensor`) this is
`SinkChiUnitCore R R'`. -/
theorem sinkChiUnitCore_defect (R R' : B) :
    sinkChiUnitLhs R R' = (sinkChiUnitDefect R R').symm ≪≫ sinkChiUnitRhs R R' := by
  rw [sinkChiUnitCore_defect_rhs R R', ← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]

end

end BraidedMonoidalBicategory

end Cattrace
