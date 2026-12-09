import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct

/-!
# The unit core of the sink square at `χ` from the combined unit leaf: `sinkChiUnitCore_of_runitTensor`

Four theorems, proved, no `sorry` (proved by SHEAF G4 hand UG, 2026-12-02): `Cattrace.unitCore_mid` and `Cattrace.unitCore_abs` for any bicategory,
`Cattrace.MonoidalBicategory.runit_whiskerRightEquivCounit` over a weak monoidal bicategory, `sinkChiUnitCore_of_runitTensor` in the namespace
`Cattrace.BraidedMonoidalBicategory` over a symmetric weak monoidal bicategory. Two 0-cells `R`, `R'`, no 1-cell. Notation: `I` is the unit 0-cell,
`U_X` the identity 1-cell of `X`, `a`, `a•` the associator and its adjoint inverse, `b` the braiding and `b_{(f,g)} = braidNat f g` its
pseudonaturality cell, `lunit`, `runit` the unitors, `u_X = braidUnitUIso X : b_{I,X} ⊙ runit X ≅ lunit X` the unit cell of the braiding
(`Cattrace.Bicategory.Monoidal.BraidingUnit`), `ν` the syllepsis, `⊙` composition in diagrammatic order.

**The letters.** (S3) is the name of the proposition `SinkChiUnitCore R R'` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells`, the unit core of the sink square at `χ` ((N-χ), the proposition
`SinkChiSquare e f` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi`): `sinkChiUnitLhs R R' = sinkChiUnitRhs R R'`, two
2-isomorphisms from `lunit R ⊗ U_{R'}` — the first through `u_{R⊗R'}⁻¹` and `chiStep I R R'`, the second through `(u_R ⊗ U_{R'})⁻¹` and `ν_{R,R'}⁻¹`.
The declaration docstrings use these names.

* `Cattrace.unitCore_mid` (any bicategory) — the part with the syllepsis, on free letters: from `hRN` (a cell `NU` in front of a 1-cell `RW` is the
  pasting of two squares `rq`, `rp` and a counit `ν` behind it) and `hT` (the left triangle identity of a pair `η2`, `ε2`).
* `Cattrace.unitCore_abs` (any bicategory; one letter per cell) — the unit core on free letters, from `hL` (the leaf in its stated form: a square `nb`
  behind `a' ⊙ c` written as a chain of seven cells), `hRN` and `hT` as above.
* `Cattrace.MonoidalBicategory.runit_whiskerRightEquivCounit ε`, for `ε : s' ⊙ s ≅ 𝟙` — the right unitor is pseudonatural at a whiskered counit:
  `whiskerRightEquivCounit ε I` in front of `runit Z` is the pasting of `runitNat s`, `runitNat s'` and `ε` behind `runit Z`. Proof: the landed
  `runitNat_natural` (`Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`), `runitNat_comp_hom`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp`) and `runitNat_id` (`Cattrace.Bicategory.Monoidal.SlotRemovalSteps`).
* `sinkChiUnitCore_of_runitTensor R R' hleaf : SinkChiUnitCore R R'`, for `hleaf : BraidNatRunitTensorWeak R R'` — (S3) from the combined unit leaf
  `BraidNatRunitTensorWeak R R'`, a proposition of `Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor`. Proof: `unitCore_abs` with `hL` the
  hypothesis `hleaf` (its statement unfolded, with `braidNatRunitTensorSplitW` of the same module), `hRN` the theorem
  `runit_whiskerRightEquivCounit (syllepsis R R')` and `hT` the landed triangle identity `assocUnit_assocCounit_left R' R I`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles`); the cells passed are the unit of `a_{I,R,R'}`,
  `leftTwoUnitorAssocInv R R'`, `u_{R⊗R'}`, `trComp₂₁ (braidUnitUIso R) R'`, `hexRVar₁ I R R'`, `hexSVar₁ R I R'`, the syllepsis `ν_{R,R'}` and its
  whiskered counit, the unit and the counit of `a_{R',R,I}`, `rightTwoUnitor R' R`, the squares `runitNat` of the two braidings and
  `braidNat (runit R) (𝟙 R')`; the ends are matched by unfolding the definitions and coherence.

**The class.** `sinkChiUnitCore_of_runitTensor` binds `SymmetricMonoidalBicategoryWeak B`; `runit_whiskerRightEquivCounit` binds `MonoidalBicategoryWeak B`;
the two abstract lemmas are stated for any bicategory. The leaf is a HYPOTHESIS of the theorem; besides it the proof uses the three landed facts of
the right unitor and the one triangle identity named above.

**Source.** No document states them; the proposition (S3) is that of `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells`,
unchanged.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-- **The `ν`-part of the unit core, abstractly.** `hRN`: the right unitor is pseudonatural at the counit `ν` (hom form); `hT`: the left
triangle identity of `(a2, a2')`. -/
theorem unitCore_mid {C : Type u} [Bicategory.{w, v} C] {W W' WI W'I X2 : C} {p : W ⟶ W'} {q : W' ⟶ W} {p' : WI ⟶ W'I}
    {q' : W'I ⟶ WI} {RW : WI ⟶ W} {RW' : W'I ⟶ W'} {a2 : W'I ⟶ X2} {a2' : X2 ⟶ W'I} {h : X2 ⟶ W'}
    {ν : p ≫ q ≅ 𝟙 W} {NU : p' ≫ q' ≅ 𝟙 WI} {rp : p' ≫ RW' ≅ RW ≫ p} {rq : q' ≫ RW ≅ RW' ≫ q} {ρ2 : RW' ≅ a2 ≫ h}
    {η2 : 𝟙 W'I ≅ a2 ≫ a2'} {ε2 : a2' ≫ a2 ≅ 𝟙 X2}
    (hRN : NU.hom ▷ RW = (α_ p' q' RW).hom ≫ p' ◁ rq.hom ≫ (α_ p' RW' q).inv ≫ rp.hom ▷ q ≫ (α_ RW p q).hom ≫
      RW ◁ ν.hom ≫ (ρ_ RW).hom ≫ (λ_ RW).inv)
    (hT : η2.hom ▷ a2 ≫ (α_ a2 a2' a2).hom ≫ a2 ◁ ε2.hom = (λ_ a2).hom ≫ (ρ_ a2).inv) :
    𝟙 RW ⊗≫ RW ◁ ν.inv ⊗≫ rp.inv ▷ q ⊗≫ p' ◁ (ρ2.hom ▷ q) ⊗≫
        (p' ≫ a2) ◁ (ε2.inv ▷ (h ≫ q) ⊗≫ a2' ◁ (ρ2.inv ▷ q) ⊗≫ a2' ◁ rq.inv) ⊗≫ 𝟙 (p' ≫ a2 ≫ a2' ≫ q' ≫ RW) =
      (λ_ RW).inv ≫ NU.inv ▷ RW ⊗≫ p' ◁ (η2.hom ▷ (q' ≫ RW)) ⊗≫ 𝟙 (p' ≫ a2 ≫ a2' ≫ q' ≫ RW) := by
  have hT' : a2 ◁ ε2.inv = (ρ_ a2).hom ≫ (λ_ a2).inv ≫ η2.hom ▷ a2 ≫ (α_ a2 a2' a2).hom := by
    rw [← cancel_mono (a2 ◁ ε2.hom)]
    simp only [Category.assoc]
    rw [hT, whiskerLeft_inv_hom]
    simp
  have hRN' : NU.inv ▷ RW = (λ_ RW).hom ≫ (ρ_ RW).inv ≫ RW ◁ ν.inv ≫ (α_ RW p q).inv ≫ rp.inv ▷ q ≫ (α_ p' RW' q).hom ≫
      p' ◁ rq.inv ≫ (α_ p' q' RW).inv := by
    rw [← cancel_epi (NU.hom ▷ RW), hom_inv_whiskerRight, hRN]
    simp
  calc _ = 𝟙 RW ⊗≫ RW ◁ ν.inv ⊗≫ rp.inv ▷ q ⊗≫ p' ◁ (ρ2.hom ▷ q) ⊗≫ p' ◁ ((a2 ◁ ε2.inv) ▷ (h ≫ q)) ⊗≫
          (p' ≫ a2 ≫ a2') ◁ (ρ2.inv ▷ q) ⊗≫ (p' ≫ a2 ≫ a2') ◁ rq.inv ⊗≫ 𝟙 (p' ≫ a2 ≫ a2' ≫ q' ≫ RW) := by
        bicategory
    _ = 𝟙 RW ⊗≫ RW ◁ ν.inv ⊗≫ rp.inv ▷ q ⊗≫ p' ◁ (ρ2.hom ▷ q) ⊗≫
          p' ◁ (((ρ_ a2).hom ≫ (λ_ a2).inv ≫ η2.hom ▷ a2 ≫ (α_ a2 a2' a2).hom) ▷ (h ≫ q)) ⊗≫
          (p' ≫ a2 ≫ a2') ◁ (ρ2.inv ▷ q) ⊗≫ (p' ≫ a2 ≫ a2') ◁ rq.inv ⊗≫ 𝟙 (p' ≫ a2 ≫ a2' ≫ q' ≫ RW) := by
        rw [hT']
    _ = 𝟙 RW ⊗≫ RW ◁ ν.inv ⊗≫ rp.inv ▷ q ⊗≫ p' ◁ (𝟙 W'I ◁ (ρ2.hom ▷ q) ≫ η2.hom ▷ ((a2 ≫ h) ≫ q)) ⊗≫
          (p' ≫ a2 ≫ a2') ◁ (ρ2.inv ▷ q) ⊗≫ (p' ≫ a2 ≫ a2') ◁ rq.inv ⊗≫ 𝟙 (p' ≫ a2 ≫ a2' ≫ q' ≫ RW) := by
        bicategory
    _ = 𝟙 RW ⊗≫ RW ◁ ν.inv ⊗≫ rp.inv ▷ q ⊗≫ p' ◁ (η2.hom ▷ (RW' ≫ q) ≫ (a2 ≫ a2') ◁ (ρ2.hom ▷ q)) ⊗≫
          (p' ≫ a2 ≫ a2') ◁ (ρ2.inv ▷ q) ⊗≫ (p' ≫ a2 ≫ a2') ◁ rq.inv ⊗≫ 𝟙 (p' ≫ a2 ≫ a2' ≫ q' ≫ RW) := by
        rw [whisker_exchange]
    _ = 𝟙 RW ⊗≫ RW ◁ ν.inv ⊗≫ rp.inv ▷ q ⊗≫ p' ◁ (η2.hom ▷ (RW' ≫ q)) ⊗≫
          (p' ≫ a2 ≫ a2') ◁ ((ρ2.hom ≫ ρ2.inv) ▷ q) ⊗≫ (p' ≫ a2 ≫ a2') ◁ rq.inv ⊗≫ 𝟙 (p' ≫ a2 ≫ a2' ≫ q' ≫ RW) := by
        bicategory
    _ = 𝟙 RW ⊗≫ RW ◁ ν.inv ⊗≫ rp.inv ▷ q ⊗≫ p' ◁ (η2.hom ▷ (RW' ≫ q) ≫ (a2 ≫ a2') ◁ rq.inv) ⊗≫
          𝟙 (p' ≫ a2 ≫ a2' ≫ q' ≫ RW) := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = 𝟙 RW ⊗≫ RW ◁ ν.inv ⊗≫ rp.inv ▷ q ⊗≫ p' ◁ (𝟙 W'I ◁ rq.inv ≫ η2.hom ▷ (q' ≫ RW)) ⊗≫
          𝟙 (p' ≫ a2 ≫ a2' ≫ q' ≫ RW) := by
        rw [← whisker_exchange]
    _ = (λ_ RW).inv ≫ ((λ_ RW).hom ≫ (ρ_ RW).inv ≫ RW ◁ ν.inv ≫ (α_ RW p q).inv ≫ rp.inv ▷ q ≫ (α_ p' RW' q).hom ≫
          p' ◁ rq.inv ≫ (α_ p' q' RW).inv) ⊗≫ p' ◁ (η2.hom ▷ (q' ≫ RW)) ⊗≫ 𝟙 (p' ≫ a2 ≫ a2' ≫ q' ≫ RW) := by
        bicategory
    _ = _ := by
        rw [← hRN']

/-- **The unit core from the combined leaf, abstractly** (any bicategory; one letter per cell). `hL` is the leaf in its stated
form: the square `nb` behind `a' ≫ c` is the chain `TU`, `Lam`, `uW⁻¹`, `HR`, `rp⁻¹`, `ρ2`, `HS⁻¹`. -/
theorem unitCore_abs {C : Type u} [Bicategory.{w, v} C] {A IW W WI X1 Y1 Y2 W' W'I X2 : C}
    {lr : A ⟶ W} {a : A ⟶ IW} {a' : IW ⟶ A} {LW : IW ⟶ W} {bW : IW ⟶ WI} {RW : WI ⟶ W} {c : A ⟶ X1} {d : X1 ⟶ W}
    {p : W ⟶ W'} {q : W' ⟶ W} {k : X1 ⟶ X2} {h : X2 ⟶ W'} {a2' : X2 ⟶ W'I} {a2 : W'I ⟶ X2} {q' : W'I ⟶ WI}
    {p' : WI ⟶ W'I} {RW' : W'I ⟶ W'} {m₁ : X1 ⟶ Y1} {m₂ : Y1 ⟶ Y2} {m₃ : Y2 ⟶ WI}
    {η : 𝟙 A ≅ a ≫ a'} {Lam : a' ≫ lr ≅ LW} {uW : bW ≫ RW ≅ LW} {TU : c ≫ d ≅ lr}
    {HR : bW ≅ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃} {HS : k ≅ m₁ ≫ m₂ ≫ m₃ ≫ p' ≫ a2} {NU : p' ≫ q' ≅ 𝟙 WI} {ν : p ≫ q ≅ 𝟙 W}
    {η2 : 𝟙 W'I ≅ a2 ≫ a2'} {ε2 : a2' ≫ a2 ≅ 𝟙 X2} {ρ2 : RW' ≅ a2 ≫ h} {rp : p' ≫ RW' ≅ RW ≫ p}
    {rq : q' ≫ RW ≅ RW' ≫ q} {nb : d ≫ p ≅ k ≫ h}
    (hL : whiskerLeftIso (a' ≫ c) nb =
      Iso.refl ((a' ≫ c) ≫ (d ≫ p)) ≪⊗≫ whiskerLeftIso a' (whiskerRightIso TU p) ≪⊗≫ whiskerRightIso Lam p ≪⊗≫
        whiskerRightIso uW.symm p ≪⊗≫ whiskerRightIso HR (RW ≫ p) ≪⊗≫
        whiskerLeftIso (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) rp.symm ≪⊗≫ whiskerLeftIso (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p') ρ2 ≪⊗≫
        whiskerLeftIso (a' ≫ c) (whiskerRightIso HS.symm h) ≪⊗≫ Iso.refl ((a' ≫ c) ≫ (k ≫ h)))
    (hRN : NU.hom ▷ RW = (α_ p' q' RW).hom ≫ p' ◁ rq.hom ≫ (α_ p' RW' q).inv ≫ rp.hom ▷ q ≫ (α_ RW p q).hom ≫
      RW ◁ ν.hom ≫ (ρ_ RW).hom ≫ (λ_ RW).inv)
    (hT : η2.hom ▷ a2 ≫ (α_ a2 a2' a2).hom ≫ a2 ◁ ε2.hom = (λ_ a2).hom ≫ (ρ_ a2).inv) :
    Iso.refl lr ≪⊗≫ whiskerRightIso η lr ≪⊗≫ whiskerLeftIso a Lam ≪⊗≫ whiskerLeftIso a uW.symm ≪⊗≫
        whiskerLeftIso a (whiskerRightIso HR RW) ≪⊗≫
        whiskerLeftIso (a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) (whiskerRightIso NU.symm RW) ≪⊗≫
        whiskerLeftIso (a ≫ a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p') (whiskerRightIso η2 (q' ≫ RW)) ≪⊗≫
        whiskerLeftIso (a ≫ a' ≫ c) (whiskerRightIso HS.symm (a2' ≫ q' ≫ RW)) ≪⊗≫
        whiskerRightIso η.symm (c ≫ k ≫ a2' ≫ q' ≫ RW) ≪⊗≫ Iso.refl ((c ≫ k ≫ a2' ≫ q') ≫ RW) =
      TU.symm ≪⊗≫ whiskerLeftIso (c ≫ d) ν.symm ≪⊗≫ whiskerLeftIso c (whiskerRightIso nb q) ≪⊗≫
        whiskerLeftIso (c ≫ k) (whiskerRightIso ε2.symm (h ≫ q)) ≪⊗≫
        whiskerLeftIso (c ≫ k ≫ a2') (whiskerRightIso ρ2.symm q) ≪⊗≫ whiskerLeftIso (c ≫ k ≫ a2') rq.symm ≪⊗≫
        Iso.refl ((c ≫ k ≫ a2' ≫ q') ≫ RW) := by
  have hΨ := unitCore_mid (h := h) (ρ2 := ρ2) hRN hT
  have hL' := congrArg Iso.hom hL
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp] at hL'
  have hL₁ : (a' ≫ c) ◁ nb.hom =
      𝟙 ((a' ≫ c) ≫ (d ≫ p)) ⊗≫ a' ◁ (TU.hom ▷ p) ⊗≫ Lam.hom ▷ p ⊗≫ uW.inv ▷ p ⊗≫ HR.hom ▷ (RW ≫ p) ⊗≫
        (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ◁ rp.inv ⊗≫ (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p') ◁ ρ2.hom ⊗≫ (a' ≫ c) ◁ (HS.inv ▷ h) ⊗≫
        𝟙 ((a' ≫ c) ≫ (k ≫ h)) := by
    rw [hL']
    bicategory
  have hL₂ : a' ◁ (TU.inv ▷ p ⊗≫ c ◁ nb.hom) =
      𝟙 (a' ≫ lr ≫ p) ⊗≫ Lam.hom ▷ p ⊗≫ uW.inv ▷ p ⊗≫ HR.hom ▷ (RW ≫ p) ⊗≫ (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ◁ rp.inv ⊗≫
        (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p') ◁ ρ2.hom ⊗≫ (a' ≫ c) ◁ (HS.inv ▷ h) ⊗≫ 𝟙 (a' ≫ c ≫ k ≫ h) := by
    calc a' ◁ (TU.inv ▷ p ⊗≫ c ◁ nb.hom)
        = a' ◁ (TU.inv ▷ p) ⊗≫ (a' ≫ c) ◁ nb.hom ⊗≫ 𝟙 (a' ≫ c ≫ k ≫ h) := by
          bicategory
      _ = a' ◁ (TU.inv ▷ p) ⊗≫ (𝟙 ((a' ≫ c) ≫ (d ≫ p)) ⊗≫ a' ◁ (TU.hom ▷ p) ⊗≫ Lam.hom ▷ p ⊗≫ uW.inv ▷ p ⊗≫
            HR.hom ▷ (RW ≫ p) ⊗≫ (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ◁ rp.inv ⊗≫ (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p') ◁ ρ2.hom ⊗≫
            (a' ≫ c) ◁ (HS.inv ▷ h) ⊗≫ 𝟙 ((a' ≫ c) ≫ (k ≫ h))) ⊗≫ 𝟙 (a' ≫ c ≫ k ≫ h) := by
          rw [hL₁]
      _ = a' ◁ ((TU.inv ≫ TU.hom) ▷ p) ⊗≫ Lam.hom ▷ p ⊗≫ uW.inv ▷ p ⊗≫ HR.hom ▷ (RW ≫ p) ⊗≫
            (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ◁ rp.inv ⊗≫ (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p') ◁ ρ2.hom ⊗≫ (a' ≫ c) ◁ (HS.inv ▷ h) ⊗≫
            𝟙 (a' ≫ c ≫ k ≫ h) := by
          bicategory
      _ = _ := by
          rw [Iso.inv_hom_id]
          bicategory
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
  symm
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
    _ = 𝟙 lr ⊗≫ lr ◁ ν.inv ⊗≫ η.hom ▷ ((lr ≫ p) ≫ q) ⊗≫ a ◁ ((a' ◁ (TU.inv ▷ p ⊗≫ c ◁ nb.hom)) ▷ q) ⊗≫
          η.inv ▷ ((c ≫ k ≫ h) ≫ q) ⊗≫
          (c ≫ k) ◁ (ε2.inv ▷ (h ≫ q)) ⊗≫ (c ≫ k ≫ a2') ◁ (ρ2.inv ▷ q) ⊗≫ (c ≫ k ≫ a2') ◁ rq.inv ⊗≫
          𝟙 ((c ≫ k ≫ a2' ≫ q') ≫ RW) := by
        bicategory
    _ = 𝟙 lr ⊗≫ lr ◁ ν.inv ⊗≫ η.hom ▷ ((lr ≫ p) ≫ q) ⊗≫
          a ◁ ((𝟙 (a' ≫ lr ≫ p) ⊗≫ Lam.hom ▷ p ⊗≫ uW.inv ▷ p ⊗≫ HR.hom ▷ (RW ≫ p) ⊗≫
            (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃) ◁ rp.inv ⊗≫ (a' ≫ c ≫ m₁ ≫ m₂ ≫ m₃ ≫ p') ◁ ρ2.hom ⊗≫ (a' ≫ c) ◁ (HS.inv ▷ h) ⊗≫
            𝟙 (a' ≫ c ≫ k ≫ h)) ▷ q) ⊗≫
          η.inv ▷ ((c ≫ k ≫ h) ≫ q) ⊗≫
          (c ≫ k) ◁ (ε2.inv ▷ (h ≫ q)) ⊗≫ (c ≫ k ≫ a2') ◁ (ρ2.inv ▷ q) ⊗≫ (c ≫ k ≫ a2') ◁ rq.inv ⊗≫
          𝟙 ((c ≫ k ≫ a2' ≫ q') ≫ RW) := by
        rw [hL₂]
    _ = 𝟙 lr ⊗≫ (lr ◁ ν.inv ≫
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

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The right unitor is pseudonatural at a whiskered counit**: for `ε : s' ⊙ s ≅ 𝟙`, the counit `ε ⊗ U_I` of the whiskered pair,
before `R`, is the pasting of `R_{(s)}`, `R_{(s')}` and `ε` behind `R` (the composition, 2-cell and unit axioms of the pseudonatural
`R`: `runitNat_comp_hom`, `runitNat_natural`, `runitNat_id`). -/
theorem runit_whiskerRightEquivCounit {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z) :
    (whiskerRightEquivCounit ε (unitObj B)).hom ▷ runit Z =
      (α_ (s' ⊗ₘ 𝟙 (unitObj B)) (s ⊗ₘ 𝟙 (unitObj B)) (runit Z)).hom ≫ (s' ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat s).hom ≫
        (α_ (s' ⊗ₘ 𝟙 (unitObj B)) (runit Y) s).inv ≫ (runitNat s').hom ▷ s ≫ (α_ (runit Z) s' s).hom ≫
        runit Z ◁ ε.hom ≫ (ρ_ (runit Z)).hom ≫ (λ_ (runit Z)).inv := by
  have hn := runitNat_natural ε.hom
  rw [runitNat_id, unitSwapIso_hom, runitNat_comp_hom] at hn
  simp only [Iso.refl_inv, Bicategory.whiskerLeft_id, Category.comp_id, Category.assoc] at hn
  unfold whiskerRightEquivCounit
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, comp_whiskerRight, Category.assoc]
  rw [← cancel_mono ((λ_ (runit Z)).hom ≫ (ρ_ (runit Z)).inv)]
  simp only [Category.assoc]
  rw [hn]
  simp

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(S3), the unit core of (N-χ), from the combined unit leaf at `(R, R')`.** -/
theorem sinkChiUnitCore_of_runitTensor (R R' : B) (hleaf : BraidNatRunitTensorWeak R R') : SinkChiUnitCore R R' := by
  unfold BraidNatRunitTensorWeak at hleaf
  unfold SinkChiUnitCore
  refine Eq.trans ?_ ((unitCore_abs (η := assocUnit (unitObj B) R R') (Lam := leftTwoUnitorAssocInv R R')
    (uW := braidUnitUIso (R ⊗ R')) (TU := trComp₂₁ (braidUnitUIso R) R') (HR := hexRVar₁ (unitObj B) R R')
    (HS := hexSVar₁ R (unitObj B) R') (NU := whiskerRightEquivCounit (syllepsis R R') (unitObj B)) (ν := syllepsis R R')
    (η2 := assocUnit R' R (unitObj B)) (ε2 := assocCounit R' R (unitObj B)) (ρ2 := rightTwoUnitor R' R)
    (rp := runitNat (braid R R')) (rq := runitNat (braid R' R)) (nb := braidNat (runit R) (𝟙 R'))
    ?_ (runit_whiskerRightEquivCounit (syllepsis R R')) (assocUnit_assocCounit_left R' R (unitObj B))).trans ?_)
  · apply Iso.ext
    simp only [sinkChiUnitLhs, chiStep, chiBlock, chiTail, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  · refine hleaf.trans ?_
    apply Iso.ext
    simp only [braidNatRunitTensorSplitW, leftTwoUnitorAssocInv, varTgtFirst, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
  · apply Iso.ext
    simp only [sinkChiUnitRhs, chiTail, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, bicategoricalIsoComp]

end BraidedMonoidalBicategory

end Cattrace
