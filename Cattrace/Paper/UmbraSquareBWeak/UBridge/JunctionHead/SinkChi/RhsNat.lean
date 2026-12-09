import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.RhsNatAbs
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e5a
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.WhiskerNatLean
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.ComponentModification

/-!
# The slide side is the unit-level cell followed by the pseudonaturality at the sink: `sinkChiRhsNat`

Three theorems, proved, no `sorry` (proved by SHEAF G4 hand UG, 2026-12-02), in the namespace `Cattrace.BraidedMonoidalBicategory` over a symmetric
weak monoidal bicategory. Throughout, `V`, `R`, `R'` are 0-cells and `e : V ⟶ I`, `f : R ⊗ R' ⟶ I` arbitrary 1-cells (two sinks; no triangle 2-cell is
assumed). Notation: `I` is the unit 0-cell, `U_X` the identity 1-cell of `X`, `a`, `a•` the associator and its adjoint inverse, `b` the braiding and
`b_{(f,g)} = braidNat f g` its pseudonaturality cell, `lunit`, `runit` the unitors, `u_X = braidUnitUIso X : b_{I,X} ⊙ runit X ≅ lunit X` the unit
cell of the braiding (`Cattrace.Bicategory.Monoidal.BraidingUnit`), `ν` the syllepsis, `⊙` composition in diagrammatic order.

**The letters.** (N-χ) is the proposition `SinkChiSquare e f` of the statement module
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi`), the sink square at `χ`: `sinkOverTensor e f` (the sink `e` carried over the block
`R ⊗ R'`) followed by `chiStep V R R'` equals `sinkChiRhs e f` (the sink carried over `R`, then `ν_{R,R'}⁻¹`, then `R ⊗ sink` carried back over `R'`),
where `chiStep V R R' : a_{V,R,R'} ⊙ b_{V,R⊗R'} ≅ (b_{V,R} ⊗ U_{R'}) ⊙ chiTail V R R'` is the cell `χ`. (N-L) is `SinkOverTensorNat e f`, (N-R) is
`SinkChiRhsNat e f`, (S1) is `SinkUnitSquare g`, (S3) is `SinkChiUnitCore R R'` and (U) is `SinkChiUnitSquare f` — the five propositions of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells`, the sub-squares into which (N-χ) is cut; (S2) is the modification property
of `χ` in its variable `V` (`chiStep_isModif`, `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.Assembly`). The declaration docstrings
use these names.

* `sinkSlideUp_eq e R` — the landed slide `sinkSlideUp e R` (`Cattrace.Bicategory.Monoidal.NecklaceMoves`) as a plain composite: `u_R⁻¹` behind
  `e ⊗ U_R`, then `braidNat e (𝟙 R)` in front of `runit R`, with associators between.
* `sinkSlideRight_split e R R'` — the slide under `− ⊗ U_{R'}`, `sinkSlideRight e R'` of the statement module, is `(u_R ⊗ U_{R'})⁻¹` (in the form
  `(trComp₂₁ (braidUnitUIso R) R')⁻¹`) followed by the square `whiskerNatRight (braidNat e (𝟙 R)) (𝟙 R')`. Proof: `sinkSlideUp_eq`, the laws of
  `− ⊗ U_{R'}` on composites (`trWhisk_trans_weak`, `trWhisk_symm_weak`, `trWhisk_associator_weak`, `trWhisk_whiskerLeftIso_weak`,
  `trWhisk_whiskerRightIso_weak`, `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR1`) and `whiskerNatRight_id_hom`
  (`Cattrace.Bicategory.Monoidal.WhiskerNatLean`).
* `sinkChiRhsNat e f : SinkChiRhsNat e f` — (N-R): `sinkChiRhs e f` is the unit-level cell `sinkChiRhsUnit f` followed by the pseudonaturality cell
  `chiTgtNat e R R'` of `(b_{−,R} ⊗ U_{R'}) ⊙ chiTail − R R'` and the merger `sinkMerge f e` (the three of
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells`). Proof: the three abstract pastings `rhsNatTail_abs`, `rhsNatBack_abs`,
  `rhsNatHead_abs` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.RhsNatAbs`) — the tail from the landed
  `assocCounit_isModif (𝟙 R') (𝟙 R) e` (`Cattrace.Bicategory.Monoidal.ModificationAxioms`) and `whiskerNatRight_braidNat_id_id_weak R' R e`
  (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20c`), the back from the landed
  `braidNat_comp_id_weak R' (𝟙 R ⊗ₘ e) (runit R)` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e5a`), the head from
  `sinkSlideRight_split` with `nuStep f` a passenger —; the ends are matched by unfolding the definitions and coherence.

**The class.** The declarations of the namespace `Cattrace.BraidedMonoidalBicategory` bind `SymmetricMonoidalBicategoryWeak B`, as the statement
module does. The syllepsis occurs only as the passenger `nuStep f`; no axiom of it and no hexagon is used.

**Source.** No document states them; the proposition (N-R) is that of `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells`,
unchanged.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
variable {V : B} (e : V ⟶ unitObj B)

/-- `sinkSlideUp e R` as a plain composite (the structural cells of `≪⊗≫` written out). -/
theorem sinkSlideUp_eq (R : B) :
    sinkSlideUp e R =
      whiskerLeftIso (e ⊗ₘ 𝟙 R) (braidUnitUIso R).symm ≪≫ (α_ (e ⊗ₘ 𝟙 R) (braid (unitObj B) R) (runit R)).symm ≪≫
        whiskerRightIso (braidNat e (𝟙 R)) (runit R) ≪≫ α_ (braid V R) (𝟙 R ⊗ₘ e) (runit R) := by
  apply Iso.ext
  simp only [sinkSlideUp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    bicategoricalIsoComp]
  bicategory

/-- **The slide under `− ⊗ U_{R'}`, split**: `u_R⁻¹ ⊗ U_{R'}`, then the square of `b` at `(e, U_R)` under `− ⊗ U_{R'}`. -/
theorem sinkSlideRight_split (R R' : B) :
    (sinkSlideRight e R').hom =
      ((e ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ◁ (trComp₂₁ (braidUnitUIso R) R').inv ≫
        (α_ ((e ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') (braid (unitObj B) R ⊗ₘ 𝟙 R') (runit R ⊗ₘ 𝟙 R')).inv ≫
        (whiskerNatRight (braidNat e (𝟙 R)) (𝟙 R')).hom ▷ (runit R ⊗ₘ 𝟙 R') ≫
        (α_ (braid V R ⊗ₘ 𝟙 R') ((𝟙 R ⊗ₘ e) ⊗ₘ 𝟙 R') (runit R ⊗ₘ 𝟙 R')).hom := by
  have ht : (tensorFun B).map₂Iso (Iso.prod (sinkSlideUp e R) (Iso.refl (𝟙 R'))) = trWhisk (sinkSlideUp e R) R' := rfl
  have hw : (tensorFun B).map₂ ((braidNat e (𝟙 R)).hom ×ₘ 𝟙 (𝟙 R')) = (trWhisk (braidNat e (𝟙 R)) R').hom := rfl
  unfold sinkSlideRight
  rw [ht, sinkSlideUp_eq, trWhisk_trans_weak, trWhisk_trans_weak, trWhisk_trans_weak, trWhisk_whiskerLeftIso_weak,
    trWhisk_symm_weak, trWhisk_associator_weak, trWhisk_whiskerRightIso_weak, trWhisk_symm_weak, trWhisk_associator_weak,
    whiskerNatRight_id_hom, hw]
  simp only [trComp₂₁, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, Iso.hom_inv_id_assoc,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, whiskerLeft_hom_inv, Category.comp_id]

variable {R R' : B} (f : R ⊗ R' ⟶ unitObj B)

/-- **(N-R)** the slide side of (N-χ) is the unit-level cell `sinkChiRhsUnit f` followed by the pseudonaturality cell
`chiTgtNat e R R'` of `(b_{−,R} ⊗ U_{R'}) ⊙ chiTail − R R'` and the merger `sinkMerge f e`. -/
theorem sinkChiRhsNat : SinkChiRhsNat e f := by
  unfold SinkChiRhsNat
  have hT := rhsNatTail_abs (h := 𝟙 R' ⊗ₘ runit R) (q := braid R' R) (f := f) (ρ2 := rightTwoUnitor R' R)
    (rq := runitNat (braid R' R)) (rn := runitNat f) (ubm := unitBlockMerge f e) (υ := unitorsAgreeIso (B := B))
    (assocCounit_isModif (𝟙 R') (𝟙 R) e) (whiskerNatRight_braidNat_id_id_weak R' R e)
  have hB := rhsNatBack_abs (p := braid R R') (braidNat_comp_id_weak R' (𝟙 R ⊗ₘ e) (runit R)) hT
  refine Eq.trans ?_ ((rhsNatHead_abs (SSR := sinkSlideRight e R') (TUi := (trComp₂₁ (braidUnitUIso R) R').symm)
    (wn := whiskerNatRight (braidNat e (𝟙 R)) (𝟙 R')) (NS := nuStep f) ?_ hB).trans ?_)
  · apply Iso.ext
    simp only [sinkChiRhs, sinkBack, sinkBackTail, k16Gen, blockInterchange, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  · apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
    rw [sinkSlideRight_split]
    bicategory
  · apply Iso.ext
    simp only [natPaste, sinkChiRhsUnit, sinkBackTailUnit, chiTgtNat, chiTail, sinkMerge, compNat_hom, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory

end BraidedMonoidalBicategory

end Cattrace
