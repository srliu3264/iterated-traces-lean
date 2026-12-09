import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLoop
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.TensoredMates
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5t
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSndWindow
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMateKit2Left
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisDefects
import Cattrace.Bicategory.Monoidal.Weak.SourcePassUnitCore
import Cattrace.Bicategory.Monoidal.Weak.UnitCrossingDefects
import Cattrace.Bicategory.Monoidal.Weak.SourcePassUnitCoreDefect.Pasting

/-!
# The unit core of the source pass up to its defect: the mirror route is the `ζ`-defect on the crossing, then the lower route

One theorem, proved, no `sorry`, with no hypothesis (proved by SHEAF G3 hand PX for G4, 2026-12-02):

`sourcePassCoreDefect_holds (R' A : B) : SourcePassCoreDefect R' A`.

The proposition is that of its statement modules, unchanged: `SourcePassCoreDefect R' A`
(`Cattrace.Bicategory.Monoidal.Weak.UnitCrossingDefects`) is the equation
`sourcePassCoreMirror R' A = sourcePassCoreDefect R' A ≪≫ sourcePassCoreLower R' A` between the two routes of
`Cattrace.Bicategory.Monoidal.Weak.SourcePassUnitCore`. The mark (T1) in the declaration docstring stands for this statement: the unit
core of the source pass up to its defect.

## In words

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `L`, `R` the unitors,
`L•`, `R•` their adjoint inverses, `ζ_W : b_{W,I} ⊙ L_W ≅ R_W` the unit cell `braidUnitZetaIso W`
(`Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`) and `ζ•_W : R•_W ⊙ b_{W,I} ≅ L•_W` the same cell solved along the unitors,
`braidUnitInvZeta W` (`Cattrace.Bicategory.Monoidal.NecklaceMoves`). For 0-cells `R'`, `A` the two routes are 2-isomorphisms

`b_{R',A} ⊙ (R•_A ⊗ U_{R'}) ⊙ (b_{A,I} ⊗ U_{R'})  ⟹  L•_{R'⊗A} ⊙ (U_I ⊗ b_{R',A}) ⊙ a•_{I,A,R'}`:

* the MIRROR route `sourcePassCoreMirror R' A`: the inverse of the pseudonaturality square of `b` at `(U_{R'}, R•_A)`;
  `runitInvTensor R' A : U_{R'} ⊗ R•_A ≅ R•_{R'⊗A} ⊙ a_{R',A,I}`; the three cells of `sourcePassCoreHex R' A` — the inverse of the square
  of `b` at `(U_{R'}, b_{A,I})`, `hexRVar₁ R' I A`, the inverse of `hexSVar₁ R' A I`; and `ζ•_{R'⊗A}`;
* the LOWER route `sourcePassCoreLower R' A`: `ζ•_A ⊗ U_{R'}` (`trComp₂₁ (braidUnitInvZeta A) R'`);
  `lunitInvTensor A R' : L•_A ⊗ U_{R'} ≅ L•_{A⊗R'} ⊙ a•_{I,A,R'}`; the inverse of the naturality cell of `L•` at `b_{R',A}`
  (`DualPair.lunitInvNat (braid R' A)`);
* the DEFECT cell `sourcePassCoreDefect R' A`: the inverse of `unitZetaCrossingDefect R' A`, whiskered behind by
  `(R•_A ⊗ U_{R'}) ⊙ (b_{A,I} ⊗ U_{R'})`. Here `unitZetaCrossingDefect R' A` is the 2-automorphism `Δ` of the crossing `b_{R',A}` with
  `R_{R'⊗A} ◁ Δ = unitZetaTensorDefect R' A` (`runit_whiskerLeft_unitZetaCrossingDefect`), and `unitZetaTensorDefect R' A`
  (`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisDefects`) is the inverse of the true cell `ζ_{R'⊗A} ▷ b_{R',A}` followed by the
  candidate for it, `unitZetaTensorCandidate R' A` (`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct`).

The theorem: the mirror route is the defect cell followed by the lower route. No statement that the candidate is the true cell is
proved or assumed; where a proof that the two routes are EQUAL would use such a statement, the definition of the defect is used.

## The class

The theorem binds `BraidedMonoidalBicategoryHexStructWeak`, the class its statement is typed over: a fully weak monoidal bicategory
with the braiding and its two hexagon modifications. The four braided axioms are not in this class (they are in
`BraidedMonoidalBicategoryWeak`), so none is used. Of the braiding the proof uses the pseudonaturality, through the three landed
lemmas on its squares named below; the two hexagon modifications enter only as the cells `hexRVar₁ R' I A`, `hexSVar₁ R' A I`, which
cancel against their inverses.

## Proof

Write `Z = R'`, `T = A`. The inverse of the mirror route, the defect cell and the lower route compose to the identity: this is the
conclusion of `sourcePass_main` (`Cattrace.Bicategory.Monoidal.Weak.SourcePassUnitCoreDefect.Pasting`: any bicategory, one letter
per 1-cell and per cell), whose five hypotheses are closed as follows; the equation of isomorphisms follows by cancelling the
inverse of the mirror route.

* THE SQUARES (`sourcePass_squares`). The squares of `b` at `(U_Z, R•_T)` and at `(U_Z, b_{T,I})`, pasted and followed by `ζ•_T ⊗ U_Z`,
  are `U_Z ⊗ ζ•_T` followed by the square of `b` at `(U_Z, L•_T)`: `braidNat_tensorLeftComp_merge`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp`; the square at a composite, between the tensorators) with
  `squarePaste_hom` (`Cattrace.Bicategory.Monoidal.SlotRemovalSteps`), and `braidNat_natural_snd_window` at `ζ•_T`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSndWindow`; the 2-naturality of the braiding).
* THE MATE. The square of `b` at `(U_Z, L•_T)` is the vertical mate of the square at `(U_Z, L_T)` along the tensored counit and unit of
  `L_T`: `braidNat_inv_eq_vmate_weak` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5t`) at
  `lunit_left_triangle T` (`Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates`), with `vmate_hom`
  (`Cattrace.Bicategory.VerticalMate`).
* THE DEFECT. By the definitions of `unitZetaTensorDefect Z T`, `unitZetaTensorCandidate Z T`, `unitZetaTensorPost Z T`,
  `unitZetaTensorPre Z T` and by `runit_whiskerLeft_unitZetaCrossingDefect Z T`, the inverse of the square of `b` at `(U_Z, L_T)`,
  whiskered behind `a_{Z,T,I} ⊙ (U_Z ⊗ b_{T,I})`, is the composite of eight cells: `hexRVar₁ Z I T`, `leftTwoUnitorAssocInv T Z`,
  `lunitNat (braid Z T)`, the inverse of `hexSVar₁ Z T I`, `ζ_{Z⊗T}`, `Δ` behind `R_{Z⊗T}`, `rightTwoUnitor Z T`, and
  `tensorLeftIso₁₂ Z (braidUnitZetaIso T).symm` (the inverse of `U_Z ⊗ ζ_T`). In `sourcePass_main` the two hexagon cells cancel
  against those of the mirror route.
* THE `R` SIDE (`sourcePass_R_side`). `rightTwoUnitor Z T`, the inverse of `U_Z ⊗ ζ_T`, the inverse of `runitInvTensor Z T`, `U_Z ⊗ ζ•_T`
  and the tensored counit of `L_T` compose to the counit of `R_{Z⊗T}`. Its hypotheses: the inverse of `runitInvTensor Z T` written
  cell by cell (by `rfl`: `runitInvTensor` of `Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`, `Swallowtail.runitAssoc` of
  `Cattrace.Bicategory.Monoidal.CoherentDualPair`); `U_Z ⊗ ζ•_T` as the tensored mate of `ζ_T` (`tlComp₂₁_varTgtFirst`,
  `Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.TensoredMates`, and `tensorLeft_map₂_varSrcLast`,
  `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMateKit2Left`); the left triangle identities of `U_Z ⊗ R_T` and `U_Z ⊗ L_T`
  (`whiskerLeftEquiv_left_triangle`, `Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis`, at `runit_left_triangle T` and
  `lunit_left_triangle T`). In `sourcePass_main` the counit of `R_{Z⊗T}` then passes `Δ` by one interchange, and `Δ` meets `Δ⁻¹`.
* THE `L` SIDE (`sourcePass_L_side`). The inverse of `ζ•_{Z⊗T}`, `ζ_{Z⊗T}`, the counit of `R_{Z⊗T}`, `leftTwoUnitorAssocInv T Z`,
  `lunitNat (braid Z T)` and the tensored unit of `L_T`, with `lunitInvTensor T Z` and the inverse of the naturality cell of `L•` at
  `b_{Z,T}`, compose to the identity. Its hypotheses: the inverse of `ζ•_{Z⊗T}` written cell by cell (by `rfl`: `braidUnitInvZeta`);
  `lunitInvTensor T Z` written cell by cell (`lunitInvTensor_hom_comp`, `lunitAssocInv_hom_comp`,
  `Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates`; `leftTwoUnitorAssocInv` of
  `Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`); the naturality cell of `L•` at `b_{Z,T}` as the vertical mate of
  `lunitNat (braid Z T)` (`lunitInvNaturality_symm_eq_vmate`, `Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLoop`, with
  `vmate_inv`); the left triangle identities of `L` at `Z ⊗ T` and at `T ⊗ Z` (`lunit_left_triangle`).

**Source.** No document states it. The statement is G4's, in the two statement modules named above; its consumer is the source pass
of the head square of G4's direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- **(T1)**: the mirror route of the unit core of the source pass is the inverse of the `ζ`-defect on the crossing `b_{R',A}`, whiskered,
followed by the lower route. No hypothesis. -/
theorem sourcePassCoreDefect_holds (R' A : B) : SourcePassCoreDefect R' A := by
  -- the tensored unit of `R_A` and the tensored inverse unit of `L_A`, as they appear in the unfoldings
  have hηZ : ((tensorFun B).mapId (R', A ⊗ unitObj B)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 R') ×ₘ (runitUnit A).hom) ≫
      (tensorLeftComp R' (runit A) (runitInv A)).inv = (whiskerLeftEquivUnit R' (runitUnit A)).hom := by
    simp only [whiskerLeftEquivUnit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  have hηlT : (tensorRightComp (lunit A) (lunitInv A) R').hom ≫ (tensorFun B).map₂ ((lunitUnit A).inv ×ₘ 𝟙 (𝟙 R')) ≫
      ((tensorFun B).mapId (unitObj B ⊗ A, R')).hom = (whiskerRightEquivUnit (lunitUnit A) R').inv := by
    simp only [whiskerRightEquivUnit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
      Category.assoc]
  -- the inverses of `ρ•_{R',A}` and of `ζ•_{R'⊗A}`, cell by cell (by definition)
  have hm2 : (runitInvTensor R' A).inv =
      ((runitInv (R' ⊗ A) ◁ ((((((ρ_ (assoc R' A (unitObj B))).inv ≫
          assoc R' A (unitObj B) ◁ ((tensorFun B).mapId (R', A ⊗ unitObj B)).inv) ≫
          assoc R' A (unitObj B) ◁ (tensorFun B).map₂ (𝟙 (𝟙 R') ×ₘ (runitUnit A).hom)) ≫
          assoc R' A (unitObj B) ◁ (tensorLeftComp R' (runit A) (runitInv A)).inv) ≫
          (α_ (assoc R' A (unitObj B)) (𝟙 R' ⊗ₘ runit A) (𝟙 R' ⊗ₘ runitInv A)).inv) ≫
          (rightTwoUnitor R' A).inv ▷ (𝟙 R' ⊗ₘ runitInv A)) ≫
        (α_ (runitInv (R' ⊗ A)) (runit (R' ⊗ A)) (𝟙 R' ⊗ₘ runitInv A)).inv) ≫
        (runitCounit (R' ⊗ A)).hom ▷ (𝟙 R' ⊗ₘ runitInv A)) ≫ (λ_ (𝟙 R' ⊗ₘ runitInv A)).hom := rfl
  have hzs : (braidUnitInvZeta (R' ⊗ A)).inv =
      (((λ_ (lunitInv (R' ⊗ A))).inv ≫ (runitCounit (R' ⊗ A)).inv ▷ lunitInv (R' ⊗ A)) ≫
          (α_ (runitInv (R' ⊗ A)) (runit (R' ⊗ A)) (lunitInv (R' ⊗ A))).hom) ≫
        runitInv (R' ⊗ A) ◁ ((((braidUnitZetaIso (R' ⊗ A)).inv ▷ lunitInv (R' ⊗ A) ≫
            (α_ (braid (R' ⊗ A) (unitObj B)) (lunit (R' ⊗ A)) (lunitInv (R' ⊗ A))).hom) ≫
            braid (R' ⊗ A) (unitObj B) ◁ (lunitUnit (R' ⊗ A)).inv) ≫ (ρ_ (braid (R' ⊗ A) (unitObj B))).hom) := rfl
  -- (3) the `R` side
  have hR := sourcePass_R_side (runitInvTensor R' A) (rightTwoUnitor R' A) (tensorLeftIso₁₂ R' (braidUnitZetaIso A).symm)
    (tlComp₁₂ R' (varSrcLast (lunitUnit A) (braidUnitZetaIso A))) (tlComp₂₁ R' (braidUnitInvZeta A)) (runitCounit (R' ⊗ A))
    (whiskerLeftEquivUnit R' (runitUnit A)) (whiskerLeftEquivCounit R' (runitCounit A))
    (whiskerLeftEquivUnit R' (lunitUnit A)) (whiskerLeftEquivCounit R' (lunitCounit A))
    (whiskerLeftEquiv_left_triangle R' (runitUnit A) (runitCounit A) (runit_left_triangle A))
    (whiskerLeftEquiv_left_triangle R' (lunitUnit A) (lunitCounit A) (lunit_left_triangle A))
    (by
      rw [hm2, ← hηZ]
      bicategory)
    (by
      refine Eq.trans (tlComp₂₁_varTgtFirst R' (runitCounit A) (varSrcLast (lunitUnit A) (braidUnitZetaIso A))) ?_
      bicategory)
    (by
      simp only [tlComp₁₂, tlWhisk, tensorLeftIso₁₂, varSrcLast, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
        Iso.refl_hom, Iso.refl_inv]
      rw [tensorLeft_map₂_varSrcLast]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      bicategory)
  -- (4) the `L` side
  have hL := sourcePass_L_side (b := braid R' A) (braidUnitInvZeta (R' ⊗ A)) (braidUnitZetaIso (R' ⊗ A)) (lunitInvTensor A R')
    (DualPair.lunitInvNat (braid R' A)) (leftTwoUnitorAssocInv A R') (lunitNat (braid R' A)) (runitCounit (R' ⊗ A))
    (lunitUnit (R' ⊗ A)) (lunitCounit (R' ⊗ A)) (lunitUnit (A ⊗ R')) (lunitCounit (A ⊗ R'))
    (whiskerRightEquivUnit (lunitUnit A) R') (lunit_left_triangle (R' ⊗ A)) (lunit_left_triangle (A ⊗ R'))
    (by
      rw [hzs]
      bicategory)
    (by
      rw [lunitInvTensor_hom_comp, lunitAssocInv_hom_comp, ← hηlT]
      simp only [leftTwoUnitorAssocInv, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
      bicategory)
    (by
      have h := congrArg Iso.inv (lunitInvNaturality_symm_eq_vmate (braid R' A))
      rw [vmate_inv] at h
      refine Eq.trans ?_ (Eq.trans h ?_)
      · rfl
      · simp only [Iso.symm_hom]
        bicategory)
  -- (1) the squares
  have hSq := sourcePass_squares (braidNat (𝟙 R') (runitInv A)) (braidNat (𝟙 R') (braid A (unitObj B)))
    (braidNat (𝟙 R') (runitInv A ≫ braid A (unitObj B))) (braidNat (𝟙 R') (lunitInv A))
    (tensorLeftComp R' (runitInv A) (braid A (unitObj B))) (tensorRightComp (runitInv A) (braid A (unitObj B)) R')
    (tensorLeftIso₁₁ R' (braidUnitInvZeta A)) (tensorRightIso₁₁ (braidUnitInvZeta A) R')
    (trComp₂₁ (braidUnitInvZeta A) R') (tlComp₂₁ R' (braidUnitInvZeta A)) rfl rfl
    (by
      have h := braidNat_tensorLeftComp_merge R' (runitInv A) (braid A (unitObj B))
      rw [squarePaste_hom] at h
      exact h)
    (by
      refine Eq.trans ?_ (Eq.trans (braidNat_natural_snd_window (braidUnitInvZeta A) R') ?_) <;> bicategory)
  -- the assembly, with (2) the defect
  have key := sourcePass_main (braidNat (𝟙 R') (runitInv A)) (braidNat (𝟙 R') (braid A (unitObj B)))
    (braidNat (𝟙 R') (lunit A)) (braidNat (𝟙 R') (lunitInv A)) (runitInvTensor R' A) (hexRVar₁ R' (unitObj B) A)
    (hexSVar₁ R' A (unitObj B)) (braidUnitInvZeta (R' ⊗ A)) (trComp₂₁ (braidUnitInvZeta A) R') (tlComp₂₁ R' (braidUnitInvZeta A))
    (lunitInvTensor A R') (DualPair.lunitInvNat (braid R' A)) (tensorLeftIso₁₂ R' (braidUnitZetaIso A).symm)
    (rightTwoUnitor R' A) (braidUnitZetaIso (R' ⊗ A)) (lunitNat (braid R' A)) (leftTwoUnitorAssocInv A R')
    (unitZetaCrossingDefect R' A) (runitCounit (R' ⊗ A)) (whiskerLeftEquivCounit R' (lunitCounit A))
    (whiskerRightEquivUnit (lunitUnit A) R') hSq
    (by
      have h := congrArg Iso.hom (braidNat_inv_eq_vmate_weak R' (lunitUnit A) (lunitCounit A) (lunit_left_triangle A))
      rw [vmate_hom] at h
      rw [h]
      bicategory)
    (by
      have hd : (unitZetaTensorDefect R' A).hom =
          (braidUnitZetaIso (R' ⊗ A)).inv ▷ braid R' A ≫ (unitZetaTensorPost R' A).hom ≫
            (assoc R' A (unitObj B) ≫ (𝟙 R' ⊗ₘ braid A (unitObj B))) ◁ (braidNat (𝟙 R') (lunit A)).inv ≫
            (unitZetaTensorPre R' A).hom := rfl
      have hN : (assoc R' A (unitObj B) ≫ (𝟙 R' ⊗ₘ braid A (unitObj B))) ◁ (braidNat (𝟙 R') (lunit A)).inv =
          (unitZetaTensorPost R' A).inv ≫ (braidUnitZetaIso (R' ⊗ A)).hom ▷ braid R' A ≫
            runit (R' ⊗ A) ◁ (unitZetaCrossingDefect R' A).hom ≫ (unitZetaTensorPre R' A).inv := by
        rw [runit_whiskerLeft_unitZetaCrossingDefect, hd]
        simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
      rw [hN]
      simp only [unitZetaTensorPost, unitZetaTensorPre, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
        whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
      bicategory)
    hR hL
  unfold SourcePassCoreDefect SourcePassCoreUpTo
  apply Iso.ext
  rw [← cancel_epi (sourcePassCoreMirror R' A).inv, Iso.inv_hom_id]
  symm
  simp only [sourcePassCoreMirror, sourcePassCoreHex, sourcePassCoreLower, sourcePassCoreDefect, bicategoricalIsoComp,
    Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
  refine Eq.trans ?_ key
  bicategory

end BraidedMonoidalBicategory

end Cattrace
