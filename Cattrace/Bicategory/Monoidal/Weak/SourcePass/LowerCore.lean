import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.LowerCoreAbstract
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk
import Cattrace.Bicategory.Monoidal.Weak.SourcePassUnitCore
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR3
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Struct

/-!
# At an identity second source the lower route of the source pass is the lower route of its unit core — the proof of `SourcePassLowerCore c`

One theorem and one lemma, proved, no `sorry` (proved by SHEAF G2 hand fa for G4, 2026-12-02):

`BraidedMonoidalBicategory.sourcePassLowerCore (c : I ⟶ R' ⊗ A) : SourcePassLowerCore c`.

The proposition is that of its statement module, unchanged
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction`):

`sourcePassLower c (𝟙 I) = sourcePassFrameP₂ c ≪≫ whiskerLeftIso c (sourcePassCoreLower R' A) ≪≫ (sourcePassFrameQ₂ c).symm`.

## In words

`I` is the unit 0-cell, `U_X` the identity 1-cell, `b` the braiding, `a•` the adjoint inverse of the associator, `L•`, `R•` the
adjoint inverses of the unitors, `υ_I : L_I ≅ R_I`, `ζ•_A : R•_A ⊙ b_{A,I} ≅ L•_A` (`braidUnitInvZeta A`). The source pass
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells`) compares two words `I ⟶ (Z ⊗ A) ⊗ R'` for two sources
`c : I ⟶ R' ⊗ A`, `c' : I ⟶ Z`; its LOWER ROUTE `sourcePassLower c c'` has six named cells: (ℓ1) `sourcePassSrcSnk R' c'` — the
strand `A` passes the second source, `Cattrace.ZigzagBraided.zbSrcSnk A c'` under `− ⊗ U_{R'}` between three tensorators; (ℓ2) `lunitInvTensor A R'`;
(ℓ3) the pseudonaturality cell of `L•` at `c ⊙ b_{R',A}`; (ℓ4) the pseudonaturality cell of `a•` at `(c', U_A, U_{R'})` with
`tensorIdRight`; (ℓ5) `unitBlockMerge c' (c ⊙ b_{R',A})`; (ℓ6) `υ_I` transported to the adjoint inverses
(`Swallowtail.lunitInvIsoRunitInv`) and the tensorator `sourcePassSplit c c'`. The unit core
(`Cattrace.Bicategory.Monoidal.Weak.SourcePassUnitCore`) is the same pass with both sources removed; its lower route
`sourcePassCoreLower R' A` has three cells: `ζ•_A ⊗ U_{R'}` (`trComp₂₁ (braidUnitInvZeta A) R'`), `lunitInvTensor A R'`, the
pseudonaturality cell of `L•` at the crossing `b_{R',A}`.

The theorem ("(L-c)" in the declaration docstrings): at `c' = 𝟙 I` the lower route is the core's lower route whiskered by `c`,
between the frame `sourcePassFrameP₂ c` (the identity letter `(𝟙 A ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 R'` removed by `sourcePassIdLetter R' A`) and the
frame `sourcePassFrameQ₂ c` (`υ_I` transported, then the pseudonaturality cell of `L•` at `c`).

## The proof

The two sides are the two flat chains of the formal lemma `Cattrace.sourcePassLowerCore_pasting` (any bicategory;
`Cattrace.Bicategory.Monoidal.Weak.SourcePass.LowerCoreAbstract`, with the table of its letters), by unfolding and
coherence. Its five hypotheses are closed by:

* `hS`: the lemma of this module, `sourcePassSrcSnk_id_hom R' A` — (ℓ1) at the identity second source is "remove the identity letter
  `(𝟙 A ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 R'`, the core's `ζ•_A ⊗ U_{R'}`, insert the identity letter `(𝟙 I ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R'`". Inside the slot `− ⊗ R'` this
  is the unit axiom of the pseudonaturality of the braiding, the landed `braidNat_id_id_hom A I`
  (`Cattrace.Bicategory.Monoidal.BraidingNaturality`): `braidNat (𝟙 A) (𝟙 I)` is the swap of the two unit constraints of `⊗`
  (`tensorIdIso A I`, `tensorIdIso I A`, `Cattrace.Bicategory.Monoidal.SlotRemovalSteps`). The cell is carried through the slot by
  the letterwise transport `fstR R'` with its rules for composites, whiskerings, associators and unitors
  (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR3`): the unit constraint at `(A, I)` goes
  to `sourcePassIdLetter R' A`, the one at `(I, A)` to `tensorIdLeft I A (𝟙 R') ≪≫ (tensorFun B).mapId (I ⊗ A, R')`, `ζ•_A` to
  `trComp₂₁ (braidUnitInvZeta A) R'`, and the definition of `sourcePassSrcSnk` is the transport of `Cattrace.ZigzagBraided.zbSrcSnk`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`); one interchange brings `ζ•` in front of the inserted letter.
* `hN`: the landed composition axiom of the pseudonaturality of `L•`, `lunitInvNat_comp_hom c (braid R' A)`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp`), read on `DualPair.lunitInvNat`
  (`Cattrace.Bicategory.Monoidal.DualPairHomEquiv`).
* `hsp`: `sourcePassSplit c (𝟙 I)` is the inverse of the tensorator `tensorLeftComp I c (braid R' A)`
  (`Cattrace.Bicategory.Monoidal.Struct`) — the two differ by `ρ_ (𝟙 I)` against `λ_ (𝟙 I)` (Mathlib's `unitors_inv_equal`).
* `han`: the landed unit axiom of the pseudonaturality of `a•`, `assocInvNat_id_id_id I A R'`
  (`Cattrace.Bicategory.Monoidal.SlotRemovalSteps`).
* `hubm`: the right unit axiom of the pseudofunctor `⊗` at the 1-cell `(𝟙 I, c ⊙ b_{R',A})` (Mathlib's
  `Pseudofunctor.map₂_right_unitor`, with `unitors_equal`), read on `unitBlockMerge`
  (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`).

`υ_I` transported is one letter on both sides: it passes the tensorator by one interchange inside the formal lemma. No unit
statement is used beyond the facts named above: structure cells, pseudonaturality cells, and their unit and composition axioms.

## The class

The proposition is typed over `SymmetricMonoidalBicategoryWeak`, the class of its statement module, and the lemma and the theorem
bind the same class. Of the braided structure the proof uses the braiding 1-cell, its pseudonaturality cell at a pair of identities
and `ζ•_A` as a letter; the formal lemma holds in any bicategory.

## Where it comes from

The statement is one of the four propositions of
`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction` from which that module derives the source pass of the head
square up to an automorphism of the core's source word (`sourcePassSquareUpTo_of_core`).

Triangle weights: no datum, no triangle 2-cell (triangle 0 | 0, triangleDual 0 | 0). Syllepsis cells: none.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The first cell (ℓ1) of the lower route, `sourcePassSrcSnk R' c'`, at the identity second source.** `sourcePassSrcSnk R' (𝟙 I)`
— `Cattrace.ZigzagBraided.zbSrcSnk A (𝟙 I)` (`braidNat (𝟙 A) (𝟙 I)`, then `ζ•_A`) under `− ⊗ U_{R'}` between three tensorators — is: the identity
letter `(𝟙 A ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 R'` removed, the first cell `ζ•_A ⊗ U_{R'}` of the core's lower route, the identity letter
`(𝟙 I ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R'` inserted. Proof: inside the slot, `braidNat (𝟙 A) (𝟙 I)` is the unit swap of the unit constraints of `⊗` at
`(A, I)`, `(I, A)` (`braidNat_id_id_hom`); the letterwise transport `fstR R'` carries the unit constraint at `(A, I)` to
`sourcePassIdLetter R' A`, the one at `(I, A)` to its twin, `ζ•_A` to `trComp₂₁ (braidUnitInvZeta A) R'`, and the definition of
`sourcePassSrcSnk` is the transport of `Cattrace.ZigzagBraided.zbSrcSnk`; one interchange brings `ζ•` in front of the inserted letter. -/
theorem sourcePassSrcSnk_id_hom (R' A : B) :
    (sourcePassSrcSnk R' (A := A) (𝟙 (unitObj B))).hom =
      𝟙 _ ⊗≫ (runitInv A ⊗ₘ 𝟙 R') ◁ (sourcePassIdLetter R' A).hom ▷ (braid A (unitObj B) ⊗ₘ 𝟙 R') ⊗≫
        (trComp₂₁ (braidUnitInvZeta A) R').hom ⊗≫
        (lunitInv A ⊗ₘ 𝟙 R') ◁
          (tensorIdLeft (unitObj B) A (𝟙 R') ≪≫ (tensorFun B).mapId (unitObj B ⊗ A, R')).inv ⊗≫ 𝟙 _ := by
  -- (1) the cell inside the slot is a flat chain
  have hbn : braidNat (𝟙 A) (𝟙 (unitObj B)) =
      whiskerRightIso (tensorIdIso A (unitObj B)) (braid A (unitObj B)) ≪≫ λ_ (braid A (unitObj B)) ≪≫
        (ρ_ (braid A (unitObj B))).symm ≪≫ whiskerLeftIso (braid A (unitObj B)) (tensorIdIso (unitObj B) A).symm := by
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, tensorIdIso]
    exact braidNat_id_id_hom A (unitObj B)
  have hX : Cattrace.ZigzagBraided.zbSrcSnk A (𝟙 (unitObj B)) =
      (Iso.refl _ ≪⊗≫
        whiskerLeftIso (runitInv A) (whiskerRightIso (tensorIdIso A (unitObj B)) (braid A (unitObj B))) ≪⊗≫
        whiskerLeftIso (runitInv A) (whiskerLeftIso (braid A (unitObj B)) (tensorIdIso (unitObj B) A).symm) ≪⊗≫
        whiskerRightIso (braidUnitInvZeta A) (𝟙 (unitObj B) ⊗ₘ 𝟙 A) ≪⊗≫ Iso.refl _ :
        runitInv A ≫ ((𝟙 A ⊗ₘ 𝟙 (unitObj B)) ≫ braid A (unitObj B)) ≅ lunitInv A ≫ (𝟙 (unitObj B) ⊗ₘ 𝟙 A)) := by
    ext
    simp only [Cattrace.ZigzagBraided.zbSrcSnk, hbn, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    bicategory
  -- (2) the letterwise transport on the atoms
  have hil : fstR R' (tensorIdIso A (unitObj B)) = sourcePassIdLetter R' A := by
    dsimp only [fstR, siso_letter, siso_id, sobj_letter, sobj_id]
    ext
    simp [fstOf, sigUnit, sourcePassIdLetter, tensorIdLeft, tensorIdIso]
  have hil' : fstR R' (tensorIdIso (unitObj B) A) =
      tensorIdLeft (unitObj B) A (𝟙 R') ≪≫ (tensorFun B).mapId (unitObj B ⊗ A, R') := by
    dsimp only [fstR, siso_letter, siso_id, sobj_letter, sobj_id]
    ext
    simp [fstOf, sigUnit, tensorIdLeft, tensorIdIso]
  have htz : fstR R' (braidUnitInvZeta A) = trComp₂₁ (braidUnitInvZeta A) R' := by
    dsimp only [fstR, siso_comp, siso_letter, sobj_comp, sobj_letter]
    ext
    simp [fstOf, sigComp, trComp₂₁]
  -- (3) the chain outside the slot is the transport of the chain inside
  have hT : (Iso.refl _ ≪⊗≫
        whiskerLeftIso (runitInv A ⊗ₘ 𝟙 R')
          (whiskerRightIso (sourcePassIdLetter R' A) (braid A (unitObj B) ⊗ₘ 𝟙 R')) ≪⊗≫
        whiskerLeftIso (runitInv A ⊗ₘ 𝟙 R') (whiskerLeftIso (braid A (unitObj B) ⊗ₘ 𝟙 R')
          (tensorIdLeft (unitObj B) A (𝟙 R') ≪≫ (tensorFun B).mapId (unitObj B ⊗ A, R')).symm) ≪⊗≫
        whiskerRightIso (trComp₂₁ (braidUnitInvZeta A) R') ((𝟙 (unitObj B) ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R') ≪⊗≫ Iso.refl _ :
        (runitInv A ⊗ₘ 𝟙 R') ≫ (((𝟙 A ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (braid A (unitObj B) ⊗ₘ 𝟙 R')) ≅
          (lunitInv A ⊗ₘ 𝟙 R') ≫ ((𝟙 (unitObj B) ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R')) =
      fstR R' (Iso.refl _ ≪⊗≫
        whiskerLeftIso (runitInv A) (whiskerRightIso (tensorIdIso A (unitObj B)) (braid A (unitObj B))) ≪⊗≫
        whiskerLeftIso (runitInv A) (whiskerLeftIso (braid A (unitObj B)) (tensorIdIso (unitObj B) A).symm) ≪⊗≫
        whiskerRightIso (braidUnitInvZeta A) (𝟙 (unitObj B) ⊗ₘ 𝟙 A) ≪⊗≫ Iso.refl _ :
        runitInv A ≫ ((𝟙 A ⊗ₘ 𝟙 (unitObj B)) ≫ braid A (unitObj B)) ≅ lunitInv A ≫ (𝟙 (unitObj B) ⊗ₘ 𝟙 A)) := by
    ext
    simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc'_iso,
      BicategoricalCoherence.left_iso, BicategoricalCoherence.right'_iso,
      fstR_trans, fstR_symm, fstR_refl, fstR_whiskerLeft, fstR_whiskerRight, fstR_associator, fstR_leftUnitor,
      fstR_rightUnitor, sobj_comp, sobj_letter, sobj_id, hil, hil', htz, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id, id_whiskerRight]
  -- (4) the definition is the transport of the cell inside
  have hF : sourcePassSrcSnk R' (A := A) (𝟙 (unitObj B)) =
      α_ (runitInv A ⊗ₘ 𝟙 R') ((𝟙 A ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') (braid A (unitObj B) ⊗ₘ 𝟙 R') ≪≫
        fstR R' (Cattrace.ZigzagBraided.zbSrcSnk A (𝟙 (unitObj B))) := by
    dsimp only [fstR, siso_comp, siso_letter, sobj_comp, sobj_letter]
    ext
    simp [sourcePassSrcSnk, fstOf, sigComp]
  -- (5) the stated chain: one interchange
  rw [hF, hX, ← hT]
  dsimp only [sobj_comp, sobj_letter]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  -- the inserted letter's unit constraint as ONE letter (`bicategory` does not read the `inv` of a composite isomorphism)
  generalize tensorIdLeft (unitObj B) A (𝟙 R') ≪≫ (tensorFun B).mapId (unitObj B ⊗ A, R') = il'
  calc _ = 𝟙 _ ⊗≫ (runitInv A ⊗ₘ 𝟙 R') ◁ (sourcePassIdLetter R' A).hom ▷ (braid A (unitObj B) ⊗ₘ 𝟙 R') ⊗≫
          (((runitInv A ⊗ₘ 𝟙 R') ≫ (braid A (unitObj B) ⊗ₘ 𝟙 R')) ◁ il'.inv ≫
            (trComp₂₁ (braidUnitInvZeta A) R').hom ▷ ((𝟙 (unitObj B) ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R')) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (runitInv A ⊗ₘ 𝟙 R') ◁ (sourcePassIdLetter R' A).hom ▷ (braid A (unitObj B) ⊗ₘ 𝟙 R') ⊗≫
          ((trComp₂₁ (braidUnitInvZeta A) R').hom ▷ 𝟙 ((unitObj B ⊗ A) ⊗ R') ≫
            (lunitInv A ⊗ₘ 𝟙 R') ◁ il'.inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

variable {R' A : B} (c : unitObj B ⟶ R' ⊗ A)

/-- **(L-c)** `SourcePassLowerCore c`: at `c' = 𝟙 I` the lower route of the source pass is the lower route of the unit core behind
`c`, between the frames. The formal pasting `sourcePassLowerCore_pasting` at the cells of the two routes (table in the module
docstring of `Cattrace.Bicategory.Monoidal.Weak.SourcePass.LowerCoreAbstract`); its five hypotheses: the first cell
(ℓ1) `sourcePassSrcSnk R' c'` of the lower route at the identity (`sourcePassSrcSnk_id_hom`), the composition axiom of `L•` at
`c ⊙ b_{R',A}` (`lunitInvNat_comp_hom`), the split `sourcePassSplit c (𝟙 I)` of its last cell (ℓ6) against the tensorator
(`unitors_inv_equal`), the unit axiom of `a•` (`assocInvNat_id_id_id`), the right unit axiom of `⊗`
(`Pseudofunctor.map₂_right_unitor`). -/
theorem sourcePassLowerCore : SourcePassLowerCore c := by
  have hsp : (sourcePassSplit c (𝟙 (unitObj B))).hom = (tensorLeftComp (unitObj B) c (braid R' A)).inv := by
    simp only [sourcePassSplit, tensorLeftComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
    rw [unitors_inv_equal]
  have hubm : (unitBlockMerge (𝟙 (unitObj B)) (c ≫ braid R' A)).hom =
      (𝟙 (unitObj B) ⊗ₘ (c ≫ braid R' A)) ◁ ((tensorFun B).mapId (unitObj B, A ⊗ R')).hom ≫
        (ρ_ (𝟙 (unitObj B) ⊗ₘ (c ≫ braid R' A))).hom := by
    have h := (tensorFun B).map₂_right_unitor (𝟙 (unitObj B) ×ₘ (c ≫ braid R' A))
    simp only [unitBlockMerge, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
    rw [Iso.inv_comp_eq, unitors_equal]
    exact h
  have h := sourcePassLowerCore_pasting (c := c) (b := braid R' A)
    (sourcePassSrcSnk R' (𝟙 (unitObj B))) (sourcePassIdLetter R' A)
    (tensorIdLeft (unitObj B) A (𝟙 R') ≪≫ (tensorFun B).mapId (unitObj B ⊗ A, R'))
    (trComp₂₁ (braidUnitInvZeta A) R') (lunitInvTensor A R')
    (DualPair.lunitInvNat (c ≫ braid R' A)) (DualPair.lunitInvNat (braid R' A)) (DualPair.lunitInvNat c)
    (assocInvNat (𝟙 (unitObj B)) (𝟙 A) (𝟙 R')) (tensorIdRight (𝟙 (unitObj B)) A R')
    ((tensorFun B).mapId (unitObj B, A ⊗ R')) (unitBlockMerge (𝟙 (unitObj B)) (c ≫ braid R' A))
    (Swallowtail.lunitInvIsoRunitInv (B := B)) (sourcePassSplit c (𝟙 (unitObj B)))
    (tensorLeftComp (unitObj B) c (braid R' A))
    (sourcePassSrcSnk_id_hom R' A) (lunitInvNat_comp_hom c (braid R' A)) hsp
    (assocInvNat_id_id_id (unitObj B) A R') hubm
  unfold SourcePassLowerCore
  ext
  refine (Eq.trans ?_ h).trans ?_
  · simp only [sourcePassLower, sourcePassSourceCellsLower, sourcePassLowerFin, bicategoricalIsoComp, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  · simp only [sourcePassFrameP₂, sourcePassFrameQ₂, sourcePassCoreLower, bicategoricalIsoComp, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
      whiskerRightIso_inv]
    bicategory

end BraidedMonoidalBicategory

end Cattrace
