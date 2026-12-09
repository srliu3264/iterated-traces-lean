import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorCoreAbstract
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Bicategory.Monoidal.Weak.SourcePassUnitCore
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22ANat
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.TensoratorUnitCells
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.AdjunctionTriangle

/-!
# At an identity second source, the mirror route of the source pass is the mirror route of its unit core behind `c`

One theorem, proved, no `sorry` (proved by SHEAF G2 hand pb for G4, 2026-12-02; the text is generated, by the script
`lean/.sandbox/G2/peelback_pb/g4loan_uc/gen/gen_s3.py`):

`sourcePassMirrorCore (c : unitObj B ⟶ R' ⊗ A) : SourcePassMirrorCore c`.

The proposition is that of its statement module, unchanged
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction`):

`sourcePassMirror c (𝟙 (unitObj B)) = sourcePassFrameP₂ c ≪≫ whiskerLeftIso c (sourcePassCoreMirror R' A) ≪≫ (sourcePassFrameQ₂ c).symm`.

The statement module lists it as (M-c), the mirror half of the second step ("at `c' = 𝟙 I` the route is the core route behind `c`") of
its reduction of the source pass; the label (M-c) of the declaration docstring below is that one.

## In words

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `L_W`, `R_W` the
unitors and `L•_W`, `R•_W` their adjoint inverses; `R'`, `A` are 0-cells and `c : I ⟶ R' ⊗ A` is an arbitrary 1-cell.

* `sourcePassMirror c c'` (`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells`), for a second source `c' : I ⟶ Z`, is the
  mirror route of the source pass, from `c ⊙ b_{R',A} ⊙ (R•_A ⊗ U_{R'}) ⊙ ((U_A ⊗ c') ⊗ U_{R'}) ⊙ (b_{A,Z} ⊗ U_{R'})` to
  `R•_I ⊙ (c' ⊗ c) ⊙ (U_Z ⊗ b_{R',A}) ⊙ a•_{Z,A,R'}`. At `c' = 𝟙 I` its cells are: `sourcePassBack R' (𝟙 I)` (`R'` carried back across `R•_A` and
  the identity letter `(U_A ⊗ U_I) ⊗ U_{R'}`: two tensorators around the inverse of a pseudonaturality square of `b`);
  `runitInvTensor R' A : U_{R'} ⊗ R•_A ≅ R•_{R'⊗A} ⊙ a_{R',A,I}`; the pseudonaturality of `R•` at `c`; the inverse of the pseudonaturality square
  of `a` at `(U_{R'}, U_A, U_I)` with a unit constraint of `⊗`; the merge `blockUnitMerge c (𝟙 I)`; the three structural cells
  `sourcePassHex R' A I`; the pseudonaturality square of `b` at `(c, U_I)`; `braidUnitRunitInvIso : R•_I ⊙ b_{I,I} ≅ R•_I` (the cell `β_I`).
* `sourcePassCoreMirror R' A` (`Cattrace.Bicategory.Monoidal.Weak.SourcePassUnitCore`) is the mirror route of the unit core, from
  `b_{R',A} ⊙ (R•_A ⊗ U_{R'}) ⊙ (b_{A,I} ⊗ U_{R'})` to `L•_{R'⊗A} ⊙ (U_I ⊗ b_{R',A}) ⊙ a•_{I,A,R'}`: the inverse of the pseudonaturality square of `b`
  at `(U_{R'}, R•_A)`, `runitInvTensor R' A`, the same three structural cells (`sourcePassCoreHex R' A`, equal to `sourcePassHex R' A I` by
  `rfl`), and `ζ•_{R'⊗A} = braidUnitInvZeta (R' ⊗ A) : R•_{R'⊗A} ⊙ b_{R'⊗A,I} ≅ L•_{R'⊗A}`.
* The frames (the statement module): `sourcePassFrameP₂ c` removes the identity letter `(U_A ⊗ U_I) ⊗ U_{R'}` from the source word
  (`sourcePassIdLetter R' A`); `sourcePassFrameQ₂ c` turns `R•_I` into `L•_I` (`Swallowtail.lunitInvIsoRunitInv`, inverted) and applies
  the pseudonaturality of `L•` at `c`.

The theorem says: with the second source an identity, the mirror route is the core route whiskered by `c`, between the two frames.

## The class

The theorem binds `SymmetricMonoidalBicategoryWeak`, the class over which its statement module is typed; the unit core is typed over
`BraidedMonoidalBicategoryHexStructWeak`. No sink, no box, no syllepsis cell, no triangle 2-cell of a dual pair occurs.

## Proof

Both sides unfold to chains of whiskered cells; they are equal by `SourcePassMirrorCoreAbstract.sourcePassMirrorCore_abs` (any
bicategory, one letter per 1-cell and per cell; `Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorCoreAbstract`),
whose five hypotheses are closed by:

* `hBk` — `sourcePassBack R' (𝟙 I)` is: the identity letter removed, the inverse of the pseudonaturality square of `b` at `(U_{R'}, R•_A)`,
  the identity letter `U_{R'} ⊗ (U_A ⊗ U_I)` restored. From the naturality of the square of `b` in its 1-cell (`braidNat_natural_inv`,
  `Cattrace.Bicategory.Monoidal.BraidingNaturality`) at `R•_A ≅ R•_A ⊙ (U_A ⊗ U_I)`, the naturality of the two tensorators
  (`tensorRightComp_inv_natural_right`, `Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`;
  `MonoidalBicategory.tensorLeftComp_inv_natural_right`, `Cattrace.Bicategory.Monoidal.TensoratorUnitCells`) and their unit laws
  (`tensorRightComp_inv_unit_right`, `tensorLeftComp_inv_unit`, `Cattrace.Bicategory.Monoidal.TensoratorUnitCells`);
* `hM4` — the unit axiom of the pseudonatural associator, `assocNat_id_id_id_hom`
  (`Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22ANat`);
* `hM5` — the right-unitor axiom of the pseudofunctor `⊗` (Mathlib's `Pseudofunctor.map₂_right_unitor`, with
  `Bicategory.unitors_equal`);
* `hNat` — `ζ•` is natural at `c`: `braidUnitZeta_naturality c` (`Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`) carried through the
  two variations that define `braidUnitInvZeta` (`IsModif.varSrcLast`, `IsModif.varTgtFirst`,
  `Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif`) with `lunitUnit_isModif c`, `runitCounit_isModif c`
  (`Cattrace.Bicategory.Monoidal.ModificationAxioms`);
* `hUA` — the unit absorption: `braidUnitRunitInvIso` is `braidUnitInvZeta I` followed by `Swallowtail.lunitInvIsoRunitInv` (on the
  `hom`s). By `SourcePassMirrorCoreAbstract.sourcePassUnitAbsorb_abs` from the left triangle identity of `L_I ⊣ L•_I`
  (`lunitAdj I`), the right triangle identity of `R_I ⊣ R•_I` (`runitAdj I`; both `Cattrace.Bicategory.Monoidal.TriangleAdjunction`
  with `Cattrace.Bicategory.AdjunctionTriangle`) and `(β_I ▷ R_I) ; l° = (b_{I,I} ◁ υ_I⁻¹) ; ζ_I`, the landed
  `braidUnitBeta_whiskerRight_runit_weak` (`Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak`, node
  `lem_braiding_unit_2cells_agree_weak`).

`hUA` is the one place of the statement where two trivializations of the unit are compared: `β_I` on the left side, `ζ•` and `υ_I` on
the right. The two pastes are closed by the tactic `bicategory` after the cells are written out.

**Source.** No document states it. It is one of the four reduction statements of its statement module, whose theorems
`sourcePassSquareUpTo_of_core` and `sourcePassSquare_of_core` take it as a hypothesis.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R' A : B}

/-- **(M-c)**: at `c' = 𝟙 I` the mirror route of the source pass is the mirror route of the unit core behind `c`, between the frames
(the statement `SourcePassMirrorCore c`). -/
theorem sourcePassMirrorCore (c : unitObj B ⟶ R' ⊗ A) : SourcePassMirrorCore c := by
  -- (hBk) (m1) at the identity letter
  have hBk : (𝟙 (braid R' A ≫ (runitInv A ⊗ₘ 𝟙 R') ≫ ((𝟙 A ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) ⊗≫ (sourcePassBack R' (𝟙 (unitObj B)) ≪⊗≫ Iso.refl _ : braid R' A ≫ (runitInv A ⊗ₘ 𝟙 R') ≫ ((𝟙 A ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≅ (𝟙 R' ⊗ₘ runitInv A) ≫ (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (unitObj B))) ≫ braid R' (A ⊗ unitObj B)).hom ⊗≫ 𝟙 ((𝟙 R' ⊗ₘ runitInv A) ≫ (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (unitObj B))) ≫ braid R' (A ⊗ unitObj B)) : braid R' A ≫ (runitInv A ⊗ₘ 𝟙 R') ≫ ((𝟙 A ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ⟶ (𝟙 R' ⊗ₘ runitInv A) ≫ (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (unitObj B))) ≫ braid R' (A ⊗ unitObj B)) = 𝟙 (braid R' A ≫ (runitInv A ⊗ₘ 𝟙 R') ≫ ((𝟙 A ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) ⊗≫ (braid R' A ≫ (runitInv A ⊗ₘ 𝟙 R')) ◁ (sourcePassIdLetter R' A).hom ⊗≫ (braidNat (𝟙 R') (runitInv A)).symm.hom ⊗≫ ((𝟙 R' ⊗ₘ runitInv A)) ◁ ((tensorIdRight (𝟙 R') A (unitObj B) ≪≫ (tensorFun B).mapId (R', A ⊗ unitObj B)).inv ▷ (braid R' (A ⊗ unitObj B))) ⊗≫ 𝟙 ((𝟙 R' ⊗ₘ runitInv A) ≫ (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (unitObj B))) ≫ braid R' (A ⊗ unitObj B)) := by
    -- the unit constraint `ι_{A,I} : U_A ⊗ U_I ≅ U_{A⊗I}` of `⊗`, as a letter
    obtain ⟨ι, hι⟩ : ∃ ι : 𝟙 A ⊗ₘ 𝟙 (unitObj B) ≅ 𝟙 (A ⊗ unitObj B), ι = (tensorFun B).mapId (A, unitObj B) :=
      ⟨_, rfl⟩
    -- `θ⁻¹ = r°⁻¹ ; (R•_A ◁ ι⁻¹) : R•_A ⟶ R•_A ⊙ (U_A ⊗ U_I)` under `− ⊗ U_{R'}` splits
    have hs₁ : (tensorFun B).map₂ (a := (A, R')) (b := (A ⊗ unitObj B, R'))
          (((ρ_ (runitInv A)).inv ≫ runitInv A ◁ ι.inv) ×ₘ 𝟙 (𝟙 R')) =
        (tensorFun B).map₂ (a := (A, R')) (b := (A ⊗ unitObj B, R')) ((ρ_ (runitInv A)).inv ×ₘ 𝟙 (𝟙 R')) ≫
          (tensorFun B).map₂ (a := (A, R')) (b := (A ⊗ unitObj B, R')) ((runitInv A ◁ ι.inv) ×ₘ 𝟙 (𝟙 R')) := by
      rw [← PrelaxFunctor.map₂_comp]
      congr 1
      exact Prod.ext (by simp) (by simp)
    -- and under `U_{R'} ⊗ −`
    have hs₂ : (tensorFun B).map₂ (a := (R', A)) (b := (R', A ⊗ unitObj B))
          (𝟙 (𝟙 R') ×ₘ ((ρ_ (runitInv A)).inv ≫ runitInv A ◁ ι.inv)) =
        (tensorFun B).map₂ (a := (R', A)) (b := (R', A ⊗ unitObj B)) (𝟙 (𝟙 R') ×ₘ (ρ_ (runitInv A)).inv) ≫
          (tensorFun B).map₂ (a := (R', A)) (b := (R', A ⊗ unitObj B)) (𝟙 (𝟙 R') ×ₘ (runitInv A ◁ ι.inv)) := by
      rw [← PrelaxFunctor.map₂_comp]
      congr 1
      exact Prod.ext (by simp) (by simp)
    -- (X1) `(θ⁻¹ ⊗ U_{R'}) ; tensorRightComp⁻¹ = r°⁻¹ ; ((R•_A ⊗ U_{R'}) ◁ (ι_{A⊗I,R'}⁻¹ ; (ι⁻¹ ⊗ U_{R'})))`
    have hX1 : (tensorFun B).map₂ (a := (A, R')) (b := (A ⊗ unitObj B, R'))
          (((ρ_ (runitInv A)).inv ≫ runitInv A ◁ ι.inv) ×ₘ 𝟙 (𝟙 R')) ≫
          (tensorRightComp (runitInv A) (𝟙 A ⊗ₘ 𝟙 (unitObj B)) R').inv =
        (ρ_ (runitInv A ⊗ₘ 𝟙 R')).inv ≫
          (runitInv A ⊗ₘ 𝟙 R') ◁ (((tensorFun B).mapId (A ⊗ unitObj B, R')).inv ≫
            (tensorFun B).map₂ (a := (A ⊗ unitObj B, R')) (b := (A ⊗ unitObj B, R')) (ι.inv ×ₘ 𝟙 (𝟙 R'))) := by
      rw [hs₁, Category.assoc, tensorRightComp_inv_natural_right, ← Category.assoc, tensorRightComp_inv_unit_right,
        Category.assoc, ← Bicategory.whiskerLeft_comp]
    -- (X2) `(U_{R'} ⊗ θ⁻¹) ; tensorLeftComp⁻¹ = r°⁻¹ ; ((U_{R'} ⊗ R•_A) ◁ (ι_{R',A⊗I}⁻¹ ; (U_{R'} ⊗ ι⁻¹)))`
    have hX2 : (tensorFun B).map₂ (a := (R', A)) (b := (R', A ⊗ unitObj B))
          (𝟙 (𝟙 R') ×ₘ ((ρ_ (runitInv A)).inv ≫ runitInv A ◁ ι.inv)) ≫
          (tensorLeftComp R' (runitInv A) (𝟙 A ⊗ₘ 𝟙 (unitObj B))).inv =
        (ρ_ (𝟙 R' ⊗ₘ runitInv A)).inv ≫
          (𝟙 R' ⊗ₘ runitInv A) ◁ (((tensorFun B).mapId (R', A ⊗ unitObj B)).inv ≫
            (tensorFun B).map₂ (a := (R', A ⊗ unitObj B)) (b := (R', A ⊗ unitObj B)) (𝟙 (𝟙 R') ×ₘ ι.inv)) := by
      rw [hs₂, Category.assoc, MonoidalBicategory.tensorLeftComp_inv_natural_right, ← Category.assoc,
        tensorLeftComp_inv_unit, Category.assoc, ← Bicategory.whiskerLeft_comp]
    -- the naturality of `b_{(U_{R'}, −)}` in the 1-cell, at `θ⁻¹`
    have hN := braidNat_natural_inv (f := 𝟙 R') (f₁ := 𝟙 R') (g := runitInv A)
      (g₁ := runitInv A ≫ (𝟙 A ⊗ₘ 𝟙 (unitObj B))) (𝟙 (𝟙 R')) ((ρ_ (runitInv A)).inv ≫ runitInv A ◁ ι.inv)
    -- (m1) at the identity letter, the identity letter moved to the left
    have hcore : braid R' A ◁ ((ρ_ (runitInv A ⊗ₘ 𝟙 R')).inv ≫
            (runitInv A ⊗ₘ 𝟙 R') ◁ (((tensorFun B).mapId (A ⊗ unitObj B, R')).inv ≫
              (tensorFun B).map₂ (a := (A ⊗ unitObj B, R')) (b := (A ⊗ unitObj B, R')) (ι.inv ×ₘ 𝟙 (𝟙 R')))) ≫
          (sourcePassBack R' (𝟙 (unitObj B))).hom =
        (braidNat (𝟙 R') (runitInv A)).inv ≫
          ((ρ_ (𝟙 R' ⊗ₘ runitInv A)).inv ≫
            (𝟙 R' ⊗ₘ runitInv A) ◁ (((tensorFun B).mapId (R', A ⊗ unitObj B)).inv ≫
              (tensorFun B).map₂ (a := (R', A ⊗ unitObj B)) (b := (R', A ⊗ unitObj B)) (𝟙 (𝟙 R') ×ₘ ι.inv))) ▷
            braid R' (A ⊗ unitObj B) := by
      rw [← hX1, ← hX2]
      show braid R' A ◁ (_ ≫ (tensorRightComp (runitInv A) (𝟙 A ⊗ₘ 𝟙 (unitObj B)) R').inv) ≫
          braid R' A ◁ (tensorRightComp (runitInv A) (𝟙 A ⊗ₘ 𝟙 (unitObj B)) R').hom ≫
          (braidNat (𝟙 R') (runitInv A ≫ (𝟙 A ⊗ₘ 𝟙 (unitObj B)))).inv ≫
          (tensorLeftComp R' (runitInv A) (𝟙 A ⊗ₘ 𝟙 (unitObj B))).inv ▷ braid R' (A ⊗ unitObj B) = _
      rw [Bicategory.whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc, reassoc_of% hN,
        Bicategory.comp_whiskerRight]
    -- solved for (m1)
    have hB : (sourcePassBack R' (𝟙 (unitObj B))).hom =
        braid R' A ◁ ((runitInv A ⊗ₘ 𝟙 R') ◁ (sourcePassIdLetter R' A).hom ≫ (ρ_ (runitInv A ⊗ₘ 𝟙 R')).hom) ≫
          (braidNat (𝟙 R') (runitInv A)).inv ≫
          ((ρ_ (𝟙 R' ⊗ₘ runitInv A)).inv ≫
            (𝟙 R' ⊗ₘ runitInv A) ◁
              (tensorIdRight (𝟙 R') A (unitObj B) ≪≫ (tensorFun B).mapId (R', A ⊗ unitObj B)).inv) ▷
            braid R' (A ⊗ unitObj B) := by
      subst hι
      exact (Iso.inv_comp_eq (whiskerLeftIso (braid R' A)
        (whiskerLeftIso (runitInv A ⊗ₘ 𝟙 R') (sourcePassIdLetter R' A) ≪≫ ρ_ (runitInv A ⊗ₘ 𝟙 R')))).mp hcore
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom]
    rw [hB]
    simp only [Iso.trans_inv]
    bicategory
  -- (hM4) (m4) at identities
  have hM4 : (𝟙 (assoc R' A (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (unitObj B)))) ⊗≫ ((assocNat (𝟙 R') (𝟙 A) (𝟙 (unitObj B))).symm ≪≫ whiskerRightIso (tensorIdLeft R' A (𝟙 (unitObj B))) (assoc R' A (unitObj B))).hom ⊗≫ 𝟙 ((𝟙 (R' ⊗ A) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc R' A (unitObj B)) : assoc R' A (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (unitObj B))) ⟶ (𝟙 (R' ⊗ A) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc R' A (unitObj B)) = 𝟙 (assoc R' A (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (unitObj B)))) ⊗≫ (assoc R' A (unitObj B)) ◁ (tensorIdRight (𝟙 R') A (unitObj B) ≪≫ (tensorFun B).mapId (R', A ⊗ unitObj B)).hom ⊗≫ ((tensorFun B).mapId (R' ⊗ A, unitObj B)).inv ▷ (assoc R' A (unitObj B)) ⊗≫ 𝟙 ((𝟙 (R' ⊗ A) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc R' A (unitObj B)) := by
    have h := assocNat_id_id_id_hom R' A (unitObj B)
    have hinv : (assocNat (𝟙 R') (𝟙 A) (𝟙 (unitObj B))).inv =
        assoc R' A (unitObj B) ◁
            ((tensorIdRight (𝟙 R') A (unitObj B)).hom ≫ ((tensorFun B).mapId (R', A ⊗ unitObj B)).hom) ≫
          (ρ_ (assoc R' A (unitObj B))).hom ≫ (λ_ (assoc R' A (unitObj B))).inv ≫
          (((tensorFun B).mapId (R' ⊗ A, unitObj B)).inv ≫ (tensorIdLeft R' A (𝟙 (unitObj B))).inv) ▷
            assoc R' A (unitObj B) := by
      rw [← cancel_epi (assocNat (𝟙 R') (𝟙 A) (𝟙 (unitObj B))).hom, Iso.hom_inv_id, h]
      simp
    have e : ((assocNat (𝟙 R') (𝟙 A) (𝟙 (unitObj B))).symm ≪≫
          whiskerRightIso (tensorIdLeft R' A (𝟙 (unitObj B))) (assoc R' A (unitObj B))).hom =
        assoc R' A (unitObj B) ◁
            ((tensorIdRight (𝟙 R') A (unitObj B)).hom ≫ ((tensorFun B).mapId (R', A ⊗ unitObj B)).hom) ≫
          (ρ_ (assoc R' A (unitObj B))).hom ≫ (λ_ (assoc R' A (unitObj B))).inv ≫
          ((tensorFun B).mapId (R' ⊗ A, unitObj B)).inv ▷ assoc R' A (unitObj B) := by
      show (assocNat (𝟙 R') (𝟙 A) (𝟙 (unitObj B))).inv ≫
        (tensorIdLeft R' A (𝟙 (unitObj B))).hom ▷ assoc R' A (unitObj B) = _
      rw [hinv]
      simp
    have e2 : (tensorIdRight (𝟙 R') A (unitObj B) ≪≫ (tensorFun B).mapId (R', A ⊗ unitObj B)).hom =
        (tensorIdRight (𝟙 R') A (unitObj B)).hom ≫ ((tensorFun B).mapId (R', A ⊗ unitObj B)).hom := rfl
    rw [e, e2]
    bicategory
  -- (hM5) (m5) at an identity
  have hM5 : (𝟙 ((c ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (R' ⊗ A) ⊗ₘ 𝟙 (unitObj B))) ⊗≫ (blockUnitMerge c (𝟙 (unitObj B))).hom ⊗≫ 𝟙 ((c ⊗ₘ 𝟙 (unitObj B))) : (c ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (R' ⊗ A) ⊗ₘ 𝟙 (unitObj B)) ⟶ (c ⊗ₘ 𝟙 (unitObj B))) = 𝟙 ((c ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (R' ⊗ A) ⊗ₘ 𝟙 (unitObj B))) ⊗≫ ((c ⊗ₘ 𝟙 (unitObj B))) ◁ ((tensorFun B).mapId (R' ⊗ A, unitObj B)).hom ⊗≫ 𝟙 ((c ⊗ₘ 𝟙 (unitObj B))) := by
    have h : (blockUnitMerge c (𝟙 (unitObj B))).hom =
        (c ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorFun B).mapId (R' ⊗ A, unitObj B)).hom ≫ (ρ_ (c ⊗ₘ 𝟙 (unitObj B))).hom := by
      have h' := (tensorFun B).map₂_right_unitor (c ×ₘ 𝟙 (unitObj B))
      rw [← Iso.inv_comp_eq] at h'
      refine Eq.trans ?_ h'
      have hu : λ_ (𝟙 (unitObj B)) = ρ_ (𝟙 (unitObj B)) := Iso.ext unitors_equal
      simp only [blockUnitMerge, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, hu]
      rfl
    rw [h]
    bicategory
  -- (hNat) the modification axiom of `ζ•` at `c`
  have hNat : (𝟙 (c ≫ runitInv (R' ⊗ A) ≫ braid (R' ⊗ A) (unitObj B)) ⊗≫ (DualPair.runitInvNat c).inv ▷ (braid (R' ⊗ A) (unitObj B)) ⊗≫ (runitInv (unitObj B)) ◁ (braidNat c (𝟙 (unitObj B))).hom ⊗≫ (braidUnitInvZeta (unitObj B)).hom ▷ ((𝟙 (unitObj B) ⊗ₘ c)) ⊗≫ 𝟙 (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ c)) : c ≫ runitInv (R' ⊗ A) ≫ braid (R' ⊗ A) (unitObj B) ⟶ lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ c)) = 𝟙 (c ≫ runitInv (R' ⊗ A) ≫ braid (R' ⊗ A) (unitObj B)) ⊗≫ (c) ◁ (braidUnitInvZeta (R' ⊗ A)).hom ⊗≫ (DualPair.lunitInvNat c).inv ⊗≫ 𝟙 (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ c)) := by
    have h₀ : IsModif (compNat (braidNat c (𝟙 (unitObj B))) (lunitNat c)) (runitNat c)
        (braidUnitZetaIso (R' ⊗ A)).hom (braidUnitZetaIso (unitObj B)).hom := braidUnitZeta_naturality c
    have hζ : IsModif (compNat (runitInvNaturality c) (braidNat c (𝟙 (unitObj B)))) (lunitInvNaturality c)
        (braidUnitInvZeta (R' ⊗ A)).hom (braidUnitInvZeta (unitObj B)).hom := by
      unfold braidUnitInvZeta
      exact IsModif.varTgtFirst (runitCounit_isModif c) (IsModif.varSrcLast (lunitUnit_isModif c) h₀)
    have e := hζ.eq
    rw [compNat_hom] at e
    refine Eq.trans ?_ (e.symm.trans ?_)
    · simp only [DualPair.runitInvNat, Iso.symm_inv]
      bicategory
    · simp only [DualPair.lunitInvNat, Iso.symm_inv]
      bicategory
  -- (hUA) the unit absorption
  have hUA : (𝟙 (runitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) ⊗≫ (braidUnitRunitInvIso (B := B)).hom ⊗≫ 𝟙 (runitInv (unitObj B)) : runitInv (unitObj B) ≫ braid (unitObj B) (unitObj B) ⟶ runitInv (unitObj B)) = 𝟙 (runitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) ⊗≫ (braidUnitInvZeta (unitObj B)).hom ⊗≫ (Swallowtail.lunitInvIsoRunitInv (B := B)).hom ⊗≫ 𝟙 (runitInv (unitObj B)) := by
    refine Eq.trans ?h1 ((SourcePassMirrorCoreAbstract.sourcePassUnitAbsorb_abs (p := unitObj B) (q := unitObj B ⊗ unitObj B) (Ri := runitInv (unitObj B)) (b := braid (unitObj B) (unitObj B)) (L := lunit (unitObj B)) (Li := lunitInv (unitObj B)) (R := runit (unitObj B))
      (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B)) (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B)) (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B)) (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B)) (braidUnitZetaIso (unitObj B)) (unitorsAgreeIso (B := B)) (braidUnitBetaIso (B := B)) ?hL ?hR ?hβ).symm.trans ?h2)
    case hL =>
      -- the left triangle of `L_I ⊣ L•_I`
      have h : (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B)).hom ▷ lunit (unitObj B) ≫
          (α_ (lunit (unitObj B)) (lunitInv (unitObj B)) (lunit (unitObj B))).hom ≫
          lunit (unitObj B) ◁ (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B)).hom =
          (λ_ (lunit (unitObj B))).hom ≫ (ρ_ (lunit (unitObj B))).inv :=
        (lunitAdj (unitObj B)).left_triangle_explicit
      calc _ = (λ_ (lunit (unitObj B))).inv ≫
            ((Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B)).hom ▷ lunit (unitObj B) ≫
              (α_ (lunit (unitObj B)) (lunitInv (unitObj B)) (lunit (unitObj B))).hom ≫
              lunit (unitObj B) ◁ (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B)).hom) ≫
            (ρ_ (lunit (unitObj B))).hom := by bicategory
        _ = (λ_ (lunit (unitObj B))).inv ≫ ((λ_ (lunit (unitObj B))).hom ≫ (ρ_ (lunit (unitObj B))).inv) ≫
            (ρ_ (lunit (unitObj B))).hom :=
          congrArg (fun t => (λ_ (lunit (unitObj B))).inv ≫ t ≫ (ρ_ (lunit (unitObj B))).hom) h
        _ = _ := by bicategory
    case hR =>
      -- the right triangle of `R_I ⊣ R•_I`
      have h : runitInv (unitObj B) ◁ (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B)).hom ≫
          (α_ (runitInv (unitObj B)) (runit (unitObj B)) (runitInv (unitObj B))).inv ≫
          (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B)).hom ▷ runitInv (unitObj B) =
          (ρ_ (runitInv (unitObj B))).hom ≫ (λ_ (runitInv (unitObj B))).inv :=
        (runitAdj (unitObj B)).right_triangle_explicit
      calc _ = (ρ_ (runitInv (unitObj B))).inv ≫
            (runitInv (unitObj B) ◁ (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B)).hom ≫
              (α_ (runitInv (unitObj B)) (runit (unitObj B)) (runitInv (unitObj B))).inv ≫
              (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B)).hom ▷ runitInv (unitObj B)) ≫
            (λ_ (runitInv (unitObj B))).hom := by bicategory
        _ = (ρ_ (runitInv (unitObj B))).inv ≫ ((ρ_ (runitInv (unitObj B))).hom ≫ (λ_ (runitInv (unitObj B))).inv) ≫
            (λ_ (runitInv (unitObj B))).hom :=
          congrArg (fun t => (ρ_ (runitInv (unitObj B))).inv ≫ t ≫ (λ_ (runitInv (unitObj B))).hom) h
        _ = _ := by bicategory
    case hβ =>
      -- the `β`-form of `lem_braiding_unit_2cells_agree_weak`
      have h : (braidUnitBetaIso (B := B)).hom ▷ runit (unitObj B) ≫ (λ_ (runit (unitObj B))).hom =
          braid (unitObj B) (unitObj B) ◁ (unitorsAgreeIso (B := B)).inv ≫ (braidUnitZetaIso (unitObj B)).hom :=
        braidUnitBeta_whiskerRight_runit_weak
      calc _ = braid (unitObj B) (unitObj B) ◁ (unitorsAgreeIso (B := B)).inv ≫ (braidUnitZetaIso (unitObj B)).hom := by
            bicategory
        _ = (braidUnitBetaIso (B := B)).hom ▷ runit (unitObj B) ≫ (λ_ (runit (unitObj B))).hom := h.symm
        _ = _ := by bicategory
    case h1 =>
      simp only [braidUnitRunitInvIso, Iso.trans_hom, whiskerLeftIso_hom]
      bicategory
    case h2 =>
      -- `ζ•_I` and `υ•_I` written out (both by `rfl`)
      have e1 : (braidUnitInvZeta (unitObj B)).hom =
          runitInv (unitObj B) ◁ ((ρ_ (braid (unitObj B) (unitObj B))).inv ≫
              braid (unitObj B) (unitObj B) ◁ (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B)).hom ≫
              (α_ (braid (unitObj B) (unitObj B)) (lunit (unitObj B)) (lunitInv (unitObj B))).inv ≫
              (braidUnitZetaIso (unitObj B)).hom ▷ lunitInv (unitObj B)) ≫
            (α_ (runitInv (unitObj B)) (runit (unitObj B)) (lunitInv (unitObj B))).inv ≫
            (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B)).hom ▷ lunitInv (unitObj B) ≫
            (λ_ (lunitInv (unitObj B))).hom := rfl
      have e2 : (Swallowtail.lunitInvIsoRunitInv (B := B)).hom =
          (ρ_ (lunitInv (unitObj B))).inv ≫
            lunitInv (unitObj B) ◁ ((Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B)).hom ≫
              (unitorsAgreeIso (B := B)).inv ▷ runitInv (unitObj B)) ≫
            (α_ (lunitInv (unitObj B)) (lunit (unitObj B)) (runitInv (unitObj B))).inv ≫
            (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B)).hom ▷ runitInv (unitObj B) ≫
            (λ_ (runitInv (unitObj B))).hom := rfl
      rw [e1, e2]
      bicategory
  have key := SourcePassMirrorCoreAbstract.sourcePassMirrorCore_abs
    (sourcePassBack R' (𝟙 (unitObj B)) ≪⊗≫ Iso.refl _ : braid R' A ≫ (runitInv A ⊗ₘ 𝟙 R') ≫ ((𝟙 A ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≅ (𝟙 R' ⊗ₘ runitInv A) ≫ (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (unitObj B))) ≫ braid R' (A ⊗ unitObj B))
    (runitInvTensor R' A)
    (DualPair.runitInvNat c)
    ((assocNat (𝟙 R') (𝟙 A) (𝟙 (unitObj B))).symm ≪≫ whiskerRightIso (tensorIdLeft R' A (𝟙 (unitObj B))) (assoc R' A (unitObj B)))
    (blockUnitMerge c (𝟙 (unitObj B)))
    (sourcePassHex R' A (unitObj B))
    (braidNat c (𝟙 (unitObj B)))
    (braidUnitRunitInvIso (B := B))
    (sourcePassIdLetter R' A)
    (tensorIdRight (𝟙 R') A (unitObj B) ≪≫ (tensorFun B).mapId (R', A ⊗ unitObj B))
    ((tensorFun B).mapId (R' ⊗ A, unitObj B))
    (braidNat (𝟙 R') (runitInv A)).symm
    (braidUnitInvZeta (R' ⊗ A))
    (DualPair.lunitInvNat c)
    (Swallowtail.lunitInvIsoRunitInv (B := B))
    (braidUnitInvZeta (unitObj B))
    hBk hM4 hM5 hNat hUA
  have hHex : sourcePassCoreHex R' A = sourcePassHex R' A (unitObj B) := rfl
  unfold SourcePassMirrorCore
  apply Iso.ext
  refine Eq.trans ?_ (key.trans ?_)
  · simp only [sourcePassMirror, sourcePassSourceCells, sourcePassAbsorb, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
      Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  · simp only [sourcePassFrameP₂, sourcePassFrameQ₂, sourcePassCoreMirror, hHex, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
      Iso.symm_hom, Iso.trans_inv, Iso.refl_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv]
    bicategory

end BraidedMonoidalBicategory

end Cattrace
