import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions
import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.BraidingUnitNaturality
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.WhiskerNatLean
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The swap of a scalar box is natural in the strand

Two theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand S1W, 2026-12-02). The main one:

`TwoDualizableData.bigSqBoxSwap_strand g s : BigSqBoxSwapStrand g s` for EVERY 1-cell `g : X ⟶ Y` and every scalar `s : I ⟶ I`.

The proposition is that of its statement module, unchanged (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions`, where it
carries the label (c4)).

## In words

`I` is the unit 0-cell, `U` an identity 1-cell, `b` the braiding, `L`, `R` the unitors, `L•`, `R•` their adjoint inverses. The RIGHT
scalar box is `[s]_R = Cattrace.ScalarBox.scalarBox s = R•_X ⊙ (U_X ⊗ s) ⊙ R_X`, the LEFT one `[s]_L = scalarBoxL s = L•_X ⊙ (s ⊗ U_X) ⊙ L_X`, with
centralities `cR_g = Cattrace.ScalarBox.scalarBoxNat g s` (`Cattrace.Bicategory.Monoidal.ScalarBox`) and `cL_g = scalarBoxLNat g s`
(`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`). The swap `ℓ_X = bigSqBoxSwap X s : [s]_R ≅ [s]_L`
(`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`) has three cells: `m_X = runitInv_iso_lunitInv_braidUnit X : R•_X ≅ L•_X ⊙ b_{I,X}`,
the pseudonaturality square `braidNat s (𝟙 X)` of the braiding at `(s, U_X)` inverted, and the unit cell
`u_X = braidUnitUIso X : b_{I,X} ⊙ R_X ≅ L_X` (`Cattrace.Bicategory.Monoidal.BraidingUnit`).

* `bigSqBoxSwap_strand g s`: `(ℓ_X ▷ g) ; cL_g = cR_g ; (g ◁ ℓ_Y)` — the swap intertwines the centrality of the right box with that of
  the left box.
* `braidNat_scalar_isModif g s` — the modification axiom of the family `braidNat s (𝟙 −)` at `g`, in the form `IsModif`: between the
  block interchange `blockInterchange s g` pasted with `braidNat (𝟙 I) g`, and `braidNat (𝟙 I) g` pasted with
  `(blockInterchange g s).symm`.

It is used at the sink of raw events and at the braiding `g = b_{A,A'}`
(`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapClosing`). No datum of a dualizable 0-cell and no duality 2-cell occurs.

## The class

The two theorems bind `SymmetricMonoidalBicategoryWeak`, the class over which the swap and the proposition are typed.

## Proofs

In the componentwise calculus of modifications (`IsModif`, `Cattrace.Bicategory.ComponentModification`; naturality squares are
pasted by `compNat`):

* `braidNat_scalar_isModif`: the interchanger of the braiding with a pair of squares, `braidNat_interchange`
  (`Cattrace.Bicategory.Monoidal.ModificationAxioms`), at the unit squares `λ_s ; ρ_s⁻¹` of `s` and `ρ_g ; λ_g⁻¹` of `g`; their
  `⊗`-images are the block interchanges by `blockInterchange_eq_postNat` (`Cattrace.Bicategory.Monoidal.SlotRemovalSteps`) and
  `postNat_symm'` (`Cattrace.Bicategory.Monoidal.WhiskerNatLean`).
* `bigSqBoxSwap_strand`: the three cells of the swap satisfy the modification axiom at `g` — `m` by the landed
  `runitInv_iso_lunitInv_braidUnit_natural g` (`Cattrace.Bicategory.Monoidal.BraidingUnitNaturality`), whose statement is that
  axiom written out; the braiding's cell by `braidNat_scalar_isModif g s` inverted; `u` by `braidUnitU_naturality g`
  (`Cattrace.Bicategory.Monoidal.BraidingUnit`) — each whiskered into its place (`IsModif.whiskerLeft`, `IsModif.whiskerRight`);
  `IsModif.bicategoricalIsoComp` composes them along the definition of `bigSqBoxSwap` (the side conditions by the tactic
  `bicategory`). The two outer composite squares are the inverted centralities `(Cattrace.ScalarBox.scalarBoxNat g s).symm` and
  `(scalarBoxLNat g s).symm` (unfolding and `bicategory`), and the axiom, read as an equation, is the proposition after one
  rearrangement.

**Source.** No document states it; it is one of the five region statements into which
`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions` cuts the swap of the two exits of a scalar box (G4's direct route
for the weak big square).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The modification axiom of the braiding's cell `b_{(s, U_X)}` at a 1-cell `g`: between the block interchange of `s` and `g` followed
by `b_{(U_I, g)}`, and `b_{(U_I, g)}` followed by the (inverted) block interchange of `g` and `s`. -/
theorem braidNat_scalar_isModif {X Y : B} (g : X ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    IsModif (compNat (blockInterchange s g) (braidNat (𝟙 (unitObj B)) g))
      (compNat (braidNat (𝟙 (unitObj B)) g) (blockInterchange g s).symm)
      (braidNat s (𝟙 Y)).hom (braidNat s (𝟙 X)).hom := by
  have hjG : postNat (tensorFun B) (Iso.prod (ρ_ g ≪≫ (λ_ g).symm) (λ_ s ≪≫ (ρ_ s).symm)) =
      (blockInterchange g s).symm := by
    calc postNat (tensorFun B) (Iso.prod (ρ_ g ≪≫ (λ_ g).symm) (λ_ s ≪≫ (ρ_ s).symm))
        = postNat (tensorFun B) (Iso.prod (λ_ g ≪≫ (ρ_ g).symm) (ρ_ s ≪≫ (λ_ s).symm)).symm := rfl
      _ = (postNat (tensorFun B) (Iso.prod (λ_ g ≪≫ (ρ_ g).symm) (ρ_ s ≪≫ (λ_ s).symm))).symm :=
          (postNat_symm' _ _).symm
      _ = (blockInterchange g s).symm := by rw [blockInterchange_eq_postNat]
  have h := braidNat_interchange (λ_ s ≪≫ (ρ_ s).symm) (ρ_ g ≪≫ (λ_ g).symm)
  rw [← blockInterchange_eq_postNat s g, hjG] at h
  exact h

/-- **(c4)**: `bigSqBoxSwap` is natural in the strand, at every 1-cell `g`. -/
theorem bigSqBoxSwap_strand {X Y : B} (g : X ⟶ Y) (s : unitObj B ⟶ unitObj B) : BigSqBoxSwapStrand g s := by
  have hu : IsModif (compNat (braidNat (𝟙 (unitObj B)) g) (runitNat g)) (lunitNat g)
      (braidUnitUIso Y).hom (braidUnitUIso X).hom :=
    braidUnitU_naturality g
  have hA := IsModif.whiskerRight (runitInv_iso_lunitInv_braidUnit_natural g) (compNat (blockInterchange g s).symm (runitNat g))
  have hB := IsModif.whiskerLeft (lunitInvNaturality g) ((braidNat_scalar_isModif g s).symm.whiskerRight (runitNat g))
  have hC := IsModif.whiskerLeft (lunitInvNaturality g) (IsModif.whiskerLeft (blockInterchange s g) hu)
  have H : IsModif (compNat (runitInvNaturality g) (compNat (blockInterchange g s).symm (runitNat g)))
      (compNat (lunitInvNaturality g) (compNat (blockInterchange s g) (lunitNat g)))
      (bigSqBoxSwap Y s).hom (bigSqBoxSwap X s).hom := by
    unfold bigSqBoxSwap
    refine IsModif.bicategoricalIsoComp hA ?_
      (IsModif.bicategoricalIsoComp hB ?_ (IsModif.bicategoricalIsoComp hC ?_ (IsModif.id _)))
    all_goals
      unfold IsModif
      simp only [compNat_hom, Iso.symm_hom]
      bicategory
  have hNS : compNat (runitInvNaturality g) (compNat (blockInterchange g s).symm (runitNat g)) =
      (Cattrace.ScalarBox.scalarBoxNat g s).symm := by
    ext
    simp only [Cattrace.ScalarBox.scalarBoxNat, compNat_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
      whiskerLeftIso_inv, whiskerRightIso_inv, bicategoricalIsoComp]
    bicategory
  have hNSL : compNat (lunitInvNaturality g) (compNat (blockInterchange s g) (lunitNat g)) =
      (scalarBoxLNat g s).symm := by
    ext
    simp only [scalarBoxLNat, compNat_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
      whiskerLeftIso_inv, whiskerRightIso_inv, bicategoricalIsoComp]
    bicategory
  rw [hNS, hNSL] at H
  have H' : g ◁ (bigSqBoxSwap Y s).hom ≫ (scalarBoxLNat g s).inv =
      (Cattrace.ScalarBox.scalarBoxNat g s).inv ≫ (bigSqBoxSwap X s).hom ▷ g := H.eq
  unfold BigSqBoxSwapStrand
  refine (Iso.inv_comp_eq _).mp ?_
  rw [← reassoc_of% H', Iso.inv_hom_id, Category.comp_id]

end TwoDualizableData

end Cattrace
