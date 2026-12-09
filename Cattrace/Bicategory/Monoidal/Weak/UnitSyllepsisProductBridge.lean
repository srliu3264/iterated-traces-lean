import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisHexProduct
import Cattrace.Bicategory.Monoidal.Weak.LunitNatCounit
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProductBridgeParts
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProductBridgeAbstract
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct

/-!
# The bridge: the hexagon side (HEX) of the unit-syllepsis product implies its consumer form (PROD)

One theorem, proved, no `sorry` (proved by SHEAF G1 hand JP for G4, 2026-12-02):

`unitSyllepsisProduct_of_hexProduct (X Z : B) (h : UnitSyllepsisHexProduct X Z) : UnitSyllepsisProduct X Z`.

Both propositions are those of their statement modules, unchanged: `UnitSyllepsisHexProduct X Z`
(`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisHexProduct`: one equation with no unitor, between the cell `unitHexH₀ X Z` and three
syllepses) and `UnitSyllepsisProduct X Z` (`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct`: the two candidates built from
`u_X`, `ζ_X` and the unitors satisfy the unit syllepsis relation at `Z ⊗ X`). The letter (c) of the declaration docstring is the
bridge's place in the list of the modules of the product: (a) the statement (HEX), (b) the pseudonaturality of `L` at a pair with a
counit, (c) this bridge, (d) the proof of (HEX).

**The class.** The theorem binds `SymmetricMonoidalBicategoryWeak`. The symmetric class is used ONCE, through the landed unit
syllepsis relation `syllepsis_unit_left_weak X` (`Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak`, node
`lem_syllepsis_unit_left_weak`), which is stated over it; both propositions are typed over `SyllepticMonoidalBicategoryStructWeak`.

**Proof.** The left side of `UnitSyllepsisProduct X Z` unfolds to seventeen cells (the two candidates and the three squares at the
crossing `b_{X,Z}`); they compose to `ν_{I,Z⊗X}` by `UnitSyllepsisProductBridgeAbstract.bridge_abs` (any bicategory, one letter per
1-cell and per cell; `Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProductBridgeAbstract`), whose hypotheses are closed by:

* (B3) `braidNat_lunit_fst_eq X Z` — the square of `b` at `(L_X, U_Z)` from the squares at `(b_{I,X}, U_Z)` and `(R_X, U_Z)`;
* (B4) `tlComp₂₁_pair_counit Z …` at `syllepsis_unit_left_weak X` — `(U_Z ⊗ ζ_X) ; (U_Z ⊗ u_X)` is `U_Z ⊗ ν_{I,X}`;
* (B5) `syllepsisSrcNat_inv_eq (lunit X) (𝟙 Z)` — the modification axiom of the syllepsis at `(L_X, U_Z)`, its pasted square written out
  (the three: `Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProductBridgeParts`);
* (B8) `lunitNat_pair_counit_residue (syllepsis X Z)` — the residue of the left unitor at the pair `(b_{X,Z}, b_{Z,X})`
  (`Cattrace.Bicategory.Monoidal.Weak.LunitNatCounit`);
* (HEX) the hypothesis `h`, read as an equation of 2-cells with `unitHexH₀ X Z` unfolded.

The cell `λ̄_{X,Z}` of `unitUTensorPre X Z` and the cell `λ'_{X,Z}` of `unitZetaTensorPost Z X` are one cell (`rfl`). Nothing of the classes
is used here beyond the facts named above.

**Source.** No document states it (see `Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct`).

**With the proof of (HEX).** The hexagon side is a theorem of the sylleptic weak class, `unitSyllepsisHexProduct`
(`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisHexProductProof`, group G3, node `lem_unit_syllepsis_hex_product_weak`); this
module does not import it and states the implication only. The consumer is the bridge (U) of G4's direct route for the weak big
square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The bridge (c)**: the hexagon side of the unit-syllepsis product, `UnitSyllepsisHexProduct X Z` (one equation with no unitor),
implies its consumer form `UnitSyllepsisProduct X Z` (the two candidates built from `u_X`, `ζ_X` and the unitors satisfy the unit
syllepsis relation at `Z ⊗ X`). -/
theorem unitSyllepsisProduct_of_hexProduct (X Z : B) (h : UnitSyllepsisHexProduct X Z) : UnitSyllepsisProduct X Z := by
  have hlam : varTgtFirst (assocCounit (unitObj B) X Z) (leftTwoUnitor X Z) = leftTwoUnitorAssocInv X Z := rfl
  have key := UnitSyllepsisProductBridgeAbstract.bridge_abs
    (hexSVar₁ Z X (unitObj B)) (hexRVar₁ Z (unitObj B) X) (hexRVar₁ (unitObj B) X Z) (hexSVar₁ X (unitObj B) Z)
    (braidNat (𝟙 (unitObj B)) (braid X Z)) (runitNat (braid X Z)) (lunitNat (braid X Z)) (lunitNat (braid Z X))
    (braidNat (𝟙 Z) (lunit X)) (braidNat (runit X) (𝟙 Z)) (braidNat (lunit X) (𝟙 Z))
    (braidNat (braid (unitObj B) X) (𝟙 Z)) (rightTwoUnitor Z X) (leftTwoUnitorAssocInv X Z)
    (trComp₂₁ (braidUnitUIso X) Z) (tlComp₂₁ Z (braidUnitUIso X))
    (tensorLeftIso₁₂ Z (braidUnitZetaIso X).symm).symm (whiskerLeftEquivCounit Z (syllepsis (unitObj B) X))
    (syllepsis (unitObj B) (Z ⊗ X)) (syllepsis (unitObj B ⊗ X) Z) (syllepsis X Z)
    (whiskerLeftEquivCounit (unitObj B) (syllepsis X Z))
    (braidNat_lunit_fst_eq X Z)
    (tlComp₂₁_pair_counit Z (braidUnitZetaIso X) (braidUnitUIso X) (syllepsis (unitObj B) X) (syllepsis_unit_left_weak X))
    ((show (syllepsisSrcNat (lunit X) (𝟙 Z)).inv = _ by
        simp only [syllepsisSrcNat, compNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
          Category.assoc]).symm.trans
      (syllepsisSrcNat_inv_eq (lunit X) (𝟙 Z)))
    (lunitNat_pair_counit_residue (syllepsis X Z))
    (by
      have h' := congrArg Iso.hom h
      simp only [unitHexH₀, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom] at h'
      refine Eq.trans ?_ (h'.trans ?_) <;> bicategory)
  simp only [Iso.symm_hom] at key
  unfold UnitSyllepsisProduct
  apply Iso.ext
  simp only [unitZetaTensorCandidate, unitZetaTensorPost, unitZetaTensorPre, unitUTensorCandidate, unitUTensorPost,
    unitUTensorPre, compNat, hlam, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv]
  refine Eq.trans ?_ (key.trans ?_) <;> bicategory

end BraidedMonoidalBicategory

end Cattrace
