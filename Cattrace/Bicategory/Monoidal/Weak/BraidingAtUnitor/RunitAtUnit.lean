import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.BraidNatMate
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeakBricks
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidPseudonatAtUnit
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisMateInverse
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.RunitAtUnitPasting

/-!
# The pseudonaturality of the braiding at the right unitor of the UNIT object, weak: `b_{(R_I, U_Z)}` through `u_Z`

DAG node `lem_braiding_naturality_runit_unit_weak` (the formal instance of the weak unit leaf (Ξ₁), node `lem_braiding_naturality_runit_weak`;
customer: G4's direct route for the weak big square): G3 hand KT, 2026-12-02. The instance `X = I` of the proposition (Ξ₁)
`BraidNatRunitWeak X Z` (`Weak/BraidingAtUnitor`, G4's statement module), AS TYPED, over the class `BraidedMonoidalBicategoryHexStructWeak`
(the hexagons as data; NO axiom of the braided structure is used). The statement is G4's; no source states it (Stay's definition has no
unit axiom for the braiding). It is the kernel test of the letters of the split chain `braidNatRunitSplitW` at the unit object.

WHY IT IS FORMAL. The unit cell `u_Z = braidUnitUIso Z` is BUILT on the pseudonaturality 2-cell `b_{(R_I, U_Z)}`: `u_Z` is the left
cancellation along `L_{I⊗Z}` of `Ψ_Z`, and through `U_I ⊗ −` it is the eleven-cell composite `Φ_Z` (`tensorLeftHom₁₁_braidUnitU`, landed),
whose cell `Φ8` is `b_{(R_I, U_Z)}⁻¹` and whose other cells are `S⁻¹_{I,I,Z}`, `ρ_{I,Z}`, `ρ_{Z,I}`, `μ_{I,Z}`, `R_{b•_{I,Z}}` and units and
counits of `a`, `b`. The split chain at `X = I` is `μ_{I,Z}`, `U_I ⊗ u_Z⁻¹` (the inverse of `Φ_Z`), `ρ_{I,Z}⁻¹` solved along `a`, `R_{b_{I,Z}}⁻¹`,
`ρ_{Z,I}` and `Ŝ(I,I,Z)⁻¹`: with `R_{b•}` the mate of `R_b` (`runitNat_braidInv_eq_vmate`) every cell except `b_{(R_I, U_Z)}` meets its
inverse or closes a zigzag of `a ⊣ a•`, `b ⊣ b•`, `b ⊗ U_I ⊣ b• ⊗ U_I` (`braidNat_runit_unit_pasting`, bare bicategory).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- **(Ξ₁) at the unit object** (G4's proposition `BraidNatRunitWeak` at `X = I`, as typed): `b_{(R_I, U_Z)} = braidNatRunitSplitW I Z`, 2-cells
`(R_I ⊗ U_Z) ⊙ b_{I,Z} ⟹ b_{I⊗I,Z} ⊙ (U_Z ⊗ R_I)`. Formal: the unit cell `u_Z` of the split is built on `b_{(R_I, U_Z)}` (module docstring).
Proof: (1) `U_I ⊗ u_Z⁻¹` between the tensorator is the inverse of `Φ_Z` (`tensorLeftHom₁₁_braidUnitU`, `tensorLeft_mapComp_eq`); (2) the
pasting lemma `braidNat_runit_unit_pasting` at the cells of the split, with the inverse zigzag of `a_{I,I,Z}`
(`assocCounit_inv_assocUnit_inv_right`), the left triangle of `b_{I,Z}` (`braidEquiv_left_triangle`) and the inverse zigzag of
`b_{I,Z} ⊗ U_I` (`whiskerRightEquiv_left_triangle`, `zigzag_inv_of_left_triangle`); (3) the split chain with its derived cells opened
(`rightTwoUnitorAssocInv`, `hexSVar₁`, `Φ_Z`, and `R_{b•}` as the mate of `R_b`, `runitNat_braidInv_eq_vmate`, `vmate_inv`) is the left side
of the pasting lemma (coherence). -/
theorem braidNat_runit_unit_weak (Z : B) : BraidNatRunitWeak (unitObj B) Z := by
  -- (1) `U_I ⊗ u_Z⁻¹` between the tensorator is the inverse of `Φ_Z`
  have hΦ : (tlComp₁₂ (unitObj B) (braidUnitUIso Z).symm).hom = (braidUnitUPhiIso Z).inv := by
    have h : (tlWhisk (unitObj B) (braidUnitUIso Z)).hom =
        (tensorLeftComp (unitObj B) (braid (unitObj B) Z) (runit Z)).inv ≫ (braidUnitUPhiIso Z).hom := by
      have h0 := tensorLeftHom₁₁_braidUnitU Z
      rw [show braidUnitUChi Z = (tensorLeftComp (unitObj B) (braid (unitObj B) Z) (runit Z)).symm from
        tensorLeft_mapComp_eq (unitObj B) (braid (unitObj B) Z) (runit Z)] at h0
      exact h0
    rw [← cancel_mono (braidUnitUPhiIso Z).hom, Iso.inv_hom_id]
    show ((tlWhisk (unitObj B) (braidUnitUIso Z)).inv ≫ (tensorLeftComp (unitObj B) (braid (unitObj B) Z) (runit Z)).inv) ≫
        (braidUnitUPhiIso Z).hom = 𝟙 _
    rw [Category.assoc, ← h, Iso.inv_hom_id]
  -- (2) the pasting lemma at the cells of the split
  have hTc := zigzag_inv_of_left_triangle _ _
    (whiskerRightEquiv_left_triangle (braidUnit (unitObj B) Z) (braidCounit (unitObj B) Z)
      (braidEquiv_left_triangle (unitObj B) Z) (unitObj B))
  have key := braidNat_runit_unit_pasting (braidNat (runit (unitObj B)) (𝟙 Z)).hom (middleTwoUnitor (unitObj B) Z)
    (assocUnit (unitObj B) (unitObj B) Z) (assocCounit (unitObj B) (unitObj B) Z) (braidUnit (unitObj B) Z)
    (braidCounit (unitObj B) Z) (assocCounit Z (unitObj B) (unitObj B)) (rightTwoUnitor Z (unitObj B))
    (whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B)) (whiskerRightEquivCounit (braidCounit (unitObj B) Z) (unitObj B))
    (runitNat (braid (unitObj B) Z)) (rightTwoUnitor (unitObj B) Z) (hexS (unitObj B) (unitObj B) Z)
    (assocCounit (unitObj B) Z (unitObj B))
    (assocCounit_inv_assocUnit_inv_right (unitObj B) (unitObj B) Z) (braidEquiv_left_triangle (unitObj B) Z) hTc
  -- (3) the split chain, its derived cells opened, is the left side of the pasting lemma
  show braidNat (runit (unitObj B)) (𝟙 Z) = braidNatRunitSplitW (unitObj B) Z
  ext
  refine key.symm.trans ?_
  simp only [braidNatRunitSplitW, rightTwoUnitorAssocInv, hexSVar₁, hexSVarFirst, varSrcFirst, varSrcLast, varTgtFirst,
    bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, hΦ]
  simp only [braidUnitUPhiIso, runitNat_braidInv_eq_vmate, vmate_inv, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv,
    Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

end Cattrace.BraidedMonoidalBicategory
