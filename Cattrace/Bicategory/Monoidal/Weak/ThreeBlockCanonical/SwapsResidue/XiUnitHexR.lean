import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.XiUnitHexS
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitResidualConstituents
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitResidualHolonomy
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitResidualClosing
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Assembly

/-!
# The unit companion "Prefix" of (Σ), part `XiUnitHexR`

Regions L7, L8: the hexagon modification `R_{I,I,I}` is its stock transport at the canonical `β` (`r̂ = 0`, from L6 through the landed
ledger of `lem_braiding_unit_2cells_agree_weak`), and so is its variation `R_1(I,I,I) = hexRVar₁ I I I`.

DAG node `lem_three_block_swaps_residue_prefix_units` (G2's node, the unit companion "Prefix" of the lower swaps residue (Σ) of
`lem_three_block_cyclic_shift_compat_weak`; proved by G3 hand PX under the text protocol, split `REGIONS.md` of 2026-12-02). Source:
Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111); the region
decomposition is the agent's (direct, from Stay's axioms through landed lemmas; no coherence theorem). Conventions: `I := unitObj B`,
composition diagrammatic, `b = b_{I,I}`, `b₂ = b_{I⊗I,I}`, `b₂' = b_{I,I⊗I}`, `a = a_{I,I,I}`; the canonical stock is `β := braidUnitBetaIso`,
`b₂a := Shuffle22.b₂aTriv β : b₂ ≅ a`, `b₂'ā := Shuffle22.b₂'āTriv β : b₂' ≅ a•`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- **L7.** The hexagon `R_{I,I,I}` is its stock transport at the canonical `β` (`r̂ = 0`). -/
theorem hexR_unit_eq_stock :
    hexR I I I = refRSrc (pxB₂'ā (B := B)) ≪≫ (refRTgt pxBeta).symm := by
  have hS : sHatOf (pxBeta (B := B)) pxB₂a = Iso.refl _ := by
    unfold sHatOf sHat
    rw [hexS_unit_eq_stock]
    unfold Cattrace.Bicategory.relClass
    rw [← Cattrace.Bicategory.autClass_refl (assocCounit I I I)]
    congr 1
    ext
    simp
  have hM := (braidUnitAgreeW_iff_M_canonical (pxBeta (B := B))).mp braidUnitAgreeW_holds
  rw [mStock_canonical, hS] at hM
  simp only [Cattrace.Bicategory.AutId.refl_eq_zero, trA_zero, sub_zero] at hM
  exact letter_eq_of_relClass_refl (assocUnit I I I).symm (assocCounit I I I).symm _ _ _ hM

/-- **L8.** The variation `R_1(I,I,I) : b₂' ≅ a• ⊙ (b ⊗ U) ⊙ a ⊙ (U ⊗ b) ⊙ a•` at the stock: `R_1(I,I,I) = b₂'ā ; pxVarRTriv⁻¹`
(L7 unfolded through `varSrcLast`, `varSrcFirst`; the inserted `ε^a⁻¹ ; ε^a` cancels by interchange, no triangle identity). -/
theorem hexRVar₁_unit_eq_stock :
    hexRVar₁ I I I = pxB₂'ā (B := B) ≪≫ pxVarRTriv.symm := by
  ext
  calc (hexRVar₁ I I I).hom
      = 𝟙 _ ⊗≫ braid I (I ⊗ I) ◁ (assocUnit I I I).hom ⊗≫
          ((assocCounit I I I).inv ▷ (braid I (I ⊗ I) ≫ assoc I I I ≫ assocInv I I I) ≫
            (assocInv I I I ≫ assoc I I I) ◁ ((pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ assocInv I I I))) ⊗≫
          assocInv I I I ◁ assoc I I I ◁ ((assocCounit I I I).hom ▷ assocInv I I I) ⊗≫
          assocInv I I I ◁ ((refRTgt (pxBeta (B := B))).inv ▷ assocInv I I I) ⊗≫ 𝟙 _ := by
        simp only [hexRVar₁, varSrcLast, varSrcFirst, hexR_unit_eq_stock, refRSrc, bicategoricalIsoComp, Iso.trans_hom,
          Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ braid I (I ⊗ I) ◁ (assocUnit I I I).hom ⊗≫
          (𝟙 _ ◁ ((pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ assocInv I I I)) ≫
            (assocCounit I I I).inv ▷ (assocInv I I I ≫ assoc I I I ≫ assocInv I I I)) ⊗≫
          assocInv I I I ◁ assoc I I I ◁ ((assocCounit I I I).hom ▷ assocInv I I I) ⊗≫
          assocInv I I I ◁ ((refRTgt (pxBeta (B := B))).inv ▷ assocInv I I I) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (assocCounit I I I).inv ((pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ assocInv I I I))]
    _ = 𝟙 _ ⊗≫ (braid I (I ⊗ I) ◁ (assocUnit I I I).hom ≫ (pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ assocInv I I I)) ⊗≫
          ((assocCounit I I I).inv ▷ ((assocInv I I I ≫ assoc I I I) ≫ assocInv I I I) ≫
            (assocInv I I I ≫ assoc I I I) ◁ ((assocCounit I I I).hom ▷ assocInv I I I)) ⊗≫
          assocInv I I I ◁ ((refRTgt (pxBeta (B := B))).inv ▷ assocInv I I I) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((pxB₂'ā (B := B)).hom ▷ 𝟙 _ ≫ assocInv I I I ◁ (assocUnit I I I).hom) ⊗≫
          (𝟙 _ ◁ ((assocCounit I I I).hom ▷ assocInv I I I) ≫ (assocCounit I I I).inv ▷ (𝟙 _ ≫ assocInv I I I)) ⊗≫
          assocInv I I I ◁ ((refRTgt (pxBeta (B := B))).inv ▷ assocInv I I I) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (pxB₂'ā (B := B)).hom (assocUnit I I I).hom,
          ← whisker_exchange (assocCounit I I I).inv ((assocCounit I I I).hom ▷ assocInv I I I)]
    _ = (pxB₂'ā (B := B)).hom ⊗≫ assocInv I I I ◁ (assocUnit I I I).hom ⊗≫
          ((assocCounit I I I).hom ≫ (assocCounit I I I).inv) ▷ assocInv I I I ⊗≫
          assocInv I I I ◁ ((refRTgt (pxBeta (B := B))).inv ▷ assocInv I I I) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (pxB₂'ā (B := B) ≪≫ pxVarRTriv.symm).hom := by
        rw [Iso.hom_inv_id]
        simp only [pxVarRTriv, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_inv,
          whiskerLeftIso_inv, whiskerRightIso_inv]
        bicategory

end Braided

end Cattrace.BraidedMonoidalBicategory
