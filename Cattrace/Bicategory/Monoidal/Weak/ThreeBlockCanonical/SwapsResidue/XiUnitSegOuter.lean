import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.XiUnitWords
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.XiUnitHexR
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.XiUnitLetters
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitResidualHolonomy

/-!
# The unit companion "Prefix" of (Σ), part `XiUnitSegOuter`

Regions A3, A5: the first segment (two `R_1`, one `ε^a`) and the third segment (`b_{(b,U)}`, the `ν`-cancellation) of `Ξ_{I,I,I}` are
stock transports (L8 with the left triangle of `a ⊣ a•`; L9, L10).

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

open MonoidalBicategory SyllepticMonoidalBicategory

section Symmetric

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- **A3.** Segment 1 (two `R_1` and one `ε^a`) is the stock transport (L8 twice, one triangle identity of `a ⊣ a•`). -/
theorem pxXiSeg₁_eq_stock : pxXiSeg₁ (B := B) = pxXiRef₀ ≪≫ pxXiRef₂.symm := by
  have hT : (hexRVar₁ I I I).hom ▷ (assoc I I I ≫ braid I (I ⊗ I)) ⊗≫
        (assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ braid I I)) ◁ ((assocCounit I I I).hom ▷ braid I (I ⊗ I)) =
      (pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ braid I (I ⊗ I)) ≫ assocInv I I I ◁ ((refRTgt (pxBeta (B := B))).inv ▷ braid I (I ⊗ I)) ⊗≫ 𝟙 _ := by
    rw [hexRVar₁_unit_eq_stock]
    calc _ = (pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ braid I (I ⊗ I)) ⊗≫ assocInv I I I ◁ ((assocUnit I I I).hom ▷ (assoc I I I ≫ braid I (I ⊗ I))) ⊗≫
          assocInv I I I ◁ ((refRTgt (pxBeta (B := B))).inv ▷ ((assocInv I I I ≫ assoc I I I) ≫ braid I (I ⊗ I)) ≫
            ((braid I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ braid I I)) ◁ ((assocCounit I I I).hom ▷ braid I (I ⊗ I))) ⊗≫ 𝟙 _ := by
          simp only [pxVarRTriv, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv,
          whiskerRightIso_inv, comp_whiskerRight, whiskerLeft_comp]
          bicategory
      _ = (pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ braid I (I ⊗ I)) ⊗≫ assocInv I I I ◁ ((assocUnit I I I).hom ▷ (assoc I I I ≫ braid I (I ⊗ I))) ⊗≫
          assocInv I I I ◁ (assoc I I I ◁ ((assocCounit I I I).hom ▷ braid I (I ⊗ I)) ≫ (refRTgt (pxBeta (B := B))).inv ▷ (𝟙 _ ≫ braid I (I ⊗ I))) ⊗≫
                𝟙 _ := by
          rw [← whisker_exchange]
      _ = (pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ braid I (I ⊗ I)) ⊗≫
          assocInv I I I ◁ (((assocUnit I I I).hom ▷ assoc I I I ≫ (α_ (assoc I I I) (assocInv I I I) (assoc I I I)).hom ≫
                assoc I I I ◁ (assocCounit I I I).hom) ▷ braid I (I ⊗ I)) ⊗≫
          assocInv I I I ◁ ((refRTgt (pxBeta (B := B))).inv ▷ braid I (I ⊗ I)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by
          rw [assocUnit_assocCounit_left]
          bicategory
  ext
  calc (pxXiSeg₁ (B := B)).hom
      = 𝟙 _ ⊗≫ ((hexRVar₁ I I I).hom ▷ (assoc I I I ≫ braid I (I ⊗ I)) ⊗≫
            (assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ braid I I)) ◁ ((assocCounit I I I).hom ▷ braid I (I ⊗ I))) ⊗≫
          (assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ braid I I)) ◁ (hexRVar₁ I I I).hom := by
        simp only [pxXiSeg₁, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ braid I (I ⊗ I)) ⊗≫
          ((assocInv I I I ◁ (refRTgt (pxBeta (B := B))).inv) ▷ braid I (I ⊗ I) ≫ (assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫
                (𝟙 I ⊗ₘ braid I I)) ◁ ((pxB₂'ā (B := B)).hom ≫ (pxVarRTriv (B := B)).inv)) ⊗≫ 𝟙 _ := by
        rw [hT, hexRVar₁_unit_eq_stock]
        simp only [Iso.trans_hom, Iso.symm_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ braid I (I ⊗ I)) ⊗≫
          ((assocInv I I I ≫ assoc I I I) ◁ ((pxB₂'ā (B := B)).hom ≫ (pxVarRTriv (B := B)).inv) ≫
                (assocInv I I I ◁ (refRTgt (pxBeta (B := B))).inv) ▷ (assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ braid I I) ≫
                assocInv I I I)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = (pxXiRef₀ (B := B) ≪≫ pxXiRef₂.symm).hom := by
        simp only [pxXiRef₀, pxXiRef₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
          whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeft_comp]
        bicategory

/-- **A5.** Segment 3 (`b_{(b,U)}` and the `ν`-cancellation) is the stock transport (L9, L10). -/
theorem pxXiSeg₃_eq_stock : pxXiSeg₃ (B := B) = pxXiRef₅ ≪≫ pxXiRef₈.symm := by
  have hx := exchange_cancel_left (pxB₂a (B := B)).symm
    ((Shuffle22.trivUb (pxBeta (B := B))).hom ▷ assocInv I I I ≫ (λ_ (assocInv I I I)).hom)
  simp only [Iso.symm_hom, Iso.symm_inv] at hx
  ext
  calc (pxXiSeg₃ (B := B)).hom
      = 𝟙 _ ⊗≫ assocInv I I I ◁ ((Shuffle22.trivbU (pxBeta (B := B))).hom ▷
            (braid (I ⊗ I) I ≫ (𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I)) ⊗≫
          assocInv I I I ◁ braid (I ⊗ I) I ◁ (((Shuffle22.trivUb (pxBeta (B := B))).inv ≫
            (Shuffle22.trivUb (pxBeta (B := B))).hom) ▷ ((𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I)) ⊗≫
          assocInv I I I ◁ (braid (I ⊗ I) I ◁ ((Shuffle22.trivUb (pxBeta (B := B))).hom ▷ assocInv I I I ≫
            (λ_ (assocInv I I I)).hom)) ⊗≫ 𝟙 _ := by
        simp only [pxXiSeg₃, braidNat_braid_unit_eq_stock pxBeta, whiskerLeftEquivCounit_syllepsis_unit_eq_stock,
          bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
          whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ assocInv I I I ◁ ((Shuffle22.trivbU (pxBeta (B := B))).hom ▷
            (braid (I ⊗ I) I ≫ (𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I)) ⊗≫
          assocInv I I I ◁ (braid (I ⊗ I) I ◁ ((Shuffle22.trivUb (pxBeta (B := B))).hom ▷ assocInv I I I ≫
            (λ_ (assocInv I I I)).hom)) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]
        bicategory
    _ = (pxXiRef₅ (B := B) ≪≫ pxXiRef₈.symm).hom := by
        rw [← hx]
        simp only [pxXiRef₅, pxXiRef₈, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
          whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeft_comp]
        bicategory

end Symmetric

end Cattrace.BraidedMonoidalBicategory
