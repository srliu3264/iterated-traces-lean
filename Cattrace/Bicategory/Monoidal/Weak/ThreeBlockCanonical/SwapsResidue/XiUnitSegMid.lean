import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.XiUnitWords
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.XiUnitHexS
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.PassPairKit

/-!
# The unit companion "Prefix" of (Σ), part `XiUnitSegMid`

Region A4: the middle segment (`S⁻¹`, `(η^a)⁻¹`, `ε^a`) of `Ξ_{I,I,I}` is the stock transport (L6, the left triangle of `a ⊣ a•`,
interchange).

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

/-- **A4.** Segment 2 (`S⁻¹`, `(η^a)⁻¹`, `ε^a`) is the stock transport (L6, the left triangle identity of `a ⊣ a•`, interchange). -/
theorem pxXiSeg₂_eq_stock : pxXiSeg₂ (B := B) = pxXiRef₂ ≪≫ pxXiRef₅.symm := by
  -- (H1) the core on the five letters `a (U⊗b) a• (b⊗U) a`: `S⁻¹`, `(η^a)⁻¹`, `ε^a`, then `b₂a`, is `refSTgt` then `(η^a)⁻¹ ▷ a`
  have hCore : assoc I I I ◁ ((hexS I I I).inv ▷ assoc I I I) ⊗≫ (assocUnit I I I).inv ▷ (braid (I ⊗ I) I ≫ assocInv I I I ≫ assoc I I I) ⊗≫
        braid (I ⊗ I) I ◁ (assocCounit I I I).hom ⊗≫ (pxB₂a (B := B)).hom =
      assoc I I I ◁ ((refSTgt (pxBeta (B := B))).hom ▷ assoc I I I) ⊗≫ (assocUnit I I I).inv ▷ assoc I I I ⊗≫ 𝟙 (assoc I I I) := by
    rw [hexS_unit_eq_stock]
    calc _ = assoc I I I ◁ ((refSTgt (pxBeta (B := B))).hom ▷ assoc I I I) ⊗≫ assoc I I I ◁ assocInv I I I ◁ ((assocUnit I I I).hom ▷ assoc I I I) ⊗≫
          ((assoc I I I ≫ assocInv I I I) ◁ ((pxB₂a (B := B)).inv ▷ (assocInv I I I ≫ assoc I I I)) ≫ (assocUnit I I I).inv ▷ (braid (I ⊗ I) I ≫
                assocInv I I I ≫ assoc I I I)) ⊗≫
          braid (I ⊗ I) I ◁ (assocCounit I I I).hom ⊗≫ (pxB₂a (B := B)).hom := by
          simp only [refSSrc, pxB₂a, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
          Bicategory.whiskerLeft_comp, comp_whiskerRight]
          bicategory
      _ = assoc I I I ◁ ((refSTgt (pxBeta (B := B))).hom ▷ assoc I I I) ⊗≫ assoc I I I ◁ assocInv I I I ◁ ((assocUnit I I I).hom ▷ assoc I I I) ⊗≫
          ((assocUnit I I I).inv ▷ (assoc I I I ≫ assocInv I I I ≫ assoc I I I) ≫ 𝟙 _ ◁ ((pxB₂a (B := B)).inv ▷ (assocInv I I I ≫ assoc I I I))) ⊗≫
          braid (I ⊗ I) I ◁ (assocCounit I I I).hom ⊗≫ (pxB₂a (B := B)).hom := by
          rw [whisker_exchange (assocUnit I I I).inv ((pxB₂a (B := B)).inv ▷ (assocInv I I I ≫ assoc I I I))]
      _ = assoc I I I ◁ ((refSTgt (pxBeta (B := B))).hom ▷ assoc I I I) ⊗≫ assoc I I I ◁ assocInv I I I ◁ ((assocUnit I I I).hom ▷ assoc I I I) ⊗≫
          (assocUnit I I I).inv ▷ (assoc I I I ≫ assocInv I I I ≫ assoc I I I) ⊗≫
                ((pxB₂a (B := B)).inv ▷ (assocInv I I I ≫ assoc I I I) ≫ braid (I ⊗ I) I ◁ (assocCounit I I I).hom) ⊗≫ (pxB₂a (B := B)).hom := by
          bicategory
      _ = assoc I I I ◁ ((refSTgt (pxBeta (B := B))).hom ▷ assoc I I I) ⊗≫ assoc I I I ◁ assocInv I I I ◁ ((assocUnit I I I).hom ▷ assoc I I I) ⊗≫
          (assocUnit I I I).inv ▷ (assoc I I I ≫ assocInv I I I ≫ assoc I I I) ⊗≫
                (assoc I I I ◁ (assocCounit I I I).hom ≫ (pxB₂a (B := B)).inv ▷ 𝟙 _) ⊗≫ (pxB₂a (B := B)).hom := by
          rw [← whisker_exchange (pxB₂a (B := B)).inv (assocCounit I I I).hom]
      _ = assoc I I I ◁ ((refSTgt (pxBeta (B := B))).hom ▷ assoc I I I) ⊗≫
          ((assoc I I I ≫ assocInv I I I) ◁ ((assocUnit I I I).hom ▷ assoc I I I) ≫ (assocUnit I I I).inv ▷ ((assoc I I I ≫ assocInv I I I) ≫
                assoc I I I)) ⊗≫
          assoc I I I ◁ (assocCounit I I I).hom ⊗≫ ((pxB₂a (B := B)).inv ≫ (pxB₂a (B := B)).hom) := by
          bicategory
      _ = assoc I I I ◁ ((refSTgt (pxBeta (B := B))).hom ▷ assoc I I I) ⊗≫
          ((assocUnit I I I).inv ▷ (𝟙 _ ≫ assoc I I I) ≫ 𝟙 _ ◁ ((assocUnit I I I).hom ▷ assoc I I I)) ⊗≫
          assoc I I I ◁ (assocCounit I I I).hom ⊗≫ ((pxB₂a (B := B)).inv ≫ (pxB₂a (B := B)).hom) := by
          rw [whisker_exchange (assocUnit I I I).inv ((assocUnit I I I).hom ▷ assoc I I I)]
      _ = assoc I I I ◁ ((refSTgt (pxBeta (B := B))).hom ▷ assoc I I I) ⊗≫ (assocUnit I I I).inv ▷ assoc I I I ⊗≫
          ((assocUnit I I I).hom ▷ assoc I I I ≫ (α_ (assoc I I I) (assocInv I I I) (assoc I I I)).hom ≫ assoc I I I ◁ (assocCounit I I I).hom) ⊗≫
          ((pxB₂a (B := B)).inv ≫ (pxB₂a (B := B)).hom) := by
          bicategory
      _ = _ := by
          rw [assocUnit_assocCounit_left, Iso.inv_hom_id]
          bicategory
  have hEM : (assocUnit I I I).inv ▷ (assoc I I I ≫ assocInv I I I) ≫ (λ_ (assoc I I I ≫ assocInv I I I)).hom = (assoc I I I ≫
        assocInv I I I) ◁ (assocUnit I I I).inv ≫ (ρ_ (assoc I I I ≫ assocInv I I I)).hom := by
    have h := Cattrace.PassPair.whiskerRight_comp_eq_whiskerLeft_comp (assocUnit I I I).inv
    exact (cancel_mono (assocUnit I I I).inv).mp (by simpa only [Category.assoc] using h)
  ext
  rw [Iso.trans_hom, Iso.symm_hom, Iso.eq_comp_inv]
  calc (pxXiSeg₂ (B := B)).hom ≫ (pxXiRef₅ (B := B)).hom
      = 𝟙 _ ⊗≫ assocInv I I I ◁ ((braid I I ⊗ₘ 𝟙 I) ◁ ((assoc I I I ◁ ((hexS I I I).inv ▷ assoc I I I) ⊗≫
            (assocUnit I I I).inv ▷ (braid (I ⊗ I) I ≫ assocInv I I I ≫ assoc I I I) ⊗≫ braid (I ⊗ I) I ◁ (assocCounit I I I).hom ⊗≫
            𝟙 (braid (I ⊗ I) I)) ▷ ((𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I)) ≫
            (Shuffle22.trivbU (pxBeta (B := B))).hom ▷ (braid (I ⊗ I) I ≫ (𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I)) ⊗≫
          assocInv I I I ◁ ((pxB₂a (B := B)).hom ▷ ((𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I)) ⊗≫
                assocInv I I I ◁ assoc I I I ◁ ((Shuffle22.trivUb (pxBeta (B := B))).hom ▷ assocInv I I I) ⊗≫ 𝟙 _ := by
        simp only [pxXiSeg₂, pxXiRef₅, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp]
        bicategory
    _ = 𝟙 _ ⊗≫ assocInv I I I ◁ ((Shuffle22.trivbU (pxBeta (B := B))).hom ▷ _ ≫
            𝟙 _ ◁ ((assoc I I I ◁ ((hexS I I I).inv ▷ assoc I I I) ⊗≫ (assocUnit I I I).inv ▷ (braid (I ⊗ I) I ≫ assocInv I I I ≫ assoc I I I) ⊗≫
                  braid (I ⊗ I) I ◁ (assocCounit I I I).hom ⊗≫ 𝟙 (braid (I ⊗ I) I)) ▷ ((𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I))) ⊗≫
          assocInv I I I ◁ ((pxB₂a (B := B)).hom ▷ ((𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I)) ⊗≫
                assocInv I I I ◁ assoc I I I ◁ ((Shuffle22.trivUb (pxBeta (B := B))).hom ▷ assocInv I I I) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (Shuffle22.trivbU (pxBeta (B := B))).hom ((assoc I I I ◁ ((hexS I I I).inv ▷ assoc I I I) ⊗≫
              (assocUnit I I I).inv ▷ (braid (I ⊗ I) I ≫ assocInv I I I ≫ assoc I I I) ⊗≫ braid (I ⊗ I) I ◁ (assocCounit I I I).hom ⊗≫
              𝟙 (braid (I ⊗ I) I)) ▷ ((𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I))]
    _ = 𝟙 _ ⊗≫ assocInv I I I ◁ ((Shuffle22.trivbU (pxBeta (B := B))).hom ▷ ((assoc I I I ≫ hexSTgt I I I ≫ assoc I I I) ≫ ((𝟙 I ⊗ₘ braid I I) ≫
          assocInv I I I))) ⊗≫
          assocInv I I I ◁ ((assoc I I I ◁ ((hexS I I I).inv ▷ assoc I I I) ⊗≫
                (assocUnit I I I).inv ▷ (braid (I ⊗ I) I ≫ assocInv I I I ≫ assoc I I I) ⊗≫ braid (I ⊗ I) I ◁ (assocCounit I I I).hom ⊗≫
                (pxB₂a (B := B)).hom) ▷ ((𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I)) ⊗≫
                assocInv I I I ◁ assoc I I I ◁ ((Shuffle22.trivUb (pxBeta (B := B))).hom ▷ assocInv I I I) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assocInv I I I ◁ ((Shuffle22.trivbU (pxBeta (B := B))).hom ▷ ((assoc I I I ≫ hexSTgt I I I ≫ assoc I I I) ≫ ((𝟙 I ⊗ₘ braid I I) ≫
          assocInv I I I))) ⊗≫
          assocInv I I I ◁ ((assoc I I I ◁ ((refSTgt (pxBeta (B := B))).hom ▷ assoc I I I) ⊗≫ (assocUnit I I I).inv ▷ assoc I I I ⊗≫
                𝟙 (assoc I I I)) ▷ ((𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I)) ⊗≫
                assocInv I I I ◁ assoc I I I ◁ ((Shuffle22.trivUb (pxBeta (B := B))).hom ▷ assocInv I I I) ⊗≫ 𝟙 _ := by
        rw [hCore]
    _ = 𝟙 _ ⊗≫ assocInv I I I ◁ ((Shuffle22.trivbU (pxBeta (B := B))).hom ▷ ((assoc I I I ≫ hexSTgt I I I ≫ assoc I I I) ≫ ((𝟙 I ⊗ₘ braid I I) ≫
          assocInv I I I))) ⊗≫
          assocInv I I I ◁ assoc I I I ◁ ((refSTgt (pxBeta (B := B))).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I)) ⊗≫
          assocInv I I I ◁ ((assocUnit I I I).inv ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I) ≫
                𝟙 _ ◁ (assoc I I I ◁ ((Shuffle22.trivUb (pxBeta (B := B))).hom ▷ assocInv I I I))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assocInv I I I ◁ ((Shuffle22.trivbU (pxBeta (B := B))).hom ▷ ((assoc I I I ≫ hexSTgt I I I ≫ assoc I I I) ≫ ((𝟙 I ⊗ₘ braid I I) ≫
          assocInv I I I))) ⊗≫
          assocInv I I I ◁ assoc I I I ◁ ((refSTgt (pxBeta (B := B))).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I)) ⊗≫
          assocInv I I I ◁ ((assoc I I I ≫ assocInv I I I) ◁ (assoc I I I ◁ ((Shuffle22.trivUb (pxBeta (B := B))).hom ▷ assocInv I I I)) ≫
                (assocUnit I I I).inv ▷ _) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (assocUnit I I I).inv (assoc I I I ◁ ((Shuffle22.trivUb (pxBeta (B := B))).hom ▷ assocInv I I I))]
    _ = 𝟙 _ ⊗≫ assocInv I I I ◁ ((Shuffle22.trivbU (pxBeta (B := B))).hom ▷ ((assoc I I I ≫ hexSTgt I I I ≫ assoc I I I) ≫ ((𝟙 I ⊗ₘ braid I I) ≫
          assocInv I I I))) ⊗≫
          assocInv I I I ◁ assoc I I I ◁ ((refSTgt (pxBeta (B := B))).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I)) ⊗≫
          assocInv I I I ◁ (assoc I I I ≫ assocInv I I I) ◁ assoc I I I ◁ ((Shuffle22.trivUb (pxBeta (B := B))).hom ▷ assocInv I I I) ⊗≫
          assocInv I I I ◁ ((assocUnit I I I).inv ▷ (assoc I I I ≫ assocInv I I I) ≫ (λ_ (assoc I I I ≫ assocInv I I I)).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assocInv I I I ◁ ((Shuffle22.trivbU (pxBeta (B := B))).hom ▷ ((assoc I I I ≫ hexSTgt I I I ≫ assoc I I I) ≫ ((𝟙 I ⊗ₘ braid I I) ≫
          assocInv I I I))) ⊗≫
          assocInv I I I ◁ assoc I I I ◁ ((refSTgt (pxBeta (B := B))).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I)) ⊗≫
          assocInv I I I ◁ (assoc I I I ≫ assocInv I I I) ◁ assoc I I I ◁ ((Shuffle22.trivUb (pxBeta (B := B))).hom ▷ assocInv I I I) ⊗≫
          assocInv I I I ◁ ((assoc I I I ≫ assocInv I I I) ◁ (assocUnit I I I).inv ≫ (ρ_ (assoc I I I ≫ assocInv I I I)).hom) ⊗≫ 𝟙 _ := by
        rw [hEM]
    _ = (pxXiRef₂ (B := B)).hom := by
        simp only [pxXiRef₂, pxVarRTriv, refRTgt, refSTgt, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp, comp_whiskerRight]
        bicategory

end Symmetric

end Cattrace.BraidedMonoidalBicategory
