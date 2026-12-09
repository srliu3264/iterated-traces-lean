import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.UnitStock
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.PrefixUnitMates
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.PrefixUnitSplit

/-!
# The unit companion "Prefix" of (Σ), part `PrefixUnitCellBot`

Region A1: the bottom unit cell `unitSwapBotPre` of the prefix is the prefix whiskered with the stock trivialisation `pxBotTriv` of
`b_{I,I⊗I} ⊙ a` (L1, L3, one interchange).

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

/-- The stock trivialisation of the bottom word: `𝟙 ≅ a• ⊙ a ≅ b₂' ⊙ a`. -/
def pxBotTriv : 𝟙 (I ⊗ (I ⊗ I)) ≅ braid I (I ⊗ I) ≫ assoc I I I :=
  (assocCounit I I I).symm ≪≫ whiskerRightIso (pxB₂'ā (B := B)).symm (assoc I I I)

/-- **A1.** `unitSwapBotPre` is the prefix whiskered with the stock trivialisation of `b₂' ⊙ a` (L1, L3). -/
theorem unitSwapBotPre_eq_stock :
    unitSwapBotPre B =
      (ρ_ _).symm ≪≫ whiskerLeftIso (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) pxBotTriv ≪≫ α_ _ _ _ := by
  have hx : ((whiskerLeftEquivCounit I (lunitCounit I)).hom ▷ (𝟙 _ ≫ (lunitInv I ⊗ₘ 𝟙 I)) ≫ (λ_ (𝟙 _ ≫ (lunitInv I ⊗ₘ 𝟙 I))).hom ≫
        (braidUnitBetaIso (B := B)).inv ▷ (lunitInv I ⊗ₘ 𝟙 I) ≫
            (λ_ (braid I I ≫ (lunitInv I ⊗ₘ 𝟙 I))).inv ≫ (whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ (braid I I ≫ (lunitInv I ⊗ₘ 𝟙 I))) =
      ((𝟙 I ⊗ₘ lunitInv I) ≫ (𝟙 I ⊗ₘ lunit I)) ◁ ((braidUnitBetaIso (B := B)).inv ▷ (lunitInv I ⊗ₘ 𝟙 I)) := by
    rw [← id_whiskerLeft_assoc, ← whisker_exchange_assoc, hom_inv_whiskerRight, Category.comp_id]
  ext
  calc (unitSwapBotPre B).hom
      = 𝟙 _ ⊗≫ (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) ◁ (assocCounit I I I).inv ⊗≫
            lunitInv I ◁ (((𝟙 I ⊗ₘ lunitInv I) ◁ (tauIsoAssocInv (B := B)).inv) ▷ assoc I I I) ⊗≫
          lunitInv I ◁ (((whiskerLeftEquivCounit I (lunitCounit I)).hom ▷ (𝟙 _ ≫ (lunitInv I ⊗ₘ 𝟙 I)) ≫ (λ_ (𝟙 _ ≫ (lunitInv I ⊗ₘ 𝟙 I))).hom ≫
                (braidUnitBetaIso (B := B)).inv ▷ (lunitInv I ⊗ₘ 𝟙 I) ≫
            (λ_ (braid I I ≫ (lunitInv I ⊗ₘ 𝟙 I))).inv ≫ (whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ (braid I I ≫
                  (lunitInv I ⊗ₘ 𝟙 I))) ▷ assoc I I I) ⊗≫
          lunitInv I ◁ (((𝟙 I ⊗ₘ lunitInv I) ◁ (braidTensorUnitRightIso (B := B)).inv) ▷ assoc I I I) ⊗≫ 𝟙 _ := by
        simp only [unitSwapBotPre, lunitInvUnitSplit_eq_stock, braidNat_unit_lunitInv_mate, braidUnitLunitInvIso, pxSplitIso,
          bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) ◁ (assocCounit I I I).inv ⊗≫
          lunitInv I ◁ (((𝟙 I ⊗ₘ lunitInv I) ◁ (tauIsoAssocInv (B := B)).inv) ▷ assoc I I I) ⊗≫
          lunitInv I ◁ ((((𝟙 I ⊗ₘ lunitInv I) ≫ (𝟙 I ⊗ₘ lunit I)) ◁ ((braidUnitBetaIso (B := B)).inv ▷ (lunitInv I ⊗ₘ 𝟙 I))) ▷ assoc I I I) ⊗≫
          lunitInv I ◁ (((𝟙 I ⊗ₘ lunitInv I) ◁ (braidTensorUnitRightIso (B := B)).inv) ▷ assoc I I I) ⊗≫ 𝟙 _ := by
        rw [hx]
    _ = _ := by
        simp only [pxBotTriv, pxB₂'ā, pxBeta, Shuffle22.b₂'āTriv, braidTensorUnitRightTriv,
          bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_inv,
          whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeft_comp, comp_whiskerRight]
        bicategory

end Symmetric

end Cattrace.BraidedMonoidalBicategory
