import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.XiUnit
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.PrefixUnitCellBot
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.PrefixUnitCellTop

/-!
# The unit companion "Prefix" of (Σ), part `PrefixUnits`

Region A7 and the closing lemma `swapsResidue_prefix_units : unitResidueTopPre B = unitResidueBotPre B` (iso form); the proof text of the
head `threeBlockSwapsResiduePrefix_weak` is `exact congrArg Iso.hom swapsResidue_prefix_units`.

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

/-- **A7 (the one identity in `Hom(𝟙, Λ_A)`).** The stock trivialisation of the double rotation followed by `Ξ_A⁻¹` is the product of the
two stock trivialisations of the single rotation (A6, interchange; `b₂a` cancels against `b₂a⁻¹`, no triangle identity). -/
theorem pxTopTriv_xi_eq_botTriv_sq :
    pxTopTriv (B := B) ≪≫ (threeBlockXiIsoA I I I).symm =
      pxBotTriv ≪≫ (λ_ _).symm ≪≫ whiskerRightIso pxBotTriv (braid I (I ⊗ I) ≫ assoc I I I) ≪⊗≫ Iso.refl _ := by
  have e1 : assocInv I I I ◁ (pxB₂a (B := B)).inv ≫ (ρ_ _).inv ≫
        (assocInv I I I ≫ braid (I ⊗ I) I) ◁ (assocCounit I I I).inv =
      (ρ_ _).inv ≫ (assocInv I I I ≫ assoc I I I) ◁ (assocCounit I I I).inv ≫
        (assocInv I I I ◁ (pxB₂a (B := B)).inv) ▷ (assocInv I I I ≫ assoc I I I) := by
    rw [rightUnitor_inv_naturality_assoc, whisker_exchange]
  have e2 : (assocCounit I I I).inv ≫ (ρ_ _).inv ≫ (assocInv I I I ≫ assoc I I I) ◁ (assocCounit I I I).inv =
      (assocCounit I I I).inv ≫ (λ_ _).inv ≫ (assocCounit I I I).inv ▷ (assocInv I I I ≫ assoc I I I) := by
    rw [rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc, ← whisker_exchange, unitors_inv_equal]
  ext
  simp only [pxTopTriv, pxBotTriv, threeBlockXiIsoA, threeBlockXiIso_unit_eq_stock, pxXiRef₀, pxXiRef₈, bicategoricalIsoComp,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
  rw [reassoc_of% e1, reassoc_of% e2]
  calc _ = (assocCounit I I I).inv ≫ (λ_ _).inv ≫ (assocCounit I I I).inv ▷ (assocInv I I I ≫ assoc I I I) ⊗≫
        assocInv I I I ◁ ((pxB₂a (B := B)).inv ≫ (pxB₂a (B := B)).hom) ▷ (assocInv I I I ≫ assoc I I I) ⊗≫
        (assocInv I I I ≫ assoc I I I) ◁ ((pxB₂'ā (B := B)).inv ▷ assoc I I I) ⊗≫
        (pxB₂'ā (B := B)).inv ▷ ((assoc I I I ≫ braid I (I ⊗ I)) ≫ assoc I I I) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (assocCounit I I I).inv ≫ (λ_ _).inv ≫
        ((assocCounit I I I).inv ▷ (assocInv I I I ≫ assoc I I I) ≫
          (assocInv I I I ≫ assoc I I I) ◁ ((pxB₂'ā (B := B)).inv ▷ assoc I I I)) ⊗≫
        (pxB₂'ā (B := B)).inv ▷ ((assoc I I I ≫ braid I (I ⊗ I)) ≫ assoc I I I) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        bicategory

/-- **The closing lemma**, in ISO form: the two sides of the prefix residue are the same isomorphism (from A1, A2, A7 by bicategory
coherence). The head `threeBlockSwapsResiduePrefix_weak` (`SwapsResidue.lean`) states the equation of the `hom`s; its proof text is
`exact congrArg Iso.hom swapsResidue_prefix_units`. The iso form is deliberate: a part module may not restate its head word for word
(rule 5; `dup_cross` of 2026-12-02 08:58Z refused the `hom` form). -/
theorem swapsResidue_prefix_units : unitResidueTopPre B = unitResidueBotPre B := by
  ext
  have hC := congrArg Iso.hom (pxTopTriv_xi_eq_botTriv_sq (B := B))
  simp only [Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerRightIso_hom, Iso.refl_hom] at hC
  calc (unitResidueTopPre B).hom
      = 𝟙 _ ⊗≫ (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) ◁
          ((pxTopTriv (B := B)).hom ≫ (threeBlockXiIsoA I I I).inv) ⊗≫ 𝟙 _ := by
        simp only [unitResidueTopPre, unitSwapTopPre_eq_stock, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerLeft_comp]
        bicategory
    _ = (unitResidueBotPre B).hom := by
        rw [hC]
        simp only [unitResidueBotPre, unitSwapBotPre_eq_stock, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
          Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight]
        bicategory

end Symmetric

end Cattrace.BraidedMonoidalBicategory
