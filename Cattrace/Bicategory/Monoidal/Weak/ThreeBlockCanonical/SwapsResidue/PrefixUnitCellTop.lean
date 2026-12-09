import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.UnitStock
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.PrefixUnitMates
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.PrefixUnitSplit
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.UnitTauMates

/-!
# The unit companion "Prefix" of (Σ), part `PrefixUnitCellTop`

Region A2: the top unit cell `unitSwapTopPre` of the prefix is the prefix whiskered with the stock trivialisation `pxTopTriv` of
`Ρ_A(I,I,I)` (L2, L3, L4, the right triangle of `U ⊗ L_I ⊣ U ⊗ L•_I`).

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

/-- The stock trivialisation of the top word `Ρ_A = (a• ⊙ b₂ ⊙ a•) ⊙ a`: `𝟙 ≅ a• ⊙ a ≅ a• ⊙ b₂ ≅ a• ⊙ b₂ ⊙ (a• ⊙ a)`. -/
def pxTopTriv : 𝟙 (I ⊗ (I ⊗ I)) ≅ threeBlockTgtA I I I :=
  (assocCounit I I I).symm ≪≫ whiskerLeftIso (assocInv I I I) (pxB₂a (B := B)).symm ≪≫ (ρ_ _).symm ≪≫
    whiskerLeftIso (assocInv I I I ≫ braid (I ⊗ I) I) (assocCounit I I I).symm ≪⊗≫ Iso.refl _

/-- **A2.** `unitSwapTopPre` is the prefix whiskered with the stock trivialisation of `Ρ_A` (L2, L3, L4, one triangle of `U ⊗ L_I`). -/
theorem unitSwapTopPre_eq_stock :
    unitSwapTopPre B =
      (ρ_ _).symm ≪≫ whiskerLeftIso (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) pxTopTriv ≪≫ α_ _ _ _ := by
  have triUL := whiskerLeftEquiv_left_triangle I (lunitUnitI (B := B)) (lunitCounit I) (lunit_left_triangle I)
  have rt : (𝟙 I ⊗ₘ lunitInv I) ◁ (whiskerLeftEquivUnit I (lunitUnitI (B := B))).hom ≫ (α_ (𝟙 I ⊗ₘ lunitInv I) (𝟙 I ⊗ₘ lunit I) (𝟙 I ⊗ₘ lunitInv I)).inv ≫ (whiskerLeftEquivCounit I (lunitCounit I)).hom ▷ (𝟙 I ⊗ₘ lunitInv I) =
      (ρ_ (𝟙 I ⊗ₘ lunitInv I)).hom ≫ (λ_ (𝟙 I ⊗ₘ lunitInv I)).inv := by
    have h := (adjOfTriangle (whiskerLeftEquivUnit I (lunitUnitI (B := B))) (whiskerLeftEquivCounit I (lunitCounit I)) triUL).right_triangle
    rw [← h]; simp only [rightZigzag]; bicategory
  have hR : (whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ (𝟙 I ⊗ₘ lunitInv I) =
      (λ_ (𝟙 I ⊗ₘ lunitInv I)).hom ≫ (ρ_ (𝟙 I ⊗ₘ lunitInv I)).inv ≫ (𝟙 I ⊗ₘ lunitInv I) ◁ (whiskerLeftEquivUnit I (lunitUnitI (B := B))).hom ≫ (α_ (𝟙 I ⊗ₘ lunitInv I) (𝟙 I ⊗ₘ lunit I) (𝟙 I ⊗ₘ lunitInv I)).inv := by
    rw [← cancel_mono ((whiskerLeftEquivCounit I (lunitCounit I)).hom ▷ (𝟙 I ⊗ₘ lunitInv I)), inv_hom_whiskerRight]
    simp only [Category.assoc, rt, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  have h4i : (assocCounit I I I).inv ≫ assocInv I I I ◁ (tauIsoAssoc (B := B)).inv ≫ (tauIsoAssocInv (B := B)).inv ▷ ((lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I)) =
      (𝟙 (𝟙 (I ⊗ (I ⊗ I))) ⊗≫
            (whiskerLeftEquivUnit I (lunitUnitI (B := B))).hom ⊗≫
            (𝟙 I ⊗ₘ lunit I) ◁ ((whiskerRightEquivCounit (lunitCounit I) I).inv ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            𝟙 (((𝟙 I ⊗ₘ lunit I) ≫ (lunitInv I ⊗ₘ 𝟙 I)) ≫ (lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I))) := by
    have h := congrArg Iso.inv (tauIsoAssocInv_tauIsoAssoc_counit (B := B))
    simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, bicategoricalIsoComp, Iso.refl_inv, Iso.symm_inv, Category.assoc] at h
    exact h.trans (by bicategory)
  have hQ : (𝟙 (𝟙 (I ⊗ (I ⊗ I))) ⊗≫
            (whiskerLeftEquivUnit I (lunitUnitI (B := B))).hom ⊗≫
            (𝟙 I ⊗ₘ lunit I) ◁ ((whiskerRightEquivCounit (lunitCounit I) I).inv ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            𝟙 (((𝟙 I ⊗ₘ lunit I) ≫ (lunitInv I ⊗ₘ 𝟙 I)) ≫ (lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I))) ≫
        (tauIsoAssocInv (B := B)).hom ▷ ((lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I)) =
      (assocCounit I I I).inv ≫ assocInv I I I ◁ (tauIsoAssoc (B := B)).inv := by
    rw [← h4i]
    simp only [Category.assoc, inv_hom_whiskerRight, Category.comp_id]
  have exA := whisker_exchange (whiskerRightEquivCounit (lunitCounit I) I).inv ((braidUnitBetaIso (B := B)).inv ▷ (𝟙 I ⊗ₘ lunitInv I))
  have exB := whisker_exchange
    (lunitInv I ◁ (𝟙 ((lunitInv I ⊗ₘ 𝟙 I)) ⊗≫
            (whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ (lunitInv I ⊗ₘ 𝟙 I) ⊗≫
            (𝟙 I ⊗ₘ lunitInv I) ◁ (tauIsoAssocInv (B := B)).hom ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunitInv I) ≫ assocInv I I I)))
    (𝟙 ((lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (lunit I ⊗ₘ 𝟙 I) ◁ ((braidUnitBetaIso (B := B)).inv ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (braidTensorUnitLeftIso (B := B)).inv ⊗≫
            𝟙 (braid (I ⊗ I) I))
  have exC := whisker_exchange (whiskerLeftEquivCounit I (lunitCounit I)).inv ((whiskerRightEquivCounit (lunitCounit I) I).inv ▷ (𝟙 I ⊗ₘ lunitInv I))
  ext
  calc _ = 𝟙 (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
          lunitInv I ◁ (𝟙 (I ⊗ I) ◁ ((braidUnitBetaIso (B := B)).inv ▷ (𝟙 I ⊗ₘ lunitInv I)) ≫
            (whiskerRightEquivCounit (lunitCounit I) I).inv ▷ (braid I I ≫ (𝟙 I ⊗ₘ lunitInv I))) ⊗≫
          (lunitInv I ≫ (lunitInv I ⊗ₘ 𝟙 I)) ◁ (braidTensorUnitLeftIso (B := B)).inv ⊗≫
          lunitInv I ◁ ((whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ ((lunitInv I ⊗ₘ 𝟙 I) ≫ braid (I ⊗ I) I)) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) ◁ ((tauIsoAssocInv (B := B)).hom ▷ braid (I ⊗ I) I) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ assocInv I I I ≫ braid (I ⊗ I) I) ◁ (assocCounit I I I).inv ⊗≫
          𝟙 (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ threeBlockTgtA I I I) := by
          simp only [unitSwapTopPre, braidNat_lunitInv_unit_mate, lunitInvUnitSplit_eq_stock, pxSplitIso, braidUnitLunitInvIso, bicategoricalIsoComp,
            Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
            whiskerRightIso_inv]
          bicategory
    _ = 𝟙 (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
          lunitInv I ◁ ((whiskerRightEquivCounit (lunitCounit I) I).inv ▷ (𝟙 (I ⊗ I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ≫
            ((lunitInv I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I)) ◁ ((braidUnitBetaIso (B := B)).inv ▷ (𝟙 I ⊗ₘ lunitInv I))) ⊗≫
          (lunitInv I ≫ (lunitInv I ⊗ₘ 𝟙 I)) ◁ (braidTensorUnitLeftIso (B := B)).inv ⊗≫
          lunitInv I ◁ ((whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ ((lunitInv I ⊗ₘ 𝟙 I) ≫ braid (I ⊗ I) I)) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) ◁ ((tauIsoAssocInv (B := B)).hom ▷ braid (I ⊗ I) I) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ assocInv I I I ≫ braid (I ⊗ I) I) ◁ (assocCounit I I I).inv ⊗≫
          𝟙 (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ threeBlockTgtA I I I) := by
          rw [exA]
    _ = 𝟙 (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
          lunitInv I ◁ ((whiskerRightEquivCounit (lunitCounit I) I).inv ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
          ((lunitInv I ≫ (lunitInv I ⊗ₘ 𝟙 I)) ◁ (𝟙 ((lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (lunit I ⊗ₘ 𝟙 I) ◁ ((braidUnitBetaIso (B := B)).inv ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (braidTensorUnitLeftIso (B := B)).inv ⊗≫
            𝟙 (braid (I ⊗ I) I)) ≫
            (lunitInv I ◁ (𝟙 ((lunitInv I ⊗ₘ 𝟙 I)) ⊗≫
            (whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ (lunitInv I ⊗ₘ 𝟙 I) ⊗≫
            (𝟙 I ⊗ₘ lunitInv I) ◁ (tauIsoAssocInv (B := B)).hom ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunitInv I) ≫ assocInv I I I))) ▷ braid (I ⊗ I) I) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ assocInv I I I ≫ braid (I ⊗ I) I) ◁ (assocCounit I I I).inv ⊗≫
          𝟙 (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ threeBlockTgtA I I I) := by
          bicategory
    _ = 𝟙 (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
          lunitInv I ◁ ((whiskerRightEquivCounit (lunitCounit I) I).inv ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
          ((lunitInv I ◁ (𝟙 ((lunitInv I ⊗ₘ 𝟙 I)) ⊗≫
            (whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ (lunitInv I ⊗ₘ 𝟙 I) ⊗≫
            (𝟙 I ⊗ₘ lunitInv I) ◁ (tauIsoAssocInv (B := B)).hom ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunitInv I) ≫ assocInv I I I))) ▷ ((lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ≫
            (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ assocInv I I I) ◁ (𝟙 ((lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (lunit I ⊗ₘ 𝟙 I) ◁ ((braidUnitBetaIso (B := B)).inv ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (braidTensorUnitLeftIso (B := B)).inv ⊗≫
            𝟙 (braid (I ⊗ I) I))) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ assocInv I I I ≫ braid (I ⊗ I) I) ◁ (assocCounit I I I).inv ⊗≫
          𝟙 (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ threeBlockTgtA I I I) := by
          rw [exB]
    _ = 𝟙 (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
          lunitInv I ◁ (𝟙 (I ⊗ I) ◁ ((whiskerRightEquivCounit (lunitCounit I) I).inv ▷ (𝟙 I ⊗ₘ lunitInv I)) ≫
            (whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ (((lunitInv I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I)) ≫ (𝟙 I ⊗ₘ lunitInv I))) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) ◁ ((tauIsoAssocInv (B := B)).hom ▷ ((lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I))) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ assocInv I I I) ◁ (𝟙 ((lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (lunit I ⊗ₘ 𝟙 I) ◁ ((braidUnitBetaIso (B := B)).inv ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (braidTensorUnitLeftIso (B := B)).inv ⊗≫
            𝟙 (braid (I ⊗ I) I)) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ assocInv I I I ≫ braid (I ⊗ I) I) ◁ (assocCounit I I I).inv ⊗≫
          𝟙 (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ threeBlockTgtA I I I) := by
          bicategory
    _ = 𝟙 (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
          lunitInv I ◁ ((whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ (𝟙 (I ⊗ I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ≫
            ((𝟙 I ⊗ₘ lunitInv I) ≫ (𝟙 I ⊗ₘ lunit I)) ◁ ((whiskerRightEquivCounit (lunitCounit I) I).inv ▷ (𝟙 I ⊗ₘ lunitInv I))) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) ◁ ((tauIsoAssocInv (B := B)).hom ▷ ((lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I))) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ assocInv I I I) ◁ (𝟙 ((lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (lunit I ⊗ₘ 𝟙 I) ◁ ((braidUnitBetaIso (B := B)).inv ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (braidTensorUnitLeftIso (B := B)).inv ⊗≫
            𝟙 (braid (I ⊗ I) I)) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ assocInv I I I ≫ braid (I ⊗ I) I) ◁ (assocCounit I I I).inv ⊗≫
          𝟙 (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ threeBlockTgtA I I I) := by
          rw [exC]
    _ = 𝟙 (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
          lunitInv I ◁ ((whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ (𝟙 I ⊗ₘ lunit I)) ◁ ((whiskerRightEquivCounit (lunitCounit I) I).inv ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) ◁ ((tauIsoAssocInv (B := B)).hom ▷ ((lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I))) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ assocInv I I I) ◁ (𝟙 ((lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (lunit I ⊗ₘ 𝟙 I) ◁ ((braidUnitBetaIso (B := B)).inv ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (braidTensorUnitLeftIso (B := B)).inv ⊗≫
            𝟙 (braid (I ⊗ I) I)) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ assocInv I I I ≫ braid (I ⊗ I) I) ◁ (assocCounit I I I).inv ⊗≫
          𝟙 (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ threeBlockTgtA I I I) := by
          bicategory
    _ = 𝟙 (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) ◁ ((𝟙 (𝟙 (I ⊗ (I ⊗ I))) ⊗≫
            (whiskerLeftEquivUnit I (lunitUnitI (B := B))).hom ⊗≫
            (𝟙 I ⊗ₘ lunit I) ◁ ((whiskerRightEquivCounit (lunitCounit I) I).inv ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            𝟙 (((𝟙 I ⊗ₘ lunit I) ≫ (lunitInv I ⊗ₘ 𝟙 I)) ≫ (lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I))) ≫
            (tauIsoAssocInv (B := B)).hom ▷ ((lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I))) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ assocInv I I I) ◁ (𝟙 ((lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (lunit I ⊗ₘ 𝟙 I) ◁ ((braidUnitBetaIso (B := B)).inv ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (braidTensorUnitLeftIso (B := B)).inv ⊗≫
            𝟙 (braid (I ⊗ I) I)) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ assocInv I I I ≫ braid (I ⊗ I) I) ◁ (assocCounit I I I).inv ⊗≫
          𝟙 (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ threeBlockTgtA I I I) := by
          rw [hR]; bicategory
    _ = 𝟙 (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I)) ◁ ((assocCounit I I I).inv ≫ assocInv I I I ◁ (tauIsoAssoc (B := B)).inv) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ assocInv I I I) ◁ (𝟙 ((lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (lunit I ⊗ₘ 𝟙 I) ◁ ((braidUnitBetaIso (B := B)).inv ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (braidTensorUnitLeftIso (B := B)).inv ⊗≫
            𝟙 (braid (I ⊗ I) I)) ⊗≫
          (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ assocInv I I I ≫ braid (I ⊗ I) I) ◁ (assocCounit I I I).inv ⊗≫
          𝟙 (lunitInv I ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ threeBlockTgtA I I I) := by
          rw [hQ]
    _ = _ := by
          simp only [pxTopTriv, pxB₂a, pxBeta, Shuffle22.b₂aTriv, braidTensorUnitLeftTriv, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
            Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
          bicategory

end Symmetric

end Cattrace.BraidedMonoidalBicategory
