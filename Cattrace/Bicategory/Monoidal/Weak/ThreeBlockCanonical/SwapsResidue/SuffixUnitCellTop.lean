import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.UnitStock
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.SuffixUnitMerge

/-!
# The unit companion "Suffix" of (Σ), part `SuffixUnitCellTop`

Region S2: the top unit cell `unitSwapTopSuf` of the suffix is the suffix whiskered with the stock cancellation of `Ρ_A(I,I,I) = (a• ⊙ b₂ ⊙ a•) ⊙ a`:
the counit of `a`, `b₂a : b_{I⊗I,I} ≅ a`, the counit of `a`. The mirror, at the suffix, of the Prefix region A1.

DAG node `lem_three_block_swaps_residue_suffix_units` (G2's node, the unit companion "Suffix" of the lower swaps residue (Σ) of
`lem_three_block_cyclic_shift_compat_weak`; proved by G3 hand GR under the text protocol, split `REGIONS.md` of 2026-12-02, the Prefix split of hand PX
read at the other end). Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111);
the region decomposition is the agent's (direct, from Stay's axioms through landed lemmas; no coherence theorem). Conventions: `I := unitObj B`,
composition diagrammatic, `L = lunit I`, `U = U_I`, `b = b_{I,I}`, `b₂ = b_{I⊗I,I}`, `a = a_{I,I,I}`, `suf = (U ⊗ L) ⊙ L`; the canonical stock is
`β := braidUnitBetaIso`, `b₂a := Shuffle22.b₂aTriv β : b₂ ≅ a` (`pxB₂a`, module `UnitStock`).

**Proof of S2.** The letters of `unitSwapTopSuf` are: `ε^a`; the slide `b_{(L,U)}⁻¹ : b₂ ⊙ (U ⊗ L) ≅ (L ⊗ U) ⊙ b`; `β` (`braidUnitLunitIso`); the merge
`lunitUnitMerge`; `ε^a`. By S1 (`lunitUnitMerge_eq_stock`) the merge is "insert the counit pair `(U ⊗ L•) ⊙ (U ⊗ L)`, then `τ ≅ a`". By definition
`b₂a = η^{U⊗L} ; b_{(L,U)}⁻¹ ; β ; (τ ≅ a)`: it inserts the UNIT pair `(U ⊗ L) ⊙ (U ⊗ L•)` in front of the suffix's `U ⊗ L` BEFORE the slide. The counit
pair passes the slide and `β` by the interchange law, and `(U ⊗ L) ◁ ε⁻¹ = η ▷ (U ⊗ L)` up to the unitors (the zigzag of the whiskered adjoint
equivalence `U ⊗ L_I ⊣ U ⊗ L•_I`, `zigzag_inv_of_left_triangle` solved for the insertion). The glue is `bicategory`. No mate lemma and no relation
between `τ ≅ a` and `τ' ≅ a•` is needed here. Binder `[SymmetricMonoidalBicategoryWeak B]` (the cells of `CompatCells` are bound there).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Symmetric

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- **S2.** The top unit cell of the suffix at the stock: `unitSwapTopSuf B` is the counit of `a` (on the last two letters of `Ρ_A(I,I,I)`), then
`b₂a : b_{I⊗I,I} ≅ a` (`pxB₂a`), then the counit of `a`, each whiskered by the suffix `(U ⊗ L_I) ⊙ L_I`. Proof in the module docstring (S1, one
interchange, the zigzag of `U ⊗ L_I`). -/
theorem unitSwapTopSuf_eq_stock :
    unitSwapTopSuf B =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (assocInv I I I ≫ braid (I ⊗ I) I)
          (whiskerRightIso (assocCounit I I I) ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ≪⊗≫
        whiskerLeftIso (assocInv I I I) (whiskerRightIso (pxB₂a (B := B)) ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ≪⊗≫
        whiskerRightIso (assocCounit I I I) ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ≪⊗≫ Iso.refl _ := by
  have tri := whiskerLeftEquiv_left_triangle I (lunitUnitI (B := B)) (lunitCounit I) (lunit_left_triangle I)
  have zz := zigzag_inv_of_left_triangle (whiskerLeftEquivUnit I (lunitUnitI (B := B))) (whiskerLeftEquivCounit I (lunitCounit I)) tri
  have zz' : (𝟙 I ⊗ₘ lunit I) ◁ (whiskerLeftEquivCounit I (lunitCounit I)).inv =
      (ρ_ (𝟙 I ⊗ₘ lunit I)).hom ≫ (λ_ (𝟙 I ⊗ₘ lunit I)).inv ≫ (whiskerLeftEquivUnit I (lunitUnitI (B := B))).hom ▷ (𝟙 I ⊗ₘ lunit I) ≫ (α_ (𝟙 I ⊗ₘ lunit I) (𝟙 I ⊗ₘ lunitInv I) (𝟙 I ⊗ₘ lunit I)).hom := by
    rw [← cancel_mono ((α_ (𝟙 I ⊗ₘ lunit I) (𝟙 I ⊗ₘ lunitInv I) (𝟙 I ⊗ₘ lunit I)).inv ≫ (whiskerLeftEquivUnit I (lunitUnitI (B := B))).inv ▷ (𝟙 I ⊗ₘ lunit I))]
    simp only [Category.assoc, zz, Iso.hom_inv_id_assoc, hom_inv_whiskerRight, Category.comp_id]
  have ex := whisker_exchange
    (𝟙 (braid (I ⊗ I) I ≫ (𝟙 I ⊗ₘ lunit I)) ⊗≫
            (braidNat (lunit I) (𝟙 I)).inv ⊗≫
            (lunit I ⊗ₘ 𝟙 I) ◁ (braidUnitBetaIso (B := B)).hom ⊗≫
            𝟙 ((lunit I ⊗ₘ 𝟙 I)))
    ((whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ lunit I)
  ext
  calc _ = 𝟙 (threeBlockTgtA I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          (assocInv I I I ≫ braid (I ⊗ I) I) ◁ ((assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          assocInv I I I ◁ ((𝟙 (braid (I ⊗ I) I ≫ (𝟙 I ⊗ₘ lunit I)) ⊗≫
            (braidNat (lunit I) (𝟙 I)).inv ⊗≫
            (lunit I ⊗ₘ 𝟙 I) ◁ (braidUnitBetaIso (B := B)).hom ⊗≫
            𝟙 ((lunit I ⊗ₘ 𝟙 I))) ▷ (𝟙 (I ⊗ I) ≫ lunit I) ≫
            (lunit I ⊗ₘ 𝟙 I) ◁ ((whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ lunit I)) ⊗≫
          assocInv I I I ◁ ((tauIsoAssoc (B := B)).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          (assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) := by
          simp only [unitSwapTopSuf, lunitUnitMerge_eq_stock, braidUnitLunitIso, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
            Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
          bicategory
    _ = 𝟙 (threeBlockTgtA I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          (assocInv I I I ≫ braid (I ⊗ I) I) ◁ ((assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          assocInv I I I ◁ ((braid (I ⊗ I) I ≫ (𝟙 I ⊗ₘ lunit I)) ◁ ((whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ lunit I) ≫
            (𝟙 (braid (I ⊗ I) I ≫ (𝟙 I ⊗ₘ lunit I)) ⊗≫
            (braidNat (lunit I) (𝟙 I)).inv ⊗≫
            (lunit I ⊗ₘ 𝟙 I) ◁ (braidUnitBetaIso (B := B)).hom ⊗≫
            𝟙 ((lunit I ⊗ₘ 𝟙 I))) ▷ (((𝟙 I ⊗ₘ lunitInv I) ≫ (𝟙 I ⊗ₘ lunit I)) ≫ lunit I)) ⊗≫
          assocInv I I I ◁ ((tauIsoAssoc (B := B)).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          (assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) := by
          rw [← ex]
    _ = 𝟙 (threeBlockTgtA I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          (assocInv I I I ≫ braid (I ⊗ I) I) ◁ ((assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          (assocInv I I I ≫ braid (I ⊗ I) I) ◁ (((𝟙 I ⊗ₘ lunit I) ◁ (whiskerLeftEquivCounit I (lunitCounit I)).inv) ▷ lunit I) ⊗≫
          assocInv I I I ◁ ((𝟙 (braid (I ⊗ I) I ≫ (𝟙 I ⊗ₘ lunit I)) ⊗≫
            (braidNat (lunit I) (𝟙 I)).inv ⊗≫
            (lunit I ⊗ₘ 𝟙 I) ◁ (braidUnitBetaIso (B := B)).hom ⊗≫
            𝟙 ((lunit I ⊗ₘ 𝟙 I))) ▷ ((𝟙 I ⊗ₘ lunitInv I) ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          assocInv I I I ◁ ((tauIsoAssoc (B := B)).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          (assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) := by
          bicategory
    _ = _ := by
          rw [zz']
          simp only [pxB₂a, pxBeta, Shuffle22.b₂aTriv, braidTensorUnitLeftTriv, braidTensorUnitLeftIso, varSrcLast, bicategoricalIsoComp,
            Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
          bicategory

end Symmetric

end Cattrace.BraidedMonoidalBicategory
