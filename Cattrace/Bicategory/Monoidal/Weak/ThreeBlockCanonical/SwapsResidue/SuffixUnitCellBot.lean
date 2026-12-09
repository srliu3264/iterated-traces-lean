import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.UnitStock
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.UnitTauMates
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.SuffixUnitMerge

/-!
# The unit companion "Suffix" of (Σ), part `SuffixUnitCellBot`

Region S3: the bottom unit cell `unitSwapBotSuf` of the suffix is the suffix whiskered with the stock cancellation of `b_{I,I⊗I} ⊙ a`:
`b₂'ā : b_{I,I⊗I} ≅ a•`, then the counit of `a`. The mirror, at the suffix, of the Prefix region A2.

DAG node `lem_three_block_swaps_residue_suffix_units` (G2's node, the unit companion "Suffix" of the lower swaps residue (Σ) of
`lem_three_block_cyclic_shift_compat_weak`; proved by G3 hand GR under the text protocol, split `REGIONS.md` of 2026-12-02, the Prefix split of hand PX
read at the other end). Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111);
the region decomposition is the agent's (direct, from Stay's axioms through landed lemmas; no coherence theorem). Conventions: `I := unitObj B`,
composition diagrammatic, `L = lunit I`, `U = U_I`, `b = b_{I,I}`, `b₂' = b_{I,I⊗I}`, `a = a_{I,I,I}`, `suf = (U ⊗ L) ⊙ L`, `τ = (L ⊗ U) ⊙ (U ⊗ L•)`,
`τ' = (U ⊗ L) ⊙ (L• ⊗ U)`; the canonical stock is `β := braidUnitBetaIso`, `b₂'ā := Shuffle22.b₂'āTriv β : b₂' ≅ a•` (`pxB₂'ā`, module `UnitStock`).

**Proof of S3** (from the right side to the left). By definition `b₂'ā = η^{L⊗U} ; b_{(U,L)}⁻¹ ; β ; (τ' ≅ a•)`: the unit pair `(L ⊗ U) ⊙ (L• ⊗ U)` is
inserted behind `b₂'`, the slide and `β` turn `b₂' ⊙ (L ⊗ U)` into `U ⊗ L` (the cell `K`), and `tauIsoAssocInv` closes `τ'` to `a•`, which the counit
of `a` cancels against the word's `a`. (1) By the Prefix region L4 (`tauIsoAssocInv_tauIsoAssoc_counit`: `τ' ≅ a•` and `τ ≅ a` are mates) with
`τ ≅ a` moved across (`h4'`), `(τ' ≅ a•) ▷ a ; ε^a` is `(τ ≅ a)⁻¹` on the word's `a`, the counit `ε^{L⊗U}` on the middle pair and `(η^{U⊗L})⁻¹` on the
outer pair. (2) `(τ ≅ a)⁻¹` passes the insertion and `K` (interchange); the counit `ε^{L⊗U}` passes `K` (interchange) and meets the inserted unit pair in
the left triangle of `L_I ⊗ U ⊣ L•_I ⊗ U` (`whiskerRightEquiv_left_triangle`). (3) `(η^{U⊗L})⁻¹ ▷ (U ⊗ L)` is `(U ⊗ L) ◁ ε^{U⊗L}` up to the unitors (the left
triangle of `U ⊗ L_I ⊣ U ⊗ L•_I`), and this counit passes `K` (interchange). (4) What is left — `(τ ≅ a)⁻¹`, the counit pair of `U ⊗ L` removed, the
slide, `β` — is the left side: the merge inverted (S1, `lunitUnitMerge_eq_stock`), `b_{(U,L)}⁻¹`, `braidUnitLunitIso`. The glue is `bicategory`.
Binder `[SymmetricMonoidalBicategoryWeak B]` (the cells of `CompatCells` are bound there).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Symmetric

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- **S3.** The bottom unit cell of the suffix at the stock: `unitSwapBotSuf B` is `b₂'ā : b_{I,I⊗I} ≅ a•` (`pxB₂'ā`) followed by the counit of `a`,
each whiskered by the suffix `(U ⊗ L_I) ⊙ L_I`. Proof in the module docstring (S1, the mate relation L4 of `τ ≅ a` and `τ' ≅ a•`, three interchanges,
the left triangles of `L_I ⊗ U` and of `U ⊗ L_I`). -/
theorem unitSwapBotSuf_eq_stock :
    unitSwapBotSuf B =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (pxB₂'ā (B := B)) (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ≪⊗≫
        whiskerRightIso (assocCounit I I I) ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ≪⊗≫ Iso.refl _ := by
  have triUL := whiskerLeftEquiv_left_triangle I (lunitUnitI (B := B)) (lunitCounit I) (lunit_left_triangle I)
  have triLU := whiskerRightEquiv_left_triangle (lunitUnitI (B := B)) (lunitCounit I) (lunit_left_triangle I) I
  have hUL : (whiskerLeftEquivUnit I (lunitUnitI (B := B))).inv ▷ (𝟙 I ⊗ₘ lunit I) =
      (α_ (𝟙 I ⊗ₘ lunit I) (𝟙 I ⊗ₘ lunitInv I) (𝟙 I ⊗ₘ lunit I)).hom ≫ (𝟙 I ⊗ₘ lunit I) ◁ (whiskerLeftEquivCounit I (lunitCounit I)).hom ≫ (ρ_ (𝟙 I ⊗ₘ lunit I)).hom ≫ (λ_ (𝟙 I ⊗ₘ lunit I)).inv := by
    rw [← cancel_epi ((whiskerLeftEquivUnit I (lunitUnitI (B := B))).hom ▷ (𝟙 I ⊗ₘ lunit I)), hom_inv_whiskerRight, reassoc_of% triUL]
    simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  have h4 : (tauIsoAssocInv (B := B)).hom ▷ ((lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ≫ assocInv I I I ◁ (tauIsoAssoc (B := B)).hom ≫ (assocCounit I I I).hom =
      (𝟙 (((𝟙 I ⊗ₘ lunit I) ≫ (lunitInv I ⊗ₘ 𝟙 I)) ≫ (lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (𝟙 I ⊗ₘ lunit I) ◁ ((whiskerRightEquivCounit (lunitCounit I) I).hom ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (whiskerLeftEquivUnit I (lunitUnitI (B := B))).inv ⊗≫
            𝟙 (𝟙 (I ⊗ (I ⊗ I)))) := by
    have h := congrArg Iso.hom (tauIsoAssocInv_tauIsoAssoc_counit (B := B))
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp, Iso.refl_hom, Iso.symm_hom] at h
    exact h.trans (by bicategory)
  have ex4 := whisker_exchange (tauIsoAssocInv (B := B)).hom (tauIsoAssoc (B := B)).inv
  have h4' : (tauIsoAssocInv (B := B)).hom ▷ assoc I I I ≫ (assocCounit I I I).hom =
      ((𝟙 I ⊗ₘ lunit I) ≫ (lunitInv I ⊗ₘ 𝟙 I)) ◁ (tauIsoAssoc (B := B)).inv ≫
        (𝟙 (((𝟙 I ⊗ₘ lunit I) ≫ (lunitInv I ⊗ₘ 𝟙 I)) ≫ (lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (𝟙 I ⊗ₘ lunit I) ◁ ((whiskerRightEquivCounit (lunitCounit I) I).hom ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (whiskerLeftEquivUnit I (lunitUnitI (B := B))).inv ⊗≫
            𝟙 (𝟙 (I ⊗ (I ⊗ I)))) := by
    rw [← h4, ← Category.assoc, ex4]
    simp only [Category.assoc, whiskerLeft_inv_hom_assoc]
  have exG := whisker_exchange
    (𝟙 (braid I (I ⊗ I)) ⊗≫
            braid I (I ⊗ I) ◁ (whiskerRightEquivUnit (lunitUnitI (B := B)) I).hom ⊗≫
            (𝟙 (braid I (I ⊗ I) ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
            (braidNat (𝟙 I) (lunit I)).inv ⊗≫
            (𝟙 I ⊗ₘ lunit I) ◁ (braidUnitBetaIso (B := B)).hom ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunit I))) ▷ (lunitInv I ⊗ₘ 𝟙 I) ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ (lunitInv I ⊗ₘ 𝟙 I)))
    (tauIsoAssoc (B := B)).inv
  have exK := whisker_exchange
    (𝟙 (braid I (I ⊗ I) ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
            (braidNat (𝟙 I) (lunit I)).inv ⊗≫
            (𝟙 I ⊗ₘ lunit I) ◁ (braidUnitBetaIso (B := B)).hom ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunit I)))
    ((whiskerRightEquivCounit (lunitCounit I) I).hom ▷ ((𝟙 I ⊗ₘ lunitInv I) ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I))
  have exK2 := whisker_exchange
    (𝟙 (braid I (I ⊗ I) ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
            (braidNat (𝟙 I) (lunit I)).inv ⊗≫
            (𝟙 I ⊗ₘ lunit I) ◁ (braidUnitBetaIso (B := B)).hom ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunit I)))
    ((whiskerLeftEquivCounit I (lunitCounit I)).hom ▷ lunit I)
  ext
  symm
  calc _ = 𝟙 (braid I (I ⊗ I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          (𝟙 (braid I (I ⊗ I)) ⊗≫
            braid I (I ⊗ I) ◁ (whiskerRightEquivUnit (lunitUnitI (B := B)) I).hom ⊗≫
            (𝟙 (braid I (I ⊗ I) ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
            (braidNat (𝟙 I) (lunit I)).inv ⊗≫
            (𝟙 I ⊗ₘ lunit I) ◁ (braidUnitBetaIso (B := B)).hom ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunit I))) ▷ (lunitInv I ⊗ₘ 𝟙 I) ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ (lunitInv I ⊗ₘ 𝟙 I))) ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          ((tauIsoAssocInv (B := B)).hom ▷ assoc I I I ≫ (assocCounit I I I).hom) ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) := by
          simp only [pxB₂'ā, pxBeta, Shuffle22.b₂'āTriv, braidTensorUnitRightTriv, braidTensorUnitRightIso, varSrcLast, bicategoricalIsoComp,
            Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
          bicategory
    _ = 𝟙 (braid I (I ⊗ I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          (𝟙 (braid I (I ⊗ I)) ⊗≫
            braid I (I ⊗ I) ◁ (whiskerRightEquivUnit (lunitUnitI (B := B)) I).hom ⊗≫
            (𝟙 (braid I (I ⊗ I) ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
            (braidNat (𝟙 I) (lunit I)).inv ⊗≫
            (𝟙 I ⊗ₘ lunit I) ◁ (braidUnitBetaIso (B := B)).hom ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunit I))) ▷ (lunitInv I ⊗ₘ 𝟙 I) ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ (lunitInv I ⊗ₘ 𝟙 I))) ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          (((𝟙 I ⊗ₘ lunit I) ≫ (lunitInv I ⊗ₘ 𝟙 I)) ◁ (tauIsoAssoc (B := B)).inv ≫
            (𝟙 (((𝟙 I ⊗ₘ lunit I) ≫ (lunitInv I ⊗ₘ 𝟙 I)) ≫ (lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (𝟙 I ⊗ₘ lunit I) ◁ ((whiskerRightEquivCounit (lunitCounit I) I).hom ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (whiskerLeftEquivUnit I (lunitUnitI (B := B))).inv ⊗≫
            𝟙 (𝟙 (I ⊗ (I ⊗ I))))) ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) := by
          rw [h4']
    _ = 𝟙 (braid I (I ⊗ I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          ((𝟙 (braid I (I ⊗ I)) ⊗≫
            braid I (I ⊗ I) ◁ (whiskerRightEquivUnit (lunitUnitI (B := B)) I).hom ⊗≫
            (𝟙 (braid I (I ⊗ I) ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
            (braidNat (𝟙 I) (lunit I)).inv ⊗≫
            (𝟙 I ⊗ₘ lunit I) ◁ (braidUnitBetaIso (B := B)).hom ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunit I))) ▷ (lunitInv I ⊗ₘ 𝟙 I) ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ (lunitInv I ⊗ₘ 𝟙 I))) ▷ assoc I I I ≫
            ((𝟙 I ⊗ₘ lunit I) ≫ (lunitInv I ⊗ₘ 𝟙 I)) ◁ (tauIsoAssoc (B := B)).inv) ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          (𝟙 (((𝟙 I ⊗ₘ lunit I) ≫ (lunitInv I ⊗ₘ 𝟙 I)) ≫ (lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (𝟙 I ⊗ₘ lunit I) ◁ ((whiskerRightEquivCounit (lunitCounit I) I).hom ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (whiskerLeftEquivUnit I (lunitUnitI (B := B))).inv ⊗≫
            𝟙 (𝟙 (I ⊗ (I ⊗ I)))) ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) := by
          bicategory
    _ = 𝟙 (braid I (I ⊗ I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          (braid I (I ⊗ I) ◁ (tauIsoAssoc (B := B)).inv ≫
            (𝟙 (braid I (I ⊗ I)) ⊗≫
            braid I (I ⊗ I) ◁ (whiskerRightEquivUnit (lunitUnitI (B := B)) I).hom ⊗≫
            (𝟙 (braid I (I ⊗ I) ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
            (braidNat (𝟙 I) (lunit I)).inv ⊗≫
            (𝟙 I ⊗ₘ lunit I) ◁ (braidUnitBetaIso (B := B)).hom ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunit I))) ▷ (lunitInv I ⊗ₘ 𝟙 I) ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ (lunitInv I ⊗ₘ 𝟙 I))) ▷ ((lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I))) ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          (𝟙 (((𝟙 I ⊗ₘ lunit I) ≫ (lunitInv I ⊗ₘ 𝟙 I)) ≫ (lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (𝟙 I ⊗ₘ lunit I) ◁ ((whiskerRightEquivCounit (lunitCounit I) I).hom ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
            (whiskerLeftEquivUnit I (lunitUnitI (B := B))).inv ⊗≫
            𝟙 (𝟙 (I ⊗ (I ⊗ I)))) ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) := by
          rw [← exG]
    _ = 𝟙 (braid I (I ⊗ I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          braid I (I ⊗ I) ◁ ((tauIsoAssoc (B := B)).inv ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          braid I (I ⊗ I) ◁ ((whiskerRightEquivUnit (lunitUnitI (B := B)) I).hom ▷ ((lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          ((𝟙 (braid I (I ⊗ I) ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
            (braidNat (𝟙 I) (lunit I)).inv ⊗≫
            (𝟙 I ⊗ₘ lunit I) ◁ (braidUnitBetaIso (B := B)).hom ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunit I))) ▷ (((lunitInv I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I)) ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ≫
            (𝟙 I ⊗ₘ lunit I) ◁ ((whiskerRightEquivCounit (lunitCounit I) I).hom ▷ ((𝟙 I ⊗ₘ lunitInv I) ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I))) ⊗≫
          (whiskerLeftEquivUnit I (lunitUnitI (B := B))).inv ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) := by
          bicategory
    _ = 𝟙 (braid I (I ⊗ I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          braid I (I ⊗ I) ◁ ((tauIsoAssoc (B := B)).inv ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          braid I (I ⊗ I) ◁ ((whiskerRightEquivUnit (lunitUnitI (B := B)) I).hom ▷ ((lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          ((braid I (I ⊗ I) ≫ (lunit I ⊗ₘ 𝟙 I)) ◁ ((whiskerRightEquivCounit (lunitCounit I) I).hom ▷ ((𝟙 I ⊗ₘ lunitInv I) ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ≫
            (𝟙 (braid I (I ⊗ I) ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
            (braidNat (𝟙 I) (lunit I)).inv ⊗≫
            (𝟙 I ⊗ₘ lunit I) ◁ (braidUnitBetaIso (B := B)).hom ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunit I))) ▷ (𝟙 (I ⊗ I) ≫ (𝟙 I ⊗ₘ lunitInv I) ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          (whiskerLeftEquivUnit I (lunitUnitI (B := B))).inv ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) := by
          rw [← exK]
    _ = 𝟙 (braid I (I ⊗ I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          braid I (I ⊗ I) ◁ ((tauIsoAssoc (B := B)).inv ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          braid I (I ⊗ I) ◁ (((whiskerRightEquivUnit (lunitUnitI (B := B)) I).hom ▷ (lunit I ⊗ₘ 𝟙 I) ≫ (α_ (lunit I ⊗ₘ 𝟙 I) (lunitInv I ⊗ₘ 𝟙 I) (lunit I ⊗ₘ 𝟙 I)).hom ≫ (lunit I ⊗ₘ 𝟙 I) ◁ (whiskerRightEquivCounit (lunitCounit I) I).hom) ▷ ((𝟙 I ⊗ₘ lunitInv I) ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          (𝟙 (braid I (I ⊗ I) ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
            (braidNat (𝟙 I) (lunit I)).inv ⊗≫
            (𝟙 I ⊗ₘ lunit I) ◁ (braidUnitBetaIso (B := B)).hom ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunit I))) ▷ ((𝟙 I ⊗ₘ lunitInv I) ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          ((whiskerLeftEquivUnit I (lunitUnitI (B := B))).inv ▷ (𝟙 I ⊗ₘ lunit I)) ▷ lunit I ⊗≫
          𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) := by
          bicategory
    _ = 𝟙 (braid I (I ⊗ I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          braid I (I ⊗ I) ◁ ((tauIsoAssoc (B := B)).inv ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          ((𝟙 (braid I (I ⊗ I) ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
            (braidNat (𝟙 I) (lunit I)).inv ⊗≫
            (𝟙 I ⊗ₘ lunit I) ◁ (braidUnitBetaIso (B := B)).hom ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunit I))) ▷ (((𝟙 I ⊗ₘ lunitInv I) ≫ (𝟙 I ⊗ₘ lunit I)) ≫ lunit I) ≫
            (𝟙 I ⊗ₘ lunit I) ◁ ((whiskerLeftEquivCounit I (lunitCounit I)).hom ▷ lunit I)) ⊗≫
          𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) := by
          rw [triLU, hUL]; bicategory
    _ = 𝟙 (braid I (I ⊗ I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          braid I (I ⊗ I) ◁ ((tauIsoAssoc (B := B)).inv ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          ((braid I (I ⊗ I) ≫ (lunit I ⊗ₘ 𝟙 I)) ◁ ((whiskerLeftEquivCounit I (lunitCounit I)).hom ▷ lunit I) ≫
            (𝟙 (braid I (I ⊗ I) ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
            (braidNat (𝟙 I) (lunit I)).inv ⊗≫
            (𝟙 I ⊗ₘ lunit I) ◁ (braidUnitBetaIso (B := B)).hom ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunit I))) ▷ (𝟙 (I ⊗ I) ≫ lunit I)) ⊗≫
          𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) := by
          rw [← exK2]
    _ = _ := by
          simp only [unitSwapBotSuf, lunitUnitMerge_eq_stock, braidUnitLunitIso, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
            whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
          bicategory

end Symmetric

end Cattrace.BraidedMonoidalBicategory
