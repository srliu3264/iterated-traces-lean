import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.XiUnit
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.SuffixUnitCellTop
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.SuffixUnitCellBot

/-!
# The unit companion "Suffix" of (Σ), part `SuffixUnits`

The closing lemma `swapsResidue_suffix_units : unitResidueTopSuf B = unitResidueBotSuf B`, an equality of 2-ISOMORPHISMS, from which
`threeBlockSwapsResidueSuffix_weak` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue`, the equality of their `hom`s) is
`congrArg Iso.hom`: at the suffix `(U ⊗ L_I) ⊙ L_I` of the necklace, `Ξ_{I,I,I}` followed by the unit cell of the top swap equals the two unit cells of
the bottom swaps — the unit cell of the double rotation is the product of the two unit cells. (The lemma is stated for the isomorphisms and not for
their `hom`s because the `hom` form is word for word the statement of the head, which a part module may not state again.)

DAG node `lem_three_block_swaps_residue_suffix_units` (G2's node, the unit companion "Suffix" of the lower swaps residue (Σ) of
`lem_three_block_cyclic_shift_compat_weak`; proved by G3 hand GR under the text protocol, split `REGIONS.md` of 2026-12-02, the Prefix split of hand PX
read at the other end). Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111);
the region decomposition is the agent's (direct, from Stay's axioms through landed lemmas; no coherence theorem). Conventions: `I := unitObj B`,
composition diagrammatic, `b₂ = b_{I⊗I,I}`, `b₂' = b_{I,I⊗I}`, `a = a_{I,I,I}`, `suf = (U ⊗ L_I) ⊙ L_I`; the canonical stock is `β := braidUnitBetaIso`,
`b₂a := Shuffle22.b₂aTriv β : b₂ ≅ a`, `b₂'ā := Shuffle22.b₂'āTriv β : b₂' ≅ a•` (module `UnitStock`).

**Proof.** Left side: `Ξ_A(I,I,I) = Ξ_{I,I,I} ▷ a` (definition of `threeBlockXiIsoA`), `Ξ_{I,I,I} = b₂'ā` (on the first `b₂'`), `b₂'ā` (on the second),
`b₂a⁻¹` (on the middle `a`) by the shared region A6 (`threeBlockXiIso_unit_eq_stock`, module `XiUnit`); then the top cell, which is `ε^a`, `b₂a`, `ε^a` by
S2 (`unitSwapTopSuf_eq_stock`). The inserted `b₂a⁻¹` passes the first `ε^a` by the interchange law and cancels against `b₂a`; what is left is
`b₂'ā`, `b₂'ā`, `ε^a` (inner pair), `ε^a` (outer pair). Right side: the bottom cell `Φ = b₂'ā ; ε^a` (S3, `unitSwapBotSuf_eq_stock`) under `(b₂' ⊙ a) ◁ −`
and then `Φ` again; the first letter `b₂'ā` of the second `Φ` passes the whiskered `Φ` by the interchange law, which gives the same four cells. No
triangle identity; the glue is `bicategory`. Binder `[SymmetricMonoidalBicategoryWeak B]`. The two unit facts the statement needs
(`ν_{I,I} = β ⋆ β` and the braiding-unit lemma) enter through A6 only.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Symmetric

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- **The closing lemma of the Suffix item**: the two sides of (Σ) at the suffix are the same 2-isomorphism, `unitResidueTopSuf B =
unitResidueBotSuf B` (the head `threeBlockSwapsResidueSuffix_weak` is `congrArg Iso.hom` of it), from S2 (`unitSwapTopSuf_eq_stock`), S3
(`unitSwapBotSuf_eq_stock`) and `Ξ_{I,I,I}` at the stock (A6, `threeBlockXiIso_unit_eq_stock`): two interchanges and `b₂a⁻¹ ; b₂a = 𝟙`. Proof in the
module docstring. -/
theorem swapsResidue_suffix_units : unitResidueTopSuf B = unitResidueBotSuf B := by
  ext
  have exT := whisker_exchange (pxB₂a (B := B)).inv ((assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I))
  have exB := whisker_exchange ((pxB₂'ā (B := B)).hom ▷ assoc I I I)
    (𝟙 (braid I (I ⊗ I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
            (pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
            (assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I))
  trans (𝟙 (threeBlockSrcA I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
        (pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ braid I (I ⊗ I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
        (assocInv I I I ≫ assoc I I I) ◁ ((pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
        (assocInv I I I ≫ assoc I I I) ◁ ((assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
        (assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
        𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I))
  · calc _ = 𝟙 (threeBlockSrcA I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          (pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ braid I (I ⊗ I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          (assocInv I I I ≫ assoc I I I) ◁ ((pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          assocInv I I I ◁ ((pxB₂a (B := B)).inv ▷ ((assocInv I I I ≫ assoc I I I) ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ≫
            braid (I ⊗ I) I ◁ ((assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I))) ⊗≫
          assocInv I I I ◁ ((pxB₂a (B := B)).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          (assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) := by
          simp only [unitResidueTopSuf, unitSwapTopSuf_eq_stock, threeBlockXiIsoA, threeBlockXiIso_unit_eq_stock, pxXiRef₀, pxXiRef₈,
            bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
            whiskerRightIso_inv]
          bicategory
      _ = 𝟙 (threeBlockSrcA I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          (pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ braid I (I ⊗ I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          (assocInv I I I ≫ assoc I I I) ◁ ((pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          assocInv I I I ◁ (assoc I I I ◁ ((assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ≫
            (pxB₂a (B := B)).inv ▷ (𝟙 (I ⊗ (I ⊗ I)) ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          assocInv I I I ◁ ((pxB₂a (B := B)).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          (assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) := by
          rw [← exT]
      _ = 𝟙 (threeBlockSrcA I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          (pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ braid I (I ⊗ I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          (assocInv I I I ≫ assoc I I I) ◁ ((pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          (assocInv I I I ≫ assoc I I I) ◁ ((assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          assocInv I I I ◁ (((pxB₂a (B := B)).inv ≫ (pxB₂a (B := B)).hom) ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          (assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) := by
          bicategory
      _ = _ := by
          rw [Iso.inv_hom_id]; bicategory
  · symm
    calc _ = 𝟙 (threeBlockSrcA I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          ((braid I (I ⊗ I) ≫ assoc I I I) ◁ (𝟙 (braid I (I ⊗ I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
            (pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
            (assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ≫
            ((pxB₂'ā (B := B)).hom ▷ assoc I I I) ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          (assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) := by
          simp only [unitResidueBotSuf, unitSwapBotSuf_eq_stock, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom]
          bicategory
      _ = 𝟙 (threeBlockSrcA I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          (((pxB₂'ā (B := B)).hom ▷ assoc I I I) ▷ (braid I (I ⊗ I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ≫
            (assocInv I I I ≫ assoc I I I) ◁ (𝟙 (braid I (I ⊗ I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
            (pxB₂'ā (B := B)).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
            (assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
            𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I))) ⊗≫
          (assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ⊗≫
          𝟙 ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) := by
          rw [exB]
      _ = _ := by
          bicategory

end Symmetric

end Cattrace.BraidedMonoidalBicategory
