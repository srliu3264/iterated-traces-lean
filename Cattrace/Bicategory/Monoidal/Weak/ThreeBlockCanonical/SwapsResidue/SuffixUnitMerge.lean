import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidUnitWordTrivialization
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitorsAgreeStep2Lean
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.Monoidal.BraidNatMate

/-!
# The unit companion "Suffix" of (Σ), part `SuffixUnitMerge`

Region S1: `lunitUnitMerge` (`υ_I` and Stay's `μ_{I,I}`, the unit cell that merges `(L_I ⊗ U) ⊙ L_I` into `a ⊙ (U ⊗ L_I) ⊙ L_I`) is the stock form
"insert the counit pair `(U ⊗ L•_I) ⊙ (U ⊗ L_I)` behind `L_I ⊗ U`, then `τ ≅ a`" (`tauIsoAssoc`). The mirror, at the suffix, of the Prefix region L3
(`lunitInvUnitSplit` against `tauIsoAssocInv`).

DAG node `lem_three_block_swaps_residue_suffix_units` (G2's node, the unit companion "Suffix" of the lower swaps residue (Σ) of
`lem_three_block_cyclic_shift_compat_weak`; proved by G3 hand GR under the text protocol, split `REGIONS.md` of 2026-12-02, the Prefix split of hand PX
read at the other end). Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111);
the region decomposition is the agent's (direct, from Stay's axioms through landed lemmas; no coherence theorem). Conventions: `I := unitObj B`,
composition diagrammatic, `L = L_I = lunit I`, `U = U_I`, `a = a_{I,I,I}`, `τ = (L ⊗ U) ⊙ (U ⊗ L•)`.

**Proof of S1.** By definition `lunitUnitMerge = ((υ ⊗ U) ▷ L) ; (μ ▷ L)` and `υ ⊗ U = θ₂` (T2 at `I`, the landed `unitorsAgreeStep₂_eq_map₂Iso`). By
definition `tauIsoAssoc = (θ₂ ▷ (U ⊗ L•)) ; (μ ▷ (U ⊗ L•)) ; a ◁ (η^{U⊗L})⁻¹`. In the stock form the inserted counit pair passes `θ₂ ; μ` by the
interchange law and then meets `(η^{U⊗L})⁻¹` in the inverse zigzag `(U ⊗ L) ◁ ε⁻¹ ; a°⁻¹ ; η⁻¹ ▷ (U ⊗ L) = r° ; l°⁻¹` of the whiskered adjoint equivalence
`U ⊗ L_I ⊣ U ⊗ L•_I` (`zigzag_inv_of_left_triangle` on `whiskerLeftEquiv_left_triangle` and `lunit_left_triangle`). The glue is `bicategory`. No
braiding is used; the binder is `[BraidedMonoidalBicategoryWeak B]` because `tauIsoAssoc` is stated there.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- **S1.** `lunitUnitMerge : (L_I ⊗ U) ⊙ L_I ≅ a ⊙ (U ⊗ L_I) ⊙ L_I` at the stock: the counit pair `(U ⊗ L•_I) ⊙ (U ⊗ L_I)` of `U ⊗ L_I` inserted behind
`L_I ⊗ U` (`whiskerLeftEquivCounit I (lunitCounit I)`, inverted), then `tauIsoAssoc : (L_I ⊗ U) ⊙ (U ⊗ L•_I) ≅ a`. Proof in the module docstring
(T2 at `I`, one interchange, one zigzag of `U ⊗ L_I`). -/
theorem lunitUnitMerge_eq_stock :
    lunitUnitMerge (B := B) =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (lunit I ⊗ₘ 𝟙 I)
          (whiskerRightIso (whiskerLeftEquivCounit I (lunitCounit I)).symm (lunit I)) ≪⊗≫
        whiskerRightIso tauIsoAssoc ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ≪⊗≫ Iso.refl _ := by
  have tri := whiskerLeftEquiv_left_triangle I (lunitUnitI (B := B)) (lunitCounit I) (lunit_left_triangle I)
  have zz := zigzag_inv_of_left_triangle (whiskerLeftEquivUnit I (lunitUnitI (B := B))) (whiskerLeftEquivCounit I (lunitCounit I)) tri
  have ex := whisker_exchange ((unitorsAgreeStep₂ (B := B)).hom ≫ (middleTwoUnitor I I).hom) ((whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ lunit I)
  ext
  trans (𝟙 ((lunit I ⊗ₘ 𝟙 I) ≫ lunit I) ⊗≫
        (unitorsAgreeStep₂ (B := B)).hom ▷ lunit I ⊗≫
        (middleTwoUnitor I I).hom ▷ lunit I ⊗≫
        𝟙 (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I))
  · simp only [lunitUnitMerge, unitorsAgreeStep₂_eq_map₂Iso, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom]
    bicategory
  · symm
    calc _ = 𝟙 ((lunit I ⊗ₘ 𝟙 I) ≫ lunit I) ⊗≫
          ((lunit I ⊗ₘ 𝟙 I) ◁ ((whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ lunit I) ≫
          ((unitorsAgreeStep₂ (B := B)).hom ≫ (middleTwoUnitor I I).hom) ▷ (((𝟙 I ⊗ₘ lunitInv I) ≫ (𝟙 I ⊗ₘ lunit I)) ≫ lunit I)) ⊗≫
          assoc I I I ◁ ((whiskerLeftEquivUnit I (lunitUnitI (B := B))).inv ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          𝟙 (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) := by
          simp only [tauIsoAssoc, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
          bicategory
      _ = 𝟙 ((lunit I ⊗ₘ 𝟙 I) ≫ lunit I) ⊗≫
          (((unitorsAgreeStep₂ (B := B)).hom ≫ (middleTwoUnitor I I).hom) ▷ (𝟙 (I ⊗ I) ≫ lunit I) ≫
          (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I)) ◁ ((whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ lunit I)) ⊗≫
          assoc I I I ◁ ((whiskerLeftEquivUnit I (lunitUnitI (B := B))).inv ▷ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I)) ⊗≫
          𝟙 (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) := by
          rw [ex]
      _ = 𝟙 ((lunit I ⊗ₘ 𝟙 I) ≫ lunit I) ⊗≫
          (unitorsAgreeStep₂ (B := B)).hom ▷ lunit I ⊗≫
          (middleTwoUnitor I I).hom ▷ lunit I ⊗≫
          assoc I I I ◁ (((𝟙 I ⊗ₘ lunit I) ◁ (whiskerLeftEquivCounit I (lunitCounit I)).inv ≫ (α_ (𝟙 I ⊗ₘ lunit I) (𝟙 I ⊗ₘ lunitInv I) (𝟙 I ⊗ₘ lunit I)).inv ≫ (whiskerLeftEquivUnit I (lunitUnitI (B := B))).inv ▷ (𝟙 I ⊗ₘ lunit I)) ▷ lunit I) ⊗≫
          𝟙 (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≫ lunit I) := by
          bicategory
      _ = _ := by
          rw [zz]; bicategory

end Braided

end Cattrace.BraidedMonoidalBicategory
