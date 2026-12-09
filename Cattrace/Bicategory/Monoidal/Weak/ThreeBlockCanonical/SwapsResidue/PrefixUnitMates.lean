import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidUnitWordTrivialization
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5t
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region5t
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates

/-!
# The unit companion "Prefix" of (Σ), part `PrefixUnitMates`

Regions L1, L2: the pseudonaturality cells of the braiding at `(U_I, L•_I)` and `(L•_I, U_I)` are the mates of BU's
`braidTensorUnitRightIso`, `braidTensorUnitLeftIso` (instances of the landed `braidNat_inv_eq_vmate_weak` and its second-slot twin).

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

/-- **L1.** `b_{(U,L•_I)}` is the mate of `b_{(U,L_I)}⁻¹` (in the form `braidTensorUnitRightIso`) along `U ⊗ L_I ⊣ U ⊗ L•_I`. -/
theorem braidNat_unit_lunitInv_mate :
    braidNat (𝟙 I) (lunitInv I) =
      whiskerLeftIso (𝟙 I ⊗ₘ lunitInv I) braidTensorUnitRightIso ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerLeftEquivCounit I (lunitCounit I)) (braid I I ≫ (lunitInv I ⊗ₘ 𝟙 I)) ≪≫ λ_ _ := by
  rw [braidNat_inv_eq_vmate_weak I lunitUnitI (lunitCounit I) (lunit_left_triangle I)]
  ext
  simp only [vmate_hom, braidTensorUnitRightIso, varSrcLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- **L2.** `b_{(L•_I,U)}` is the mate of `b_{(L_I,U)}⁻¹` (in the form `braidTensorUnitLeftIso`) along `L_I ⊗ U ⊣ L•_I ⊗ U`. -/
theorem braidNat_lunitInv_unit_mate :
    braidNat (lunitInv I) (𝟙 I) =
      whiskerLeftIso (lunitInv I ⊗ₘ 𝟙 I) braidTensorUnitLeftIso ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerRightEquivCounit (lunitCounit I) I) (braid I I ≫ (𝟙 I ⊗ₘ lunitInv I)) ≪≫ λ_ _ := by
  rw [braidNat_inv_eq_vmate_snd_weak I lunitUnitI (lunitCounit I) (lunit_left_triangle I)]
  ext
  simp only [vmate_hom, braidTensorUnitLeftIso, varSrcLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end Braided

end Cattrace.BraidedMonoidalBicategory
