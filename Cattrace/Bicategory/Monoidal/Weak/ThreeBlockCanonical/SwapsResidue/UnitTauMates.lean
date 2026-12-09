import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidUnitWordTrivialization
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates

/-!
# The unit companion "Prefix" of (Σ), part `UnitTauMates`

Region L4: BU's two comparisons `tauIsoAssoc : τ ≅ a`, `tauIsoAssocInv : τ' ≅ a•` are mates.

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

/-- **L4.** `τ' ≅ a•` and `τ ≅ a` are mates: `τ' ⊙ τ ≅ a• ⊙ a ≅ 𝟙` is the cancellation of the four unit letters. -/
theorem tauIsoAssocInv_tauIsoAssoc_counit :
    whiskerRightIso tauIsoAssocInv ((lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ≪≫
        whiskerLeftIso (assocInv I I I) tauIsoAssoc ≪≫ assocCounit I I I =
      (Iso.refl _ ≪⊗≫
        whiskerLeftIso (𝟙 I ⊗ₘ lunit I)
          (whiskerRightIso (whiskerRightEquivCounit (lunitCounit I) I) (𝟙 I ⊗ₘ lunitInv I)) ≪⊗≫
        (whiskerLeftEquivUnit I lunitUnitI).symm) := by
  -- the left triangle of `L_I ⊗ U ⊣ L•_I ⊗ U`, solved for the removal of the unit
  have tri := whiskerRightEquiv_left_triangle lunitUnitI (lunitCounit I) (lunit_left_triangle I) I
  have hTri : (whiskerRightEquivUnit lunitUnitI I).inv ▷ (lunit I ⊗ₘ 𝟙 I) =
      (α_ _ _ _).hom ≫ (lunit I ⊗ₘ 𝟙 I) ◁ (whiskerRightEquivCounit (lunitCounit I) I).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv := by
    rw [← cancel_epi ((whiskerRightEquivUnit lunitUnitI I).hom ▷ (lunit I ⊗ₘ 𝟙 I)), hom_inv_whiskerRight, reassoc_of% tri]
    simp
  have ex4 := whisker_exchange (assocCounit I I I).inv (whiskerLeftEquivUnit I lunitUnitI).inv
  ext
  simp only [tauIsoAssocInv, tauIsoAssoc, varTgtFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  -- the cells of `τ' ≅ a•` before the cancellation of `(L_I ⊗ U) ⊙ (L•_I ⊗ U)`: the inverse counit of `a`, `μ⁻¹`, `θ₂⁻¹`, as one cell
  obtain ⟨Φ, hΦ⟩ : ∃ x : ((𝟙 I ⊗ₘ lunit I) ⟶ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)), x =
      𝟙 _ ⊗≫ (assocCounit I I I).inv ▷ (𝟙 I ⊗ₘ lunit I) ⊗≫ assocInv I I I ◁ (middleTwoUnitor I I).inv ⊗≫
        assocInv I I I ◁ unitorsAgreeStep₂.inv ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  have exA := whisker_exchange Φ ((whiskerRightEquivCounit (lunitCounit I) I).hom ▷ (𝟙 I ⊗ₘ lunitInv I))
  trans (𝟙 _ ⊗≫ Φ ▷ ((lunitInv I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
      assocInv I I I ◁ (((whiskerRightEquivUnit lunitUnitI I).inv ▷ (lunit I ⊗ₘ 𝟙 I)) ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
      assocInv I I I ◁ (unitorsAgreeStep₂.hom ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
      assocInv I I I ◁ ((middleTwoUnitor I I).hom ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
      (assocInv I I I ≫ assoc I I I) ◁ (whiskerLeftEquivUnit I lunitUnitI).inv ⊗≫ (assocCounit I I I).hom ⊗≫ 𝟙 _)
  · subst hΦ; bicategory
  -- the unit of `L_I ⊗ U` removed on the first two letters is its counit on the last two (triangle); `Φ` passes it (interchange)
  rw [hTri]
  trans (𝟙 _ ⊗≫ (Φ ▷ (((lunitInv I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I)) ≫ (𝟙 I ⊗ₘ lunitInv I)) ≫
        (assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ◁
          ((whiskerRightEquivCounit (lunitCounit I) I).hom ▷ (𝟙 I ⊗ₘ lunitInv I))) ⊗≫
      assocInv I I I ◁ (unitorsAgreeStep₂.hom ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
      assocInv I I I ◁ ((middleTwoUnitor I I).hom ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
      (assocInv I I I ≫ assoc I I I) ◁ (whiskerLeftEquivUnit I lunitUnitI).inv ⊗≫ (assocCounit I I I).hom ⊗≫ 𝟙 _)
  · bicategory
  rw [← exA]
  -- `θ₂⁻¹ ; θ₂` and `μ⁻¹ ; μ` cancel
  trans (𝟙 _ ⊗≫ (𝟙 I ⊗ₘ lunit I) ◁ ((whiskerRightEquivCounit (lunitCounit I) I).hom ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
      (assocCounit I I I).inv ▷ ((𝟙 I ⊗ₘ lunit I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
      assocInv I I I ◁ ((middleTwoUnitor I I).inv ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
      assocInv I I I ◁ ((unitorsAgreeStep₂.inv ≫ unitorsAgreeStep₂.hom) ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
      assocInv I I I ◁ ((middleTwoUnitor I I).hom ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
      (assocInv I I I ≫ assoc I I I) ◁ (whiskerLeftEquivUnit I lunitUnitI).inv ⊗≫ (assocCounit I I I).hom ⊗≫ 𝟙 _)
  · subst hΦ; bicategory
  rw [Iso.inv_hom_id]
  trans (𝟙 _ ⊗≫ (𝟙 I ⊗ₘ lunit I) ◁ ((whiskerRightEquivCounit (lunitCounit I) I).hom ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
      (assocCounit I I I).inv ▷ ((𝟙 I ⊗ₘ lunit I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
      assocInv I I I ◁ (((middleTwoUnitor I I).inv ≫ (middleTwoUnitor I I).hom) ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
      (assocInv I I I ≫ assoc I I I) ◁ (whiskerLeftEquivUnit I lunitUnitI).inv ⊗≫ (assocCounit I I I).hom ⊗≫ 𝟙 _)
  · bicategory
  rw [Iso.inv_hom_id]
  -- the inverse counit of `a` passes the removal of the unit of `U ⊗ L_I` (interchange) and cancels the counit
  trans (𝟙 _ ⊗≫ (𝟙 I ⊗ₘ lunit I) ◁ ((whiskerRightEquivCounit (lunitCounit I) I).hom ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
      ((assocCounit I I I).inv ▷ ((𝟙 I ⊗ₘ lunit I) ≫ (𝟙 I ⊗ₘ lunitInv I)) ≫
        (assocInv I I I ≫ assoc I I I) ◁ (whiskerLeftEquivUnit I lunitUnitI).inv) ⊗≫ (assocCounit I I I).hom ⊗≫ 𝟙 _)
  · bicategory
  rw [← ex4]
  trans (𝟙 _ ⊗≫ (𝟙 I ⊗ₘ lunit I) ◁ ((whiskerRightEquivCounit (lunitCounit I) I).hom ▷ (𝟙 I ⊗ₘ lunitInv I)) ⊗≫
      (whiskerLeftEquivUnit I lunitUnitI).inv ⊗≫ ((assocCounit I I I).inv ≫ (assocCounit I I I).hom) ⊗≫ 𝟙 _)
  · bicategory
  rw [Iso.inv_hom_id]
  bicategory

end Braided

end Cattrace.BraidedMonoidalBicategory
