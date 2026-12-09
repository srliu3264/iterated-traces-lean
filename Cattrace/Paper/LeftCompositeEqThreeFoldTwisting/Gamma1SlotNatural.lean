import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.SlotMaps
import Cattrace.Paper.ThreeFoldTwistingGamma1Slot.Nat

/-!
# `lem_slot_family_gamma1_natural`: the slot family `ρ_Z` of `γ₁` is natural in the slot

The naturality square of the natural isomorphism `gamma1SlotNat : twistC1SlotF d M N P ≅ twistBSlotF d M N P` of the γ₁ naturality set
(`Cattrace.Paper.ThreeFoldTwistingGamma1Slot.Nat`), read through `gamma1SlotNat_app` and the frame maps `twistC1SlotMap`, `twistBSlotMap`
of `SlotMaps` (definitional). A part of the set of `lem_left_composite_eq_3_fold_twisting`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **`lem_slot_family_gamma1_natural`**: the pair-form slot family `ρ_Z = gamma1Slot Z` of `γ₁` is natural in the slot:
`C1^π ; ρ_{Z'} = ρ_Z ; B^π` for every 2-cell `π : Z ⟶ Z'` of `B(A ⊗ A*, A ⊗ A*)`. Proof. `gamma1Slot Z = g1sA ; Ξ^Z ; g1sB⁻¹` is a
composite of generated steps, each a brick whiskered into the word: a brick on blocks disjoint from the slot (the interchanges of
sources, sinks and boxes, the jumps, the hexagon merges and splits, the sink slides and `sink_across` moves, the transports on
bundles not containing the pair) is natural in `Z` by the interchange law (`whisker_exchange`); a brick acting on the slot
(`slotPast`, `slotTopInsert`, `slotAcrossCrossW`, `slotConj`, `slotConjCancel`, `slotBoxSinkFuse`, the transport of the pair through
a crossing) is a composite of pseudonaturality cells of `a`, `a•`, `R•`, `b` at `Z` and of constraint cells of `⊗` at `Z`, natural in
2-cells of `Z` (`StrongTrans.naturality_naturality`, `braidNat_natural`, the tensorator's naturality); the comparison cell `Ξ^Z` acts on
the braid words, which do not contain `Z`. Composing gives the claim (in Lean, the NatIso emission of the generated steps, as for
`pentLPsi_natural`). -/
theorem gamma1Slot_natural {Z Z' : A ⊗ d.dual ⟶ A ⊗ d.dual} (π : Z ⟶ Z') :
    twistC1SlotMap d M N P π ≫ (gamma1Slot d M N P Z').hom =
      (gamma1Slot d M N P Z).hom ≫ twistBSlotMap d M N P π := by
  have h := (gamma1SlotNat d M N P).hom.naturality π
  simp only [← Iso.app_hom, gamma1SlotNat_app] at h
  exact h

end TwoDualizableData

end Cattrace
