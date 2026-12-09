import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportHexS
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1a

/-!
# The bridge of the weak unit leaves, region (BS-3a): the split chain of (Ξ₁) under `− ⊗ U_Z`, letter by letter

Part module of the family of the weak unit leaves (owner of the bridge: G3 hand KT; this module: G3 hand TT, 2026-12-02; statement and
definition typed by KT, `lean/.sandbox/G3/unit_leaves_KT/scratch/P1Regions.lean` f83b6a10, region T1 of its `FOR TT:`). Nodes
`lem_braiding_naturality_unitor_bridge_weak`, `lem_braiding_naturality_runit_weak`.

`braidNatRunitSplitSlotW X W Z` is the split chain `braidNatRunitSplitW X W` of (Ξ₁) (`Weak/BraidingAtUnitor`) with every letter and
every cell under `− ⊗ U_Z`: one named cell per step (`trComp₁₂ … Z`, `trComp₂₂ … Z`), and the hexagon `hexSVar₁ X I W` opened into
`hexS X I W` under the tensor (`tensorRightIso₃₃`) between the tensored unit and counit of `a` — the form in which the bridge meets
the faces of the solved `shuffle_3_1`. `whiskerNatRight_braidNatRunitSplitW`: `whiskerNatRight (braidNatRunitSplitW X W) (𝟙 Z)`, the
cell that the form `braidNatFstRightForm` of the bridge carries, IS that slot chain.

**Proof.** `whiskerNatRight n (𝟙 Z)` is `trWhisk n Z` between two tensorators (landed `whiskerNatRight_id_eq_trWhisk`). The chain `n`
is written with its associators explicit, the last re-association as the structural isomorphism of six letters; `trWhisk · Z` is pushed
through the composite, the whiskerings and the associators (landed `trWhisk_trans_weak`, `trWhisk_whiskerLeftIso_weak`,
`trWhisk_whiskerRightIso_weak`, `trWhisk_associator_weak`, `trWhisk_symm_weak`), through the re-association (landed
`trWhisk_assoc₆_last`) and through the hexagon (landed `trWhisk_hexSVar₁`, whose letterwise form is `hexS` under the tensor
between `whiskerRightEquivUnit (assocCounit …).symm Z` and `whiskerRightEquivCounit (assocUnit …).symm Z`: the landed
`whiskerRightEquivUnit_symm_eq`, `whiskerRightEquivCounit_symm_eq` turn these into the inverses of the tensored counit and unit). The
tensorators between consecutive steps cancel; what is left is the slot chain up to coherence.

**The class.** The definition is typed under `BraidedMonoidalBicategoryHexStructWeak` (as the split chain); the theorem binds
`BraidedMonoidalBicategoryWeak`, the class of the landed `trWhisk_hexSVar₁` that it cites (the bridge binds the same class).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section Slot

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- `braidNatRunitSplitW X W` under `− ⊗ U_Z`, letter by letter: `μ_{X,W} ⊗ Z`, `(U_X ⊗ u_W⁻¹) ⊗ Z`, `ρ•_{X,W}⁻¹ ⊗ Z`, `R_{b_{X,W}}⁻¹ ⊗ Z`, `ρ_{W,X} ⊗ Z`,
`(S_{X,I,W} ⊗ Z)⁻¹`, `η_a⁻¹ ⊗ Z` at `(X,I,W)`, `ε_a ⊗ Z` at `(W,X,I)`. -/
def braidNatRunitSplitSlotW (X W Z : B) :
    ((runit X ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ≫ (braid X W ⊗ₘ 𝟙 Z) ≅ (braid (X ⊗ unitObj B) W ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ runit X) ⊗ₘ 𝟙 Z) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (trComp₁₂ (middleTwoUnitor X W) Z) (braid X W ⊗ₘ 𝟙 Z) ≪⊗≫
    whiskerLeftIso (assoc X (unitObj B) W ⊗ₘ 𝟙 Z)
      (whiskerRightIso (trComp₁₂ (tlComp₁₂ X (braidUnitUIso W).symm) Z) (braid X W ⊗ₘ 𝟙 Z)) ≪⊗≫
    whiskerLeftIso ((assoc X (unitObj B) W ⊗ₘ 𝟙 Z) ≫ ((𝟙 X ⊗ₘ braid (unitObj B) W) ⊗ₘ 𝟙 Z))
      (whiskerRightIso (trComp₁₂ (rightTwoUnitorAssocInv X W).symm Z) (braid X W ⊗ₘ 𝟙 Z)) ≪⊗≫
    whiskerLeftIso ((assoc X (unitObj B) W ⊗ₘ 𝟙 Z) ≫ ((𝟙 X ⊗ₘ braid (unitObj B) W) ⊗ₘ 𝟙 Z) ≫ (assocInv X W (unitObj B) ⊗ₘ 𝟙 Z))
      (trComp₂₂ (runitNat (braid X W)).symm Z) ≪⊗≫
    whiskerLeftIso ((assoc X (unitObj B) W ⊗ₘ 𝟙 Z) ≫ ((𝟙 X ⊗ₘ braid (unitObj B) W) ⊗ₘ 𝟙 Z) ≫ (assocInv X W (unitObj B) ⊗ₘ 𝟙 Z) ≫
        ((braid X W ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 Z))
      (trComp₁₂ (rightTwoUnitor W X) Z) ≪⊗≫
    whiskerLeftIso (assoc X (unitObj B) W ⊗ₘ 𝟙 Z)
      (whiskerRightIso (tensorRightIso₃₃ (hexS X (unitObj B) W) Z).symm
        ((assoc W X (unitObj B) ⊗ₘ 𝟙 Z) ≫ ((𝟙 W ⊗ₘ runit X) ⊗ₘ 𝟙 Z))) ≪⊗≫
    whiskerRightIso (whiskerRightEquivUnit (assocUnit X (unitObj B) W) Z).symm
      ((braid (X ⊗ unitObj B) W ⊗ₘ 𝟙 Z) ≫ (assocInv W X (unitObj B) ⊗ₘ 𝟙 Z) ≫ (assoc W X (unitObj B) ⊗ₘ 𝟙 Z) ≫
        ((𝟙 W ⊗ₘ runit X) ⊗ₘ 𝟙 Z)) ≪⊗≫
    whiskerLeftIso (braid (X ⊗ unitObj B) W ⊗ₘ 𝟙 Z)
      (whiskerRightIso (whiskerRightEquivCounit (assocCounit W X (unitObj B)) Z) ((𝟙 W ⊗ₘ runit X) ⊗ₘ 𝟙 Z)) ≪⊗≫
    Iso.refl _

end Slot

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- **(BS-3a) The split chain of (Ξ₁) under `− ⊗ U_Z` is its slot chain** (region T1 of the bridge; statement typed by KT):
`whiskerNatRight (braidNatRunitSplitW X W) (𝟙 Z)`, the naturality cell of `b_{−,W} ⊗ U_Z` at `R_X` as the form `braidNatFstRightForm`
of the bridge carries it, is `braidNatRunitSplitSlotW X W Z` — `μ_{X,W} ⊗ U_Z`, `(U_X ⊗ u_W⁻¹) ⊗ U_Z`, `ρ•_{X,W}⁻¹ ⊗ U_Z`,
`R_{b_{X,W}}⁻¹ ⊗ U_Z`, `ρ_{W,X} ⊗ U_Z`, `(S_{X,I,W} ⊗ U_Z)⁻¹`, `η_a⁻¹ ⊗ U_Z`, `ε_a ⊗ U_Z`, each on the letters under the tensor.
No datum; no axiom of the braiding beyond the definition of `hexSVar₁` (functoriality of `− ⊗ U_Z`, coherence). -/
theorem whiskerNatRight_braidNatRunitSplitW (X W Z : B) :
    whiskerNatRight (braidNatRunitSplitW X W) (𝟙 Z) = braidNatRunitSplitSlotW X W Z := by
  have hθ : braidNatRunitSplitW X W =
      whiskerRightIso (middleTwoUnitor X W) (braid X W) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assoc X (unitObj B) W)
          (whiskerRightIso (tlComp₁₂ X (braidUnitUIso W).symm) (braid X W) ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso (𝟙 X ⊗ₘ braid (unitObj B) W)
              (whiskerRightIso (rightTwoUnitorAssocInv X W).symm (braid X W) ≪≫ α_ _ _ _ ≪≫
                whiskerLeftIso (assocInv X W (unitObj B))
                  ((runitNat (braid X W)).symm ≪≫ whiskerLeftIso (braid X W ⊗ₘ 𝟙 (unitObj B)) (rightTwoUnitor W X)))) ≪≫
        (⊗𝟙 : assoc X (unitObj B) W ≫ (𝟙 X ⊗ₘ braid (unitObj B) W) ≫ assocInv X W (unitObj B) ≫
            (braid X W ⊗ₘ 𝟙 (unitObj B)) ≫ assoc W X (unitObj B) ≫ (𝟙 W ⊗ₘ runit X) ≅
          (assoc X (unitObj B) W ≫ (𝟙 X ⊗ₘ braid (unitObj B) W) ≫ assocInv X W (unitObj B) ≫
            (braid X W ⊗ₘ 𝟙 (unitObj B)) ≫ assoc W X (unitObj B)) ≫ (𝟙 W ⊗ₘ runit X)) ≪≫
        whiskerRightIso (hexSVar₁ X (unitObj B) W).symm (𝟙 W ⊗ₘ runit X) := by
    unfold braidNatRunitSplitW
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  -- cancellation of a tensorator pair under two and three whiskerings
  have c2 : ∀ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {x y : c ⟶ d} (η : x ≅ y) {z : a ⟶ d} (h : f ≫ g ≫ x ⟶ z),
      f ◁ g ◁ η.hom ≫ f ◁ g ◁ η.inv ≫ h = h := by
    intro a b c d f g x y η z h
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id, Category.id_comp]
  have c3 : ∀ {a b c d e : B} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) {x y : d ⟶ e} (η : x ≅ y) {z : a ⟶ e}
      (h : f ≫ g ≫ k ≫ x ⟶ z), f ◁ g ◁ k ◁ η.hom ≫ f ◁ g ◁ k ◁ η.inv ≫ h = h := by
    intro a b c d e f g k x y η z h
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id,
      whiskerLeft_id, Category.id_comp]
  rw [whiskerNatRight_id_eq_trWhisk, hθ]
  simp only [trWhisk_trans_weak, trWhisk_whiskerLeftIso_weak, trWhisk_whiskerRightIso_weak, trWhisk_symm_weak, trWhisk_associator_weak]
  rw [trWhisk_assoc₆_last, trWhisk_hexSVar₁ Z W (unitObj B) X]
  unfold braidNatRunitSplitSlotW
  rw [whiskerRightEquivUnit_symm_eq (assocCounit W X (unitObj B)) Z, whiskerRightEquivCounit_symm_eq (assocUnit X (unitObj B) W) Z]
  ext
  simp only [trComp₁₂, trComp₂₂, varSrcLast, varSrcFirst, tensorRightComp₆, tensorRightComp₃, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id,
    Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc, c2, c3]
  bicategory

end Cattrace.BraidedMonoidalBicategory
