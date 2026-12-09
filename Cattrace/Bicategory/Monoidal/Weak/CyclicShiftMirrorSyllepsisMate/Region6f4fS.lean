import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillRYangBaxterTransport

/-!
# Region 6f₄f-S of the MIRROR mate identity: BRK-K′ᵐ (`braid_killR_through_yangBaxter_second_eq`) read in the slot `− ⊗ W`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; item (C)ᵐ `reduceMirror₅_eq_red`): the mirror of the ONE
statement of RB's `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4fS` (md5 85be1b6b) that Region6f4f cites, `kybSecond_slot_eq`.
`kybSecondR_slot_eq W X Y Z` is its letterwise mirror at the same argument list (hand BB's `gm.py`): in the slot `− ⊗ W`, the Yang–Baxter move
`tensorRightIso₆₆ (breenFramedIsoMirrorR Z Y X) W` on the last six of the seven slotted letters followed by the nested kill
`whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis Y Z) X) W` equals the inverse Yang–Baxter move
`tensorRightIso₆₆ (breenFramedIsoMirrorR Y Z X).symm W` on the first six followed by `whiskerRightEquivCounit (whiskerLeftEquivCounit X (syllepsis Y Z)) W`
(the cells of `s3ᵐ`, `s5ᵐ` of `cyclicShiftMirrorReduce₅` against those of `cyclicShiftMirrorRedMiddle₅`), as 2-cells from the seven letters to the five.

PROOF, not a transcription: RB proves the lower statement at the level of the tensorator (SU2's FBz kit `map₂_id_prod_*_weak`, the auxiliary
`kybSecondLeft/Right`, `kybSecondSlotFuse₇/₅`); here it is the `.hom` of the landed transport twin
`braid_killR_through_yangBaxter_second_eq_tensorRight W X Y Z` (BrickKillRYangBaxterTransport: BRK-K′ᵐ with every letter under `− ⊗ W`, an equality of
isomorphisms) between two coherence steps — so none of the lower module's kit or auxiliary definitions is needed in the mirror (CS's remark on the
lower side, REMAINING_20261202.md §4: the slot statement is the `.hom` of the transport brick).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **BRK-K′ᵐ in the slot `− ⊗ W`** (the letterwise mirror of RB's `kybSecond_slot_eq W X Y Z`, lower Region6f4fS, at the same arguments): the
Yang–Baxter move on the last six letters then the nested kill of the first two equals the inverse Yang–Baxter move on the first six then the kill of the
last two, as 2-cells from the seven slotted letters to the five. The `.hom` of `braid_killR_through_yangBaxter_second_eq_tensorRight W X Y Z`. -/
theorem kybSecondR_slot_eq (W X Y Z : B) :
    (𝟙 (((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ≫ (assoc Z Y X ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 W) ≫ (assocInv Z X Y ⊗ₘ 𝟙 W) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 W)) ⊗≫
      ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ◁ (tensorRightIso₆₆ (breenFramedIsoMirrorR Z Y X) W).hom ⊗≫
      (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis Y Z) X) W).hom ▷ ((assoc Y Z X ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 W) ≫ (assocInv Y X Z ⊗ₘ 𝟙 W) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫
      𝟙 ((assoc Y Z X ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 W) ≫ (assocInv Y X Z ⊗ₘ 𝟙 W) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) : ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ≫ (assoc Z Y X ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 W) ≫ (assocInv Z X Y ⊗ₘ 𝟙 W) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 W) ⟶
      (assoc Y Z X ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 W) ≫ (assocInv Y X Z ⊗ₘ 𝟙 W) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) =
      𝟙 (((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ≫ (assoc Z Y X ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 W) ≫ (assocInv Z X Y ⊗ₘ 𝟙 W) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 W)) ⊗≫
      (tensorRightIso₆₆ (breenFramedIsoMirrorR Y Z X).symm W).hom ▷ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 W) ⊗≫
      ((assoc Y Z X ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 W) ≫ (assocInv Y X Z ⊗ₘ 𝟙 W) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit X (syllepsis Y Z)) W).hom ⊗≫
      𝟙 ((assoc Y Z X ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 W) ≫ (assocInv Y X Z ⊗ₘ 𝟙 W) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) := by
  have h := congrArg Iso.hom (braid_killR_through_yangBaxter_second_eq_tensorRight W X Y Z)
  calc _ = _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = _ := h
    _ = _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

end BraidedMonoidalBicategory
end Cattrace

