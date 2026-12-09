import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoveSinkSrc.TopSinkPast
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLTools

/-!
# The conjugation ladder of `rcR_conjPentRnA`: the generic shapes of the slot-touching squares

SCOPE_CONJ.md §2–3 (G1 hand CR, 2026-10-31). The closed route `pentRnA` carries the slot `Z = C*_7 ⊙ C_1` past eight events as a block
(`slotTopSinkPast`, `slotPast` ×7); the replay carries the sink `C*_7` past all eight and then the source `C_1` past all eight. The rung cast at
a closed word of this segment is the slot's opening (`slotSinkSrc`) followed by a chain carrying the source back to its place; the pass square of
each slot move is then the landed slot-move lemma (`slotPast_sinkSrc`, `slotTopSinkPast_sinkSrc`) in its three-factor whiskered form, a
cancellation of the chain's head against the source's move, and one `xlc_passBefore` (the sink's move commutes with the rest of the chain).
Every statement is generic in the pair, the sink, the source, the passing event and the rest.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

omit [SymmetricMonoidalBicategory B] in
/-- A move and its inverse, both in the three-factor form `(α_).symm ≪≫ wr e R ≪≫ α_`, cancel. -/
theorem rcR_conjPentRnA_coreCancel {o₀ o₁ o₁' o₂ o₃ : B} {a : o₀ ⟶ o₁} {b : o₁ ⟶ o₂} {a' : o₀ ⟶ o₁'} {b' : o₁' ⟶ o₂}
    (e : a ≫ b ≅ a' ≫ b') (R : o₂ ⟶ o₃) :
    ((α_ a b R).symm ≪≫ whiskerRightIso e R ≪≫ α_ a' b' R) ≪≫
        ((α_ a' b' R).symm ≪≫ whiskerRightIso e.symm R ≪≫ α_ a b R) = Iso.refl _ := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Iso.hom_inv_id_assoc,
    hom_inv_whiskerRight_assoc, Iso.inv_hom_id]

/-- `slotPast_sinkSrc` in the three-factor whiskered form: the slot `F ⊙ S` carried past the event `G` (under the pair's strands) and then
opened equals the slot opened first, then the sink carried past `G`, then the source carried past `G`. -/
theorem rcR_conjPentRnA_slotPassOpen {y₁ y₂ R R' o : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ y₁ ⊗ y₂) (G : R ⟶ R')
    (t : y₁ ⊗ (y₂ ⊗ R') ⟶ o) :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (slotPast (F ≫ S) G) t ≪≫ α_ _ _ _) ≪≫
        (whiskerRightIso (slotSinkSrc F S R) ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) ≫ t) ≪≫ α_ _ _ _) =
      whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) (whiskerRightIso (slotSinkSrc F S R') t ≪≫ α_ _ _ _) ≪≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F G) ((lunitInv R' ≫ (S ⊗ₘ 𝟙 R') ≫ assoc y₁ y₂ R') ≫ t) ≪≫
          α_ _ _ _) ≪≫
        whiskerLeftIso (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S G) t ≪≫ α_ _ _ _) := by
  have h := congrArg Iso.hom (slotPast_sinkSrc F S G)
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, h]
  simp only [comp_whiskerRight, Category.assoc]
  bicategory

/-- **The pass square of a slot move `slotPast (F ⊙ S) G`** against the rung casts: the rung after the move is the slot's opening followed by
the chain `C ≪≫ G ◁ η` carrying the source back (its head `C` the inverse of the source's move past `G`); the rung before is the opening
followed by `η`. The square is `slotPast_sinkSrc` (`rcR_conjPentRnA_slotPassOpen`), the cancellation of the source's move against the chain's
head, and `xlc_passBefore` (the sink's move commutes with `η`). -/
theorem rcR_conjPentRnA_slotPassSq {y₁ y₂ R R' o : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ y₁ ⊗ y₂) (G : R ⟶ R')
    (t : y₁ ⊗ (y₂ ⊗ R') ⟶ o) {t' : R' ⟶ o} (η : (lunitInv R' ≫ (S ⊗ₘ 𝟙 R') ≫ assoc y₁ y₂ R') ≫ t ≅ t') :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (slotPast (F ≫ S) G) t ≪≫ α_ _ _ _) ≪≫
        (whiskerRightIso (slotSinkSrc F S R) ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) ≫ t) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)
            (((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S G).symm t ≪≫ α_ _ _ _) ≪≫ whiskerLeftIso G η)) =
      whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G))
          (whiskerRightIso (slotSinkSrc F S R') t ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso (assocInv y₁ y₂ R' ≫ (F ⊗ₘ 𝟙 R') ≫ lunit R') η) ≪≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F G) t' ≪≫ α_ _ _ _) := by
  have hA := congrArg Iso.hom (rcR_conjPentRnA_slotPassOpen F S G t)
  have hP := congrArg Iso.hom (xlc_passBefore (sinkBottomPast F G) η)
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, Category.assoc] at hA hP
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% hA]
  simp only [whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv_whiskerRight_assoc]
  rw [hP]

/-- `slotTopSinkPast_sinkSrc` in the three-factor whiskered form: the bare slot `F ⊙ S` carried before the top-pair sink `F'` and then opened
with the rest `W` equals the sink `F` carried before `F'` (`sinkTopEmptyPast`), then the source `S` carried before `F'` (`sinkSrcSwapAbove`). -/
theorem rcR_conjPentRnA_slotTopSinkOpen {y₁ y₂ W o : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ y₁ ⊗ y₂) (F' : W ⟶ unitObj B)
    (t : y₁ ⊗ y₂ ⟶ o) :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (slotTopSinkPast (F ≫ S) F') t ≪≫ α_ _ _ _) ≪≫
        (whiskerRightIso (slotSinkSrc F S W) ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ F') ≫ runit y₂)) ≫ t) ≪≫ α_ _ _ _) =
      whiskerLeftIso (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ F') ≫ runit y₂)) (α_ F S t) ≪≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkTopEmptyPast F F') (S ≫ t) ≪≫ α_ _ _ _) ≪≫
        whiskerLeftIso (assocInv y₁ y₂ W ≫ (F ⊗ₘ 𝟙 W) ≫ lunit W)
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkSrcSwapAbove F' S) t ≪≫ α_ _ _ _) := by
  have h := congrArg Iso.hom (slotTopSinkPast_sinkSrc F S F')
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp,
    Category.comp_id] at h
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, h]
  simp only [comp_whiskerRight, Category.assoc]
  bicategory

/-- **The pass square of the first slot move `slotTopSinkPast (F ⊙ S) F'`** against the rung casts: the rung after is the slot's opening
followed by the inverse of `sinkSrcSwapAbove` (the chain's only cell), the rung before is the bare re-association `α_ F S t`. -/
theorem rcR_conjPentRnA_slotTopSinkSq {y₁ y₂ W o : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ y₁ ⊗ y₂) (F' : W ⟶ unitObj B)
    (t : y₁ ⊗ y₂ ⟶ o) :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (slotTopSinkPast (F ≫ S) F') t ≪≫ α_ _ _ _) ≪≫
        (whiskerRightIso (slotSinkSrc F S W) ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ F') ≫ runit y₂)) ≫ t) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (assocInv y₁ y₂ W ≫ (F ⊗ₘ 𝟙 W) ≫ lunit W)
            ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkSrcSwapAbove F' S).symm t ≪≫ α_ _ _ _)) =
      whiskerLeftIso (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ F') ≫ runit y₂)) (α_ F S t) ≪≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkTopEmptyPast F F') (S ≫ t) ≪≫ α_ _ _ _) := by
  have hA := congrArg Iso.hom (rcR_conjPentRnA_slotTopSinkOpen F S F' t)
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, Category.assoc] at hA
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% hA]
  simp only [whiskerLeft_hom_inv_assoc, whiskerLeft_hom_inv_whiskerRight_assoc, whiskerLeft_inv_hom, Category.comp_id]

omit [SymmetricMonoidalBicategory B] in
/-- The chain carrying the source back and the replayed source moves cancel rung by rung: `(C ≪≫ g ◁ η) ≪≫ (g ◁ K ≪≫ C') = 𝟙` when
`C ≪≫ C' = 𝟙` and `η ≪≫ K = 𝟙`. -/
theorem rcR_conjPentRnA_chainCancel {a b c : B} (g : a ⟶ b) {p : a ⟶ c} {r s : b ⟶ c} (C : p ≅ g ≫ r) (η : r ≅ s) (K : s ≅ r)
    (C' : g ≫ r ≅ p) (hC : C ≪≫ C' = Iso.refl p) (hη : η ≪≫ K = Iso.refl r) :
    (C ≪≫ whiskerLeftIso g η) ≪≫ (whiskerLeftIso g K ≪≫ C') = Iso.refl p := by
  have h1 := congrArg Iso.hom hη
  have h2 := congrArg Iso.hom hC
  simp only [Iso.trans_hom, Iso.refl_hom] at h1 h2
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.refl_hom, Category.assoc]
  rw [← whiskerLeft_comp_assoc, h1, whiskerLeft_id, Category.id_comp, h2]

end TwoDualizableData

end Cattrace
