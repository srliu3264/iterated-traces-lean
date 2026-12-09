import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.NecklaceSrcTop

/-!
# The Σ-commutation library, part 4: the engine's swap cells are one `Σ` between bookkeeping

Each landed swap cell of the necklace normalizer (`srcBottomPast`, `sinkBottomPast`, `srcEmptyPast`, `sinkTopEmptyPast`,
`srcTopPast`; `NecklaceMoves`, `NecklaceSinkMoves`, `NecklaceSrcTop`) is defined by a `≪⊗≫`-chain whose one non-structural
factor is a `blockInterchange`. The lemmas below write each cell's `hom` as the explicit composite the chain unfolds to:
the associators of `B`, the unit/associator naturality cells (`lunitInvNaturality`, `runitInvNaturality`, `lunitNat`,
`runitNat`, `assocNat`, `assocInvNat`), the unit constraints (`tensorIdLeft`, `tensorLeftComp`, `rightTwoUnitorAssocInv`,
`lunitIsoRunitUnit`, `Swallowtail.lunitInvIsoRunitInv`, `topInsertUnnest`), and exactly one `(blockInterchange _ _).hom`.
Under R0 every factor but the `blockInterchange` is a cast, so after the cast erasure each cell is `cast ≫ Σ ≫ cast`.
The statements are the simp normal forms (`bicategoricalIsoComp` unfolded, the coherence isos resolved into associators),
so the proofs are the same `simp only`. The box swaps `boxAbove`, `boxBelow` of `NecklaceMoveA` are `blockInterchange`
itself and need no lemma. `srcTopPast` carries its `Σ` inside `srcTopPastCore` under `tlWhisk x` (`srcTopPastCore_hom_eq_sigma`).

The paste forms `srcBottomPast_eq_compNat`, `sinkBottomPast_eq_compNat` (`SlotUnitForms`) and `slotPast_eq_compNat` say
the same for the two bottom carries in the square calculus (`compNat` of three squares).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The simp set that unfolds a `≪⊗≫`-chain of whiskered isos into its `hom` normal form. -/
macro "sigma_unfold" : tactic => `(tactic| simp only [srcBottomPast, sinkBottomPast, srcEmptyPast, sinkTopEmptyPast,
  srcTopPastCore, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
  whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv,
  BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
  BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
  BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso,
  Category.id_comp, Category.comp_id, Category.assoc, id_whiskerRight, whiskerLeft_id, comp_whiskerRight,
  whiskerLeft_comp])

/-- **`srcBottomPast S E` is one `Σ`**: the naturality of `L•` at `E`, `blockInterchange S E` under `L•_R`, then the unit
constraint `tensorIdLeft` and the naturality of `a` at `(U, U, E)`, between associators. -/
theorem srcBottomPast_hom_eq_sigma {R R' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E : R ⟶ R') :
    (srcBottomPast S E).hom =
      (α_ E (lunitInv R') ((S ⊗ₘ 𝟙 R') ≫ assoc z₁ z₂ R')).inv ≫
        (lunitInvNaturality E).hom ▷ ((S ⊗ₘ 𝟙 R') ≫ assoc z₁ z₂ R') ≫
        (α_ (lunitInv R) (𝟙 (unitObj B) ⊗ₘ E) ((S ⊗ₘ 𝟙 R') ≫ assoc z₁ z₂ R')).hom ≫
        lunitInv R ◁ (α_ (𝟙 (unitObj B) ⊗ₘ E) (S ⊗ₘ 𝟙 R') (assoc z₁ z₂ R')).inv ≫
        lunitInv R ◁ (blockInterchange S E).hom ▷ assoc z₁ z₂ R' ≫
        lunitInv R ◁ (α_ (S ⊗ₘ 𝟙 R) (𝟙 (z₁ ⊗ z₂) ⊗ₘ E) (assoc z₁ z₂ R')).hom ≫
        lunitInv R ◁ (S ⊗ₘ 𝟙 R) ◁ (tensorIdLeft z₁ z₂ E).inv ▷ assoc z₁ z₂ R' ≫
        lunitInv R ◁ (S ⊗ₘ 𝟙 R) ◁ (assocNat (𝟙 z₁) (𝟙 z₂) E).hom ≫
        lunitInv R ◁ (α_ (S ⊗ₘ 𝟙 R) (assoc z₁ z₂ R) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E))).inv ≫
        (α_ (lunitInv R) ((S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E))).inv := by
  sigma_unfold

/-- **`sinkBottomPast F E` is one `Σ`**: the naturality of `a•` at `(U, U, E)` and `tensorIdLeft`, `blockInterchange F E` under
`a•`, then the naturality of `L` at `E`, between associators. -/
theorem sinkBottomPast_hom_eq_sigma {R R' y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ R') :
    (sinkBottomPast F E).hom =
      (α_ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) (assocInv y₁ y₂ R') ((F ⊗ₘ 𝟙 R') ≫ lunit R')).inv ≫
        (assocInvNat (𝟙 y₁) (𝟙 y₂) E).hom ▷ ((F ⊗ₘ 𝟙 R') ≫ lunit R') ≫
        (assocInv y₁ y₂ R ◁ (tensorIdLeft y₁ y₂ E).hom) ▷ ((F ⊗ₘ 𝟙 R') ≫ lunit R') ≫
        (α_ (assocInv y₁ y₂ R) (𝟙 (y₁ ⊗ y₂) ⊗ₘ E) ((F ⊗ₘ 𝟙 R') ≫ lunit R')).hom ≫
        assocInv y₁ y₂ R ◁ (α_ (𝟙 (y₁ ⊗ y₂) ⊗ₘ E) (F ⊗ₘ 𝟙 R') (lunit R')).inv ≫
        assocInv y₁ y₂ R ◁ (blockInterchange F E).hom ▷ lunit R' ≫
        assocInv y₁ y₂ R ◁ (α_ (F ⊗ₘ 𝟙 R) (𝟙 (unitObj B) ⊗ₘ E) (lunit R')).hom ≫
        assocInv y₁ y₂ R ◁ (F ⊗ₘ 𝟙 R) ◁ (lunitNat E).hom ≫
        assocInv y₁ y₂ R ◁ (α_ (F ⊗ₘ 𝟙 R) (lunit R) E).inv ≫
        (α_ (assocInv y₁ y₂ R) ((F ⊗ₘ 𝟙 R) ≫ lunit R) E).inv := by
  sigma_unfold

/-- **`srcEmptyPast S S'` is one `Σ`**: the naturality of `L•` at `S`, `blockInterchange S' S` under `L•_I`, then `L•_I ≅ R•_I`,
the naturality of `R•` at `S'` and the un-nesting of the top insertion, between associators. -/
theorem srcEmptyPast_hom_eq_sigma {Z z₁ z₂ : B} (S : unitObj B ⟶ Z) (S' : unitObj B ⟶ z₁ ⊗ z₂) :
    (srcEmptyPast S S').hom =
      (α_ S (lunitInv Z) ((S' ⊗ₘ 𝟙 Z) ≫ assoc z₁ z₂ Z)).inv ≫
        (lunitInvNaturality S).hom ▷ ((S' ⊗ₘ 𝟙 Z) ≫ assoc z₁ z₂ Z) ≫
        (α_ (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ S) ((S' ⊗ₘ 𝟙 Z) ≫ assoc z₁ z₂ Z)).hom ≫
        lunitInv (unitObj B) ◁ (α_ (𝟙 (unitObj B) ⊗ₘ S) (S' ⊗ₘ 𝟙 Z) (assoc z₁ z₂ Z)).inv ≫
        lunitInv (unitObj B) ◁ (blockInterchange S' S).hom ▷ assoc z₁ z₂ Z ≫
        lunitInv (unitObj B) ◁ (α_ (S' ⊗ₘ 𝟙 (unitObj B)) (𝟙 (z₁ ⊗ z₂) ⊗ₘ S) (assoc z₁ z₂ Z)).hom ≫
        (α_ (lunitInv (unitObj B)) (S' ⊗ₘ 𝟙 (unitObj B)) ((𝟙 (z₁ ⊗ z₂) ⊗ₘ S) ≫ assoc z₁ z₂ Z)).inv ≫
        Swallowtail.lunitInvIsoRunitInv.hom ▷ (S' ⊗ₘ 𝟙 (unitObj B)) ▷ ((𝟙 (z₁ ⊗ z₂) ⊗ₘ S) ≫ assoc z₁ z₂ Z) ≫
        (runitInvNaturality S').inv ▷ ((𝟙 (z₁ ⊗ z₂) ⊗ₘ S) ≫ assoc z₁ z₂ Z) ≫
        (α_ S' (runitInv (z₁ ⊗ z₂)) ((𝟙 (z₁ ⊗ z₂) ⊗ₘ S) ≫ assoc z₁ z₂ Z)).hom ≫
        S' ◁ (topInsertUnnest z₁ z₂ S).inv := by
  sigma_unfold

/-- **`sinkTopEmptyPast F E` is one `Σ`**: the tensorator and Stay's `ρ` on the top pair, the naturality of `R` at `F`,
`L_I ≅ R_I`, then the naturality of `a•` at `(U, U, E)`, `blockInterchange F E` under `a•` and the naturality of `L` at
`E`, between associators. -/
theorem sinkTopEmptyPast_hom_eq_sigma {y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ unitObj B) :
    (sinkTopEmptyPast F E).hom =
      (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (runit y₂)).inv ▷ F ≫
        (α_ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) (𝟙 y₁ ⊗ₘ runit y₂) F).hom ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ (rightTwoUnitorAssocInv y₁ y₂).inv ▷ F ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ (α_ (assocInv y₁ y₂ (unitObj B)) (runit (y₁ ⊗ y₂)) F).hom ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ assocInv y₁ y₂ (unitObj B) ◁ (runitNat F).inv ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ assocInv y₁ y₂ (unitObj B) ◁ (F ⊗ₘ 𝟙 (unitObj B)) ◁ lunitIsoRunitUnit.inv ≫
        (α_ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) (assocInv y₁ y₂ (unitObj B)) ((F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B))).inv ≫
        (assocInvNat (𝟙 y₁) (𝟙 y₂) E).hom ▷ ((F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) ≫
        (assocInv y₁ y₂ R ◁ (tensorIdLeft y₁ y₂ E).hom) ▷ ((F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) ≫
        (α_ (assocInv y₁ y₂ R) (𝟙 (y₁ ⊗ y₂) ⊗ₘ E) ((F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B))).hom ≫
        assocInv y₁ y₂ R ◁ (α_ (𝟙 (y₁ ⊗ y₂) ⊗ₘ E) (F ⊗ₘ 𝟙 (unitObj B)) (lunit (unitObj B))).inv ≫
        assocInv y₁ y₂ R ◁ (blockInterchange F E).hom ▷ lunit (unitObj B) ≫
        assocInv y₁ y₂ R ◁ (α_ (F ⊗ₘ 𝟙 R) (𝟙 (unitObj B) ⊗ₘ E) (lunit (unitObj B))).hom ≫
        assocInv y₁ y₂ R ◁ (F ⊗ₘ 𝟙 R) ◁ (lunitNat E).hom ≫
        assocInv y₁ y₂ R ◁ (α_ (F ⊗ₘ 𝟙 R) (lunit R) E).inv ≫
        (α_ (assocInv y₁ y₂ R) ((F ⊗ₘ 𝟙 R) ≫ lunit R) E).inv := by
  sigma_unfold

/-- **`srcTopPastCore F S` is one `Σ`**: the un-nesting of the top insertion, the unit of `a` (`assoc ≫ assocInv ≅ 𝟙`),
`blockInterchange F S` under `R•`, the naturality of `R•` at `F`, `L•_I ≅ R•_I`, the naturality of `L•` at `S` and the
counit of `L` (`lunitInv ≫ lunit ≅ 𝟙`), between associators and unitors of `B`. `srcTopPast F S` is this cell under the
strand `x` (`tlWhisk x (srcTopPastCore F S).symm`) between the tensorators `tensorLeftComp x _ _` and the unit of `R` at `x`
(its definition, `NecklaceSrcTop`). -/
theorem srcTopPastCore_hom_eq_sigma {y₁ y₂ z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    (srcTopPastCore F S).hom =
      (topInsertUnnest y₁ y₂ S).hom ▷ (assocInv y₁ y₂ (z₁ ⊗ z₂) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ lunit (z₁ ⊗ z₂)) ≫
        (α_ (runitInv (y₁ ⊗ y₂)) ((𝟙 (y₁ ⊗ y₂) ⊗ₘ S) ≫ assoc y₁ y₂ (z₁ ⊗ z₂))
          (assocInv y₁ y₂ (z₁ ⊗ z₂) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ lunit (z₁ ⊗ z₂))).hom ≫
        runitInv (y₁ ⊗ y₂) ◁ (α_ (𝟙 (y₁ ⊗ y₂) ⊗ₘ S) (assoc y₁ y₂ (z₁ ⊗ z₂))
          (assocInv y₁ y₂ (z₁ ⊗ z₂) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ lunit (z₁ ⊗ z₂))).hom ≫
        runitInv (y₁ ⊗ y₂) ◁ (𝟙 (y₁ ⊗ y₂) ⊗ₘ S) ◁
          (α_ (assoc y₁ y₂ (z₁ ⊗ z₂)) (assocInv y₁ y₂ (z₁ ⊗ z₂)) ((F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ lunit (z₁ ⊗ z₂))).inv ≫
        (α_ (runitInv (y₁ ⊗ y₂)) (𝟙 (y₁ ⊗ y₂) ⊗ₘ S)
          ((assoc y₁ y₂ (z₁ ⊗ z₂) ≫ assocInv y₁ y₂ (z₁ ⊗ z₂)) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ lunit (z₁ ⊗ z₂))).inv ≫
        (runitInv (y₁ ⊗ y₂) ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ S)) ◁
          (whiskerRightIso
            (show assoc y₁ y₂ (z₁ ⊗ z₂) ≫ assocInv y₁ y₂ (z₁ ⊗ z₂) ≅ 𝟙 ((y₁ ⊗ y₂) ⊗ (z₁ ⊗ z₂)) from
              (Pseudofunctor.AdjEquiv.unitApp (assocEquiv B) (y₁, y₂, z₁ ⊗ z₂)).symm)
            ((F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ lunit (z₁ ⊗ z₂))).hom ≫
        (α_ (runitInv (y₁ ⊗ y₂)) (𝟙 (y₁ ⊗ y₂) ⊗ₘ S)
          (𝟙 ((y₁ ⊗ y₂) ⊗ (z₁ ⊗ z₂)) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ lunit (z₁ ⊗ z₂))).hom ≫
        runitInv (y₁ ⊗ y₂) ◁ (𝟙 (y₁ ⊗ y₂) ⊗ₘ S) ◁ (λ_ ((F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ lunit (z₁ ⊗ z₂))).hom ≫
        runitInv (y₁ ⊗ y₂) ◁ (α_ (𝟙 (y₁ ⊗ y₂) ⊗ₘ S) (F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) (lunit (z₁ ⊗ z₂))).inv ≫
        runitInv (y₁ ⊗ y₂) ◁ (blockInterchange F S).hom ▷ lunit (z₁ ⊗ z₂) ≫
        runitInv (y₁ ⊗ y₂) ◁ (α_ (F ⊗ₘ 𝟙 (unitObj B)) (𝟙 (unitObj B) ⊗ₘ S) (lunit (z₁ ⊗ z₂))).hom ≫
        (α_ (runitInv (y₁ ⊗ y₂)) (F ⊗ₘ 𝟙 (unitObj B)) ((𝟙 (unitObj B) ⊗ₘ S) ≫ lunit (z₁ ⊗ z₂))).inv ≫
        (runitInvNaturality F).inv ▷ ((𝟙 (unitObj B) ⊗ₘ S) ≫ lunit (z₁ ⊗ z₂)) ≫
        (α_ F (runitInv (unitObj B)) ((𝟙 (unitObj B) ⊗ₘ S) ≫ lunit (z₁ ⊗ z₂))).hom ≫
        F ◁ Swallowtail.lunitInvIsoRunitInv.inv ▷ ((𝟙 (unitObj B) ⊗ₘ S) ≫ lunit (z₁ ⊗ z₂)) ≫
        F ◁ (α_ (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ S) (lunit (z₁ ⊗ z₂))).inv ≫
        F ◁ (lunitInvNaturality S).inv ▷ lunit (z₁ ⊗ z₂) ≫
        F ◁ (α_ S (lunitInv (z₁ ⊗ z₂)) (lunit (z₁ ⊗ z₂))).hom ≫
        F ◁ (whiskerLeftIso S
          (show lunitInv (z₁ ⊗ z₂) ≫ lunit (z₁ ⊗ z₂) ≅ 𝟙 (z₁ ⊗ z₂) from
            Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (z₁ ⊗ z₂))).hom ≫
        F ◁ (ρ_ S).hom := by
  sigma_unfold

end Cattrace.MonoidalBicategory
