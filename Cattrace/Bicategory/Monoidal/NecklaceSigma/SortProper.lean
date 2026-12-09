import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCarry

/-!
# The Σ-commutation library, part 5: the sort proper's relation cells (W4 worker, 2026-10-31)

The κ-squares whose two Σ-sequences differ by a braid relation (`HEX_SQUARES_SPEC.md`: S2.N1, S1.N15, S3.N13 under κ v5; lcgRemA's
`pentLnAStep53/54` under κ v4) are proved by re-sorting one Σ-sequence into the other: a swap is bubbled through the sweeper's steps
by far commutations, one hexagon (the Yang–Baxter relation of the pair with the sweeping event) re-orders the two passes, and a pair
`s ≫ s⁻¹` cancels (`Iso.hom_inv_id`). This module holds the generic relation cells the bubbling needs beyond `NecklaceSigma.Basic`:

* `far_jump`: a 1 → 2-factor cell (the engine's jump `J : E ≅ X ≫ E'`, spelled `J ▷ᵢ S ≪≫ α_`) on the left commutes with any 2-cell on
  the rest — the sweeper's bookkeeping jumps between the swaps (`whisker_exchange`);
* `far_slide`: a 1 → 1 cell (a slide, a crossing pass of one event, spelled `η ▷ᵢ S`) on the left commutes with any 2-cell on the rest;
  for a swap on the left the library's `sigma_far_comm` / `sigma_far_comm_inv` apply as they stand;
* `sigma_hexagon_sink_rest_inv`, `sigma_hexagon_src_rest_inv`: the sink and source hexagons (`sigma_hexagon_sink_rest`,
  `sigma_hexagon_src_rest`) read backwards, every cell inverted — the engine's direction when its carries are `.symm` (W3's S1.N15
  squares: `Ca` = `d.coevDual` at depth 0 passing `C1`, `M`), by `Iso.ext` and `congrArg Iso.inv`;
* `sigma_hexagon_src_under₁/₂`, `sigma_hexagon_sink_under₁/₂`: the source and sink hexagons (`sigma_hexagon_src_rest`,
  `sigma_hexagon_sink_rest`) with every cell one or two strands down (`tlComp₂₂ x₁ (tlComp₂₂ x₂ _)`), the shape of a sweeper
  inserted under the outer sources' strands — `swap_rest_of` of the paste laws lifted by `tlComp_lift_swap` (SrcCarry).

The engine's cells of a hexagon triple differ from these canonical cells by the sweeper's jumps and crossing passes (casts under R0):
the triple's head is `CastConj (canonical chain) (engine block)` on both sides — each cell an EQUAL / EQUAL+JUMP / class-C head of the
κ-square emitter — and the canonical equation; `CastConj.of_both` then gives the block head (`hex_block_head`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Far

variable {C : Type u} [Bicategory.{w, v} C]

/-- **Far commutation with a jump.** A 1 → 2 cell `J : E ≅ X ≫ E'` (a jump creating the crossing `X`), spelled before the rest `S` as
`J.hom ▷ S ≫ (α_ X E' S).hom`, commutes with any 2-cell `θ : S ⟶ S'` on the rest. -/
theorem far_jump {a b c e : C} {E : a ⟶ b} {X : a ⟶ e} {E' : e ⟶ b} (J : E ≅ X ≫ E') {S S' : b ⟶ c} (θ : S ⟶ S') :
    (J.hom ▷ S ≫ (α_ X E' S).hom) ≫ X ◁ (E' ◁ θ) = E ◁ θ ≫ (J.hom ▷ S' ≫ (α_ X E' S').hom) := by
  calc _ = J.hom ▷ S ≫ (X ≫ E') ◁ θ ≫ (α_ X E' S').hom := by bicategory
    _ = E ◁ θ ≫ J.hom ▷ S' ≫ (α_ X E' S').hom := by rw [← whisker_exchange_assoc]
    _ = _ := rfl

/-- **Far commutation with a slide.** A 1 → 1 cell `η : E ⟶ E'` (a slide, an event's crossing pass), spelled `η ▷ S`, commutes with any
2-cell `θ : S ⟶ S'` on the rest (`whisker_exchange`). -/
theorem far_slide {a b c : C} {E E' : a ⟶ b} (η : E ⟶ E') {S S' : b ⟶ c} (θ : S ⟶ S') :
    η ▷ S ≫ E' ◁ θ = E ◁ θ ≫ η ▷ S' :=
  (whisker_exchange η θ).symm

end Far

section Lifted

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The source hexagon (`sigma_hexagon_src_rest`) one strand down: the source `S` inserted under the strand `x`. -/
theorem sigma_hexagon_src_under₁ (x : B) {R R' R'' R₁ z₁ z₂ T : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {E₁ : R ⟶ R'} {E₂ : R' ⟶ R''}
    {E₁' : R ⟶ R₁} {E₂' : R₁ ⟶ R''} (θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂') (rest : x ⊗ (z₁ ⊗ (z₂ ⊗ R'')) ⟶ T) :
    (α_ _ _ _).inv ≫ (tlComp₂₂ x θ).hom ▷ ((𝟙 x ⊗ₘ (lunitInv R'' ≫ (S ⊗ₘ 𝟙 R'') ≫ assoc z₁ z₂ R'')) ≫ rest) ≫ (α_ _ _ _).hom ≫
      (𝟙 x ⊗ₘ E₁') ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x (srcBottomPast S E₂')).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv ≫ (tlComp₂₂ x (srcBottomPast S E₁')).hom ▷ ((𝟙 x ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂'))) ≫ rest) ≫ (α_ _ _ _).hom =
    (𝟙 x ⊗ₘ E₁) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x (srcBottomPast S E₂)).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv ≫ (tlComp₂₂ x (srcBottomPast S E₁)).hom ▷ ((𝟙 x ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂))) ≫ rest) ≫ (α_ _ _ _).hom ≫
      (𝟙 x ⊗ₘ (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R)) ◁
        ((α_ _ _ _).inv ≫ (tlComp₂₂ x (tlComp₂₂ z₁ (tlComp₂₂ z₂ θ))).hom ▷ rest ≫ (α_ _ _ _).hom) :=
  swap_rest_of (tlComp_lift_swap x (srcBottomPast_swap S θ)) rest

/-- The source hexagon two strands down (`x₁ ⊗ (x₂ ⊗ _)`): S3.N13's sweeper `Cc`. -/
theorem sigma_hexagon_src_under₂ (x₁ x₂ : B) {R R' R'' R₁ z₁ z₂ T : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {E₁ : R ⟶ R'} {E₂ : R' ⟶ R''}
    {E₁' : R ⟶ R₁} {E₂' : R₁ ⟶ R''} (θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂') (rest : x₁ ⊗ (x₂ ⊗ (z₁ ⊗ (z₂ ⊗ R''))) ⟶ T) :
    (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ θ)).hom ▷
        ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (lunitInv R'' ≫ (S ⊗ₘ 𝟙 R'') ≫ assoc z₁ z₂ R''))) ≫ rest) ≫ (α_ _ _ _).hom ≫
      (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ E₁')) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (srcBottomPast S E₂'))).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (srcBottomPast S E₁'))).hom ▷
        ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂')))) ≫ rest) ≫ (α_ _ _ _).hom =
    (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ E₁)) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (srcBottomPast S E₂))).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (srcBottomPast S E₁))).hom ▷
        ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂)))) ≫ rest) ≫ (α_ _ _ _).hom ≫
      (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R))) ◁
        ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ z₁ (tlComp₂₂ z₂ θ)))).hom ▷ rest ≫ (α_ _ _ _).hom) :=
  swap_rest_of (tlComp_lift_swap x₁ (tlComp_lift_swap x₂ (srcBottomPast_swap S θ))) rest

/-- The sink hexagon (`sigma_hexagon_sink_rest`) one strand down. -/
theorem sigma_hexagon_sink_under₁ (x : B) {R R' R'' R₁ y₁ y₂ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {E₁ : R ⟶ R'} {E₂ : R' ⟶ R''}
    {E₁' : R ⟶ R₁} {E₂' : R₁ ⟶ R''} (θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂') (rest : x ⊗ R'' ⟶ T) :
    (α_ _ _ _).inv ≫ (tlComp₂₂ x (tlComp₂₂ y₁ (tlComp₂₂ y₂ θ))).hom ▷
        ((𝟙 x ⊗ₘ (assocInv y₁ y₂ R'' ≫ (F ⊗ₘ 𝟙 R'') ≫ lunit R'')) ≫ rest) ≫ (α_ _ _ _).hom ≫
      (𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁'))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x (sinkBottomPast F E₂')).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv ≫ (tlComp₂₂ x (sinkBottomPast F E₁')).hom ▷ ((𝟙 x ⊗ₘ E₂') ≫ rest) ≫ (α_ _ _ _).hom =
    (𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x (sinkBottomPast F E₂)).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv ≫ (tlComp₂₂ x (sinkBottomPast F E₁)).hom ▷ ((𝟙 x ⊗ₘ E₂) ≫ rest) ≫ (α_ _ _ _).hom ≫
      (𝟙 x ⊗ₘ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x θ).hom ▷ rest ≫ (α_ _ _ _).hom) :=
  swap_rest_of (tlComp_lift_swap x (sinkBottomPast_swap F θ)) rest

end Lifted

section Inverted

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The sink hexagon read backwards (the engine's direction: the sink `F` at the front, the pair `E₁ E₂` coming out
of its strands). `θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂'` is the pair's own swap; the left side is the chain
`F ◁ θ⁻¹ ≫ (F past E₁)⁻¹ ≫ (F past E₂)⁻¹`, the right side `(F past E₁')⁻¹ ≫ (F past E₂')⁻¹ ≫ θ⁻¹ two strands down`. -/
theorem sigma_hexagon_sink_rest_inv {R R' R'' R₁ y₁ y₂ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {E₁ : R ⟶ R'} {E₂ : R' ⟶ R''}
    {E₁' : R ⟶ R₁} {E₂' : R₁ ⟶ R''} (θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂') (rest : R'' ⟶ T) :
    (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ◁ ((α_ _ _ _).inv ≫ θ.inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (sinkBottomPast F E₁).inv ▷ (E₂ ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ◁ ((α_ _ _ _).inv ≫ (sinkBottomPast F E₂).inv ▷ rest ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ (sinkBottomPast F E₁').inv ▷ (E₂' ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁')) ◁ ((α_ _ _ _).inv ≫ (sinkBottomPast F E₂').inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ y₁ (tlComp₂₂ y₂ θ)).inv ▷
          ((assocInv y₁ y₂ R'' ≫ (F ⊗ₘ 𝟙 R'') ≫ lunit R'') ≫ rest) ≫ (α_ _ _ _).hom := by
  have h : ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ y₁ (tlComp₂₂ y₂ θ))
        ((assocInv y₁ y₂ R'' ≫ (F ⊗ₘ 𝟙 R'') ≫ lunit R'') ≫ rest) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁'))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F E₂') rest ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F E₁') (E₂' ≫ rest) ≪≫ α_ _ _ _) =
      (whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F E₂) rest ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F E₁) (E₂ ≫ rest) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)
        ((α_ _ _ _).symm ≪≫ whiskerRightIso θ rest ≪≫ α_ _ _ _)) := by
    ext
    simpa only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] using
      sigma_hexagon_sink_rest F θ rest
  have h' := congrArg Iso.inv h
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc] at h'
  exact h'.symm

/-- The source hexagon read backwards (the engine's direction when its carries are `.symm`: the source `S` behind the pair
coming out). `θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂'` is the pair's own swap; the left side is the chain
`S ◁ θ⁻¹ two strands up ≫ (S past E₁)⁻¹ ≫ (S past E₂)⁻¹`, the right side `(S past E₁')⁻¹ ≫ (S past E₂')⁻¹ ≫ θ⁻¹`. -/
theorem sigma_hexagon_src_rest_inv {R R' R'' R₁ z₁ z₂ T : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {E₁ : R ⟶ R'} {E₂ : R' ⟶ R''}
    {E₁' : R ⟶ R₁} {E₂' : R₁ ⟶ R''} (θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂') (rest : z₁ ⊗ (z₂ ⊗ R'') ⟶ T) :
    (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ z₁ (tlComp₂₂ z₂ θ)).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (srcBottomPast S E₁).inv ▷ ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂)) ≫ rest) ≫ (α_ _ _ _).hom ≫
        E₁ ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S E₂).inv ▷ rest ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ (srcBottomPast S E₁').inv ▷ ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂')) ≫ rest) ≫ (α_ _ _ _).hom ≫
        E₁' ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S E₂').inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ θ.inv ▷ ((lunitInv R'' ≫ (S ⊗ₘ 𝟙 R'') ≫ assoc z₁ z₂ R'') ≫ rest) ≫ (α_ _ _ _).hom := by
  have h : ((α_ _ _ _).symm ≪≫ whiskerRightIso θ ((lunitInv R'' ≫ (S ⊗ₘ 𝟙 R'') ≫ assoc z₁ z₂ R'') ≫ rest) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso E₁' ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S E₂') rest ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S E₁') ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂')) ≫ rest) ≪≫ α_ _ _ _) =
      (whiskerLeftIso E₁ ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S E₂) rest ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S E₁) ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂)) ≫ rest) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R)
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ z₁ (tlComp₂₂ z₂ θ)) rest ≪≫ α_ _ _ _)) := by
    ext
    simpa only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] using
      sigma_hexagon_src_rest S θ rest
  have h' := congrArg Iso.inv h
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc] at h'
  exact h'.symm

end Inverted

section Head

variable {B : Type u} [Bicategory.{w, v} B]

/-- **The block head of a hexagon triple.** The two engine blocks (casts interleaved) are each conjugate to a canonical Σ-chain
(`CastConj` built cell by cell by the κ-square emitter's heads), and the canonical chains are equal by the relation lemma: then the blocks
are conjugate. -/
theorem hex_block_head {X Y : B} {s t sA tA sB tB : X ⟶ Y} {W W' : s ⟶ t} {A : sA ⟶ tA} {Bk : sB ⟶ tB}
    (hA : CastConj W A) (hB : CastConj W' Bk) (e : W = W') : CastConj A Bk :=
  (hA.of_W_eq e).of_both hB

end Head

end Cattrace.MonoidalBicategory
