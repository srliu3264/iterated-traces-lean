import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlide

/-!
# The Σ-commutation library: a sink and a strand crossing each other, as 1-cell identities
(NecklaceSigma.SinkPastStrand)

(G1 hand, for the κ-square heads of lcgRemA's Ed-bundle squares `pentLnAStep61/62`, `lcj1CStep62/63`, where the sink's pair and a
strand cross before the sink.) Four identities of the engine's letters, all instances of QS.2 (the braiding natural at identities) at a
sink `f : X ⟶ I` with the unit braiding, the associators and the unitors casts:

* `sink_past_strand_rest`: a strand `q` over the sink's source `X`, then the sink with the rest `q ⊗ R`, is the sink under `q`.
* `strand_over_sinkLetter`: the same with the engine's letters — the strand over the pair `(y₁, y₂)` (the crossing letter of a strand
  over a pair, rest `R`), then the sink letter `a^• ⊙ (F ⊗ U) ⊙ L`, is the sink letter under the strand.
* `slideBlock_sinkLetter`: the mirror — the pair over the strand (`slideBlock`), then the sink letter under the strand, is the sink
  letter with the strand in its rest (the rest form of `sinkLetter_eq_slide`).
* `strand_over_pair_slideBlock`: the strand over the pair, then the pair over the strand (`slideBlock`), is the identity
  (`braid_braid_eq_id`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

open Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- A strand `q` over a sink's source `X`, then the sink `f : X ⟶ I` with the rest `q ⊗ R`, is the sink under `q` (QS.2 at the sink,
`braid_natural_id_fst`; the unit braiding, the associators and the unitors casts). -/
theorem sink_past_strand_rest (q X R : B) (f : X ⟶ unitObj B) :
    (braid q X ⊗ₘ 𝟙 R) ≫ assoc X q R ≫ (f ⊗ₘ 𝟙 (q ⊗ R)) ≫ lunit (q ⊗ R) =
      assoc q X R ≫ (𝟙 q ⊗ₘ ((f ⊗ₘ 𝟙 R) ≫ lunit R)) := by
  have hn := braid_natural_id_fst (X := q) f
  rw [braid_unit_snd] at hn
  have hw := congrArg (fun g => g ⊗ₘ 𝟙 R) hn
  simp only [comp_tensorHom_id, tensorHom_id_id_assoc, id_tensorHom_id_assoc, eqToHom_tensorHom_id, Category.assoc,
    eqToHom_trans] at hw
  simp only [assoc_eqToHom, lunit_eqToHom, id_tensorHom_comp, id_tensorHom_eqToHom]
  rw [← eqToHom_trans (tensorObj_assoc (unitObj B) q R).symm
    (by simp only [unit_tensorObj] : (unitObj B ⊗ q) ⊗ R = q ⊗ R)]
  rw [reassoc_of% hw.symm]
  simp only [eqToHom_trans]

/-- The strand `q` over the sink's pair `(y₁, y₂)` (the engine's crossing letter, rest `R`), then the sink letter with the rest
`q ⊗ R`, is the sink letter under `q`. -/
theorem strand_over_sinkLetter {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (q R : B) :
    (𝟙 q ⊗ₘ assocInv y₁ y₂ R) ≫ assocInv q (y₁ ⊗ y₂) R ≫ (braid q (y₁ ⊗ y₂) ⊗ₘ 𝟙 R) ≫ assoc (y₁ ⊗ y₂) q R ≫
        assoc y₁ y₂ (q ⊗ R) ≫ assocInv y₁ y₂ (q ⊗ R) ≫ (F ⊗ₘ 𝟙 (q ⊗ R)) ≫ lunit (q ⊗ R) =
      𝟙 q ⊗ₘ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) := by
  rw [reassoc_of% (assoc_comp_assocInv y₁ y₂ (q ⊗ R)), sink_past_strand_rest,
    reassoc_of% (assocInv_comp_assoc q (y₁ ⊗ y₂) R), ← id_tensorHom_comp]

/-- The sink's pair over the strand `q` (`slideBlock`, rest `R`), then the sink letter under `q`, is the sink letter with the rest
`q ⊗ R` (QS.2 at the sink, `braid_natural_id_snd`; the rest form of `sinkLetter_eq_slide`). -/
theorem slideBlock_sinkLetter {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (q R : B) :
    slideBlock y₁ y₂ q R ≫ (𝟙 q ⊗ₘ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)) =
      assocInv y₁ y₂ (q ⊗ R) ≫ (F ⊗ₘ 𝟙 (q ⊗ R)) ≫ lunit (q ⊗ R) := by
  have hn := braid_natural_id_snd (Y := q) F
  rw [braid_unit_fst] at hn
  have hw := congrArg (fun g => g ⊗ₘ 𝟙 R) hn
  simp only [comp_tensorHom_id, tensorHom_id_id_assoc, id_tensorHom_id_assoc, eqToHom_tensorHom_id, Category.assoc,
    eqToHom_trans] at hw
  simp only [slideBlock, assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, id_tensorHom_comp, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [← eqToHom_trans (tensorObj_assoc q (unitObj B) R).symm
    (by simp only [tensorObj_unit] : (q ⊗ unitObj B) ⊗ R = q ⊗ R)]
  rw [← reassoc_of% hw]
  simp only [eqToHom_trans, eqToHom_trans_assoc]

/-- The strand `q` over the sink's pair `(y₁, y₂)`, then the pair over the strand (`slideBlock`): the identity (`braid_braid_eq_id`,
the associators casts). -/
theorem strand_over_pair_slideBlock (y₁ y₂ q R : B) :
    ((𝟙 q ⊗ₘ assocInv y₁ y₂ R) ≫ assocInv q (y₁ ⊗ y₂) R ≫ (braid q (y₁ ⊗ y₂) ⊗ₘ 𝟙 R) ≫ assoc (y₁ ⊗ y₂) q R ≫
        assoc y₁ y₂ (q ⊗ R)) ≫ slideBlock y₁ y₂ q R = 𝟙 _ := by
  simp only [slideBlock, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (braid q (y₁ ⊗ y₂) ⊗ₘ 𝟙 R), ← comp_tensorHom_id, braid_braid_eq_id, id_tensorHom_id,
    Category.id_comp, eqToHom_trans, eqToHom_refl]


/-! ## §2 The top sink after a strand crosses over the pair (hand E, F1 C1q's KIND-DIFF heads `Σ(Ca, Ed)`, `Σ(Ed, C7)`) -/

/-- A strand `Z` crossing over the sink's pair `(y₁, y₂)` (the engine's letter `b_{Z,(y₁ y₂)} ⊙ a`), then the bottom sink of the pair
under `Z`, is the top sink `(U_Z ⊗ F) ⊙ R_Z` (QS.2 `braid_natural_id_fst` at the sink, the unit braiding and the unitors casts). -/
theorem sink_top_of_slide (Z : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    ((braid Z (y₁ ⊗ y₂)) ≫ (assoc y₁ y₂ Z)) ≫ (assocInv y₁ y₂ Z ≫ (F ⊗ₘ 𝟙 Z) ≫ lunit Z) = (𝟙 Z ⊗ₘ F) ≫ runit Z := by
  rw [Category.assoc, ← Category.assoc (assoc y₁ y₂ Z), assoc_comp_assocInv, Category.id_comp, ← Category.assoc,
    ← braid_natural_id_fst, Category.assoc, braid_unit_snd, lunit_eqToHom, runit_eqToHom, eqToHom_trans]


/-- The sink's pair `(y₁, y₂)` jumping under the two strands `z₁ z₂` (the engine's crossing letter of a pair past a two-strand bundle,
rest `T`), then the sink letter under the two strands, is the sink letter with `z₁ ⊗ (z₂ ⊗ T)` as its rest (QS.2 at the sink,
`braid_natural_id_snd` with the bundle; the unit braiding, the associators and the unitors casts). -/
theorem sink_jump_under_two (z₁ z₂ T : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    (((((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (assocInv z₁ z₂ T))) ≫ (assocInv y₁ y₂ ((z₁ ⊗ z₂) ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) (z₁ ⊗ z₂) T)) ≫
          ((braid (y₁ ⊗ y₂) (z₁ ⊗ z₂)) ⊗ₘ 𝟙 T)) ≫
        ((assoc (z₁ ⊗ z₂) (y₁ ⊗ y₂) T) ≫ ((assoc z₁ z₂ ((y₁ ⊗ y₂) ⊗ T)) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (assoc y₁ y₂ T)))))) ≫
      (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) =
    assocInv y₁ y₂ (z₁ ⊗ (z₂ ⊗ T)) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ (z₂ ⊗ T))) ≫ lunit (z₁ ⊗ (z₂ ⊗ T)) := by
  have hn := braid_natural_id_snd (Y := z₁ ⊗ z₂) F
  rw [braid_unit_fst] at hn
  have hw := congrArg (fun g => g ⊗ₘ 𝟙 T) hn
  simp only [comp_tensorHom_id, tensorHom_id_id_assoc, id_tensorHom_id_assoc, eqToHom_tensorHom_id, Category.assoc,
    eqToHom_trans] at hw
  have e₁ : 𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (F ⊗ₘ 𝟙 T)) = eqToHom (by simp only [tensorObj_assoc]) ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫
      eqToHom (by simp only [tensorObj_assoc]) := by
    rw [← id_tensorHom_id z₁ z₂, tensorHom_assoc]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
  simp only [assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, id_tensorHom_comp, id_tensorHom_eqToHom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans]
  rw [e₁]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rw [← eqToHom_trans (tensorObj_assoc (z₁ ⊗ z₂) (unitObj B) T).symm
    (by simp only [tensorObj_unit, tensorObj_assoc] : ((z₁ ⊗ z₂) ⊗ unitObj B) ⊗ T = z₁ ⊗ (z₂ ⊗ T))]
  rw [← reassoc_of% hw]
  have hF : ∀ {Y Y' : B} (h : Y = Y'), F ⊗ₘ 𝟙 Y =
      eqToHom (congrArg ((y₁ ⊗ y₂) ⊗ ·) h) ≫ (F ⊗ₘ 𝟙 Y') ≫ eqToHom (congrArg (unitObj B ⊗ ·) h).symm := by
    intro Y Y' h; subst h; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [hF (tensorObj_assoc z₁ z₂ T)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end Cattrace.MonoidalBicategory
