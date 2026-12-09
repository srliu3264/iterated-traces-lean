import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidSlide
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTop
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidTransport
import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIc
import Cattrace.Bicategory.Monoidal.Gray.SwallowtailLeftSide
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarTopSink

/-!
# The Σ-commutation library, part 10: the depth cores of the braid-separated heads (`NecklaceSigma.DepthCores`)

(G1 hand G, 2026-10-31; the d-free cores of the κ pipeline's DEPTH heads, first used on the J1 segments S17 and S5.) A braid-separated
head compares the same swap of the same two events on the two sides of a crossing letter: a bundle of strands moved past another on one word
only. The generic cores here are instances of BraidSlide's `star_core_g` / `star_top` and of SinkSlideTop's `slideOverTop_core`, stated in the
engine's own spellings so that a head is the core plus whisker bookkeeping.

* §1 The engine's crossing letters. The engine crosses a pair `(y₁, y₂)` past two strands `s, a` (rest `R`) as TWO letters — past `s` carrying
  `a ⊗ R`, then under `s` past `a` carrying `R`; `pairCross` is the one-letter spelling (QS.1 `braid_hex`: `pairCross_two_letters`, with the
  nested variants). With nothing above the bundle the second letter is the bare `topBlock` (`topCross`, `topCross_two_letters`). `pairCross` as
  a coherence `Word` (`pairCrossWord`): its interchanger with any letter is a cast (QS.3, `isCast_blockInterchange_pairCross`), and a box on the
  first strand of the pair slides along it (QS.2, `box_slide_pairCross`).
* §2 Splice glue: the engine's `α⁻¹ ≫ T ▷ rest ≫ α` with the crossing letter before the atom on one side and after it on the other
  (`splice_cross`), or after it on one side only (`splice_after`).
* §3 A sink pair sliding over the bundle `(s, Z)` whose strand `Z` carries the box: `slideOverTop_core` against the engine's atom
  `tlComp₂₂ s (topBoxPastSink F E)` ((D-ii) on the inverses: `heq_tlComp₂₂_topBoxPastSink`, `sinkOverBundle_core`).
* §4 A box `N` on the strand `y` of the bundle `(t, y)` crossing the strand `s` with the top pair `(y₁, y₂)` above: `star_core_g` with the
  `topBoxPastSink` rows and `braidSlide_rows_of_partner` (`boxPastStrand_core`).
* §5 A box `M` on the first strand of the pair `(y, y₂)` that jumps past two strands `(s, a)`, with a unit-born top insertion as partner:
  `star_top` with `pairCross` as the crossing (`boxPastTwoStrands_core`).
* §6 The sink pair changing depth across a crossing (hand E, F1 C1q's `Gamma1S4Step26/31/43`): the pair jumping under a strand with the
  partner absorbing it (`sink_under_strand`, the engine's plain orientation) and the pair coming to the bottom past two strands
  (`star_top_sink_two`, StarTopSink's `star_top_sink` for a two-strand bundle); §1 also has the first-argument hexagon `braid_hex_fst`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-! ## §1 The engine's crossing letters -/

/-- (QS.1) The braid of `X` past `Y ⊗ Z` as the two braids past `Y` and past `Z`, between the casts (`hexR_src_eq_tgt` solved for `b_{X,Y⊗Z}`). -/
theorem braid_hex (X Y Z : B) :
    braid X (Y ⊗ Z) = eqToHom (tensorObj_assoc X Y Z).symm ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ eqToHom (tensorObj_assoc Y X Z) ≫
      (𝟙 Y ⊗ₘ braid X Z) ≫ eqToHom (tensorObj_assoc Y Z X).symm := by
  have h := hexR_src_eq_tgt X Y Z
  simp only [hexRSrc, hexRTgt, assoc_eqToHom] at h
  rw [eqToHom_comp_iff, comp_eqToHom_iff] at h
  rw [h]; simp only [Category.assoc]

/-- (QS.1) The braid of `X ⊗ Y` past `Z` as the braids of `Y` and of `X` past `Z`, between the casts (`hexS_src_eq_tgt` solved for `b_{X⊗Y,Z}`): the first-argument hexagon in cast form. -/
theorem braid_hex_fst (X Y Z : B) :
    braid (X ⊗ Y) Z = eqToHom (tensorObj_assoc X Y Z) ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ eqToHom (tensorObj_assoc X Z Y).symm ≫
      (braid X Z ⊗ₘ 𝟙 Y) ≫ eqToHom (tensorObj_assoc Z X Y) := by
  have h := hexS_src_eq_tgt X Y Z
  simp only [hexSSrc, hexSTgt, assocInv_eqToHom] at h
  rw [eqToHom_comp_iff, comp_eqToHom_iff] at h
  rw [h]; simp only [Category.assoc]

/-- The crossing of the pair `(y₁, y₂)` past the two strands `s, a` with the rest `R` above, in one letter (right-nested; the
spelling of S29's `j29n7_kD`). -/
abbrev pairCross (s a y₁ y₂ R : B) : y₁ ⊗ (y₂ ⊗ (s ⊗ (a ⊗ R))) ⟶ s ⊗ (a ⊗ (y₁ ⊗ (y₂ ⊗ R))) :=
  assocInv y₁ y₂ (s ⊗ (a ⊗ R)) ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ assocInv s a R) ≫ assocInv (y₁ ⊗ y₂) (s ⊗ a) R ≫
    (braid (y₁ ⊗ y₂) (s ⊗ a) ⊗ₘ 𝟙 R) ≫ assoc (s ⊗ a) (y₁ ⊗ y₂) R ≫ (𝟙 (s ⊗ a) ⊗ₘ assoc y₁ y₂ R) ≫ assoc s a (y₁ ⊗ (y₂ ⊗ R))

/-- The engine's two crossing letters of the pair `(y₁, y₂)` past the strands `s, a` with the rest `R` — past `s` carrying `a ⊗ R`, then
under `s` past `a` carrying `R` — are the one-letter crossing `pairCross` (the hexagon, the casts). -/
theorem pairCross_two_letters (s a y₁ y₂ R : B) :
    ((((assocInv y₁ y₂ (s ⊗ (a ⊗ R))) ≫ (assocInv (y₁ ⊗ y₂) s (a ⊗ R))) ≫ ((braid (y₁ ⊗ y₂) s) ⊗ₘ 𝟙 (a ⊗ R))) ≫
        ((assoc s (y₁ ⊗ y₂) (a ⊗ R)) ≫ (𝟙 s ⊗ₘ (assoc y₁ y₂ (a ⊗ R))))) ≫
      (𝟙 s ⊗ₘ ((((assocInv y₁ y₂ (a ⊗ R)) ≫ (assocInv (y₁ ⊗ y₂) a R)) ≫ ((braid (y₁ ⊗ y₂) a) ⊗ₘ 𝟙 R)) ≫
        ((assoc a (y₁ ⊗ y₂) R) ≫ (𝟙 a ⊗ₘ (assoc y₁ y₂ R))))) =
    pairCross s a y₁ y₂ R := by
  simp only [pairCross, braid_hex (y₁ ⊗ y₂) s a, assoc_eqToHom, assocInv_eqToHom, comp_tensorHom_id, id_tensorHom_comp,
    tensorHom_id_id_assoc, id_tensorHom_id_assoc, eqToHom_tensorHom_id, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]

/-- The two crossing letters under one strand `q`. -/
theorem pairCross_two_letters_nest₁ (q s a y₁ y₂ R : B) :
    (𝟙 q ⊗ₘ ((((assocInv y₁ y₂ (s ⊗ (a ⊗ R))) ≫ (assocInv (y₁ ⊗ y₂) s (a ⊗ R))) ≫ ((braid (y₁ ⊗ y₂) s) ⊗ₘ 𝟙 (a ⊗ R))) ≫
        ((assoc s (y₁ ⊗ y₂) (a ⊗ R)) ≫ (𝟙 s ⊗ₘ (assoc y₁ y₂ (a ⊗ R)))))) ≫
      (𝟙 q ⊗ₘ (𝟙 s ⊗ₘ ((((assocInv y₁ y₂ (a ⊗ R)) ≫ (assocInv (y₁ ⊗ y₂) a R)) ≫ ((braid (y₁ ⊗ y₂) a) ⊗ₘ 𝟙 R)) ≫
        ((assoc a (y₁ ⊗ y₂) R) ≫ (𝟙 a ⊗ₘ (assoc y₁ y₂ R)))))) =
    𝟙 q ⊗ₘ pairCross s a y₁ y₂ R := by
  rw [← id_tensorHom_comp, pairCross_two_letters]

/-- The two crossing letters under two strands `p, q`. -/
theorem pairCross_two_letters_nest₂ (p q s a y₁ y₂ R : B) :
    (𝟙 p ⊗ₘ (𝟙 q ⊗ₘ ((((assocInv y₁ y₂ (s ⊗ (a ⊗ R))) ≫ (assocInv (y₁ ⊗ y₂) s (a ⊗ R))) ≫ ((braid (y₁ ⊗ y₂) s) ⊗ₘ 𝟙 (a ⊗ R))) ≫
        ((assoc s (y₁ ⊗ y₂) (a ⊗ R)) ≫ (𝟙 s ⊗ₘ (assoc y₁ y₂ (a ⊗ R))))))) ≫
      (𝟙 p ⊗ₘ (𝟙 q ⊗ₘ (𝟙 s ⊗ₘ ((((assocInv y₁ y₂ (a ⊗ R)) ≫ (assocInv (y₁ ⊗ y₂) a R)) ≫ ((braid (y₁ ⊗ y₂) a) ⊗ₘ 𝟙 R)) ≫
        ((assoc a (y₁ ⊗ y₂) R) ≫ (𝟙 a ⊗ₘ (assoc y₁ y₂ R))))))) =
    𝟙 p ⊗ₘ (𝟙 q ⊗ₘ pairCross s a y₁ y₂ R) := by
  rw [← id_tensorHom_comp, pairCross_two_letters_nest₁]

/-- `pairCross_two_letters` with the engine's letters right-nested (the W3 emitter's spelling). -/
theorem pairCross_two_letters_rn (s a y₁ y₂ R : B) :
    ((assocInv y₁ y₂ (s ⊗ (a ⊗ R))) ≫ ((assocInv (y₁ ⊗ y₂) s (a ⊗ R)) ≫ (((braid (y₁ ⊗ y₂) s) ⊗ₘ 𝟙 (a ⊗ R)) ≫
        ((assoc s (y₁ ⊗ y₂) (a ⊗ R)) ≫ (𝟙 s ⊗ₘ (assoc y₁ y₂ (a ⊗ R))))))) ≫
      (𝟙 s ⊗ₘ ((assocInv y₁ y₂ (a ⊗ R)) ≫ ((assocInv (y₁ ⊗ y₂) a R) ≫ (((braid (y₁ ⊗ y₂) a) ⊗ₘ 𝟙 R) ≫
        ((assoc a (y₁ ⊗ y₂) R) ≫ (𝟙 a ⊗ₘ (assoc y₁ y₂ R))))))) =
    pairCross s a y₁ y₂ R := by
  simpa only [Category.assoc] using pairCross_two_letters s a y₁ y₂ R

/-- `pairCross_two_letters_rn` under two strands `p, q`. -/
theorem pairCross_two_letters_rn_nest₂ (p q s a y₁ y₂ R : B) :
    (𝟙 p ⊗ₘ (𝟙 q ⊗ₘ ((assocInv y₁ y₂ (s ⊗ (a ⊗ R))) ≫ ((assocInv (y₁ ⊗ y₂) s (a ⊗ R)) ≫ (((braid (y₁ ⊗ y₂) s) ⊗ₘ 𝟙 (a ⊗ R)) ≫
        ((assoc s (y₁ ⊗ y₂) (a ⊗ R)) ≫ (𝟙 s ⊗ₘ (assoc y₁ y₂ (a ⊗ R))))))))) ≫
      (𝟙 p ⊗ₘ (𝟙 q ⊗ₘ (𝟙 s ⊗ₘ ((assocInv y₁ y₂ (a ⊗ R)) ≫ ((assocInv (y₁ ⊗ y₂) a R) ≫ (((braid (y₁ ⊗ y₂) a) ⊗ₘ 𝟙 R) ≫
        ((assoc a (y₁ ⊗ y₂) R) ≫ (𝟙 a ⊗ₘ (assoc y₁ y₂ R))))))))) =
    𝟙 p ⊗ₘ (𝟙 q ⊗ₘ pairCross s a y₁ y₂ R) := by
  rw [← id_tensorHom_comp, ← id_tensorHom_comp, pairCross_two_letters_rn]

/-- The crossing of the pair `(y₁, y₂)` over the bundle `(s, a)` with nothing above, right-nested: `topBlock` followed by the associator. -/
abbrev topCross (s a y₁ y₂ : B) : y₁ ⊗ (y₂ ⊗ (s ⊗ a)) ⟶ s ⊗ (a ⊗ (y₁ ⊗ y₂)) :=
  topBlock y₁ y₂ (s ⊗ a) ≫ assoc s a (y₁ ⊗ y₂)

/-- The engine's two letters of the pair past `s` (carrying `a`) and then under `s` past `a` (the bare `topBlock`) are `topCross`. -/
theorem topCross_two_letters (s a y₁ y₂ : B) :
    ((((assocInv y₁ y₂ (s ⊗ a)) ≫ (assocInv (y₁ ⊗ y₂) s a)) ≫ ((braid (y₁ ⊗ y₂) s) ⊗ₘ 𝟙 a)) ≫
        ((assoc s (y₁ ⊗ y₂) a) ≫ (𝟙 s ⊗ₘ (assoc y₁ y₂ a)))) ≫
      (𝟙 s ⊗ₘ ((assocInv y₁ y₂ a) ≫ (braid (y₁ ⊗ y₂) a))) = topCross s a y₁ y₂ := by
  simp only [topCross, topBlock, braid_hex (y₁ ⊗ y₂) s a, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_comp,
    id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, 
    Category.comp_id]

/-- The two letters of `topCross_two_letters` under four strands `p₁ p₂ p₃ p₄`. -/
theorem topCross_two_letters_nest₄ (p₁ p₂ p₃ p₄ s a y₁ y₂ : B) :
    (𝟙 p₁ ⊗ₘ (𝟙 p₂ ⊗ₘ (𝟙 p₃ ⊗ₘ (𝟙 p₄ ⊗ₘ ((((assocInv y₁ y₂ (s ⊗ a)) ≫ (assocInv (y₁ ⊗ y₂) s a)) ≫ ((braid (y₁ ⊗ y₂) s) ⊗ₘ 𝟙 a)) ≫
        ((assoc s (y₁ ⊗ y₂) a) ≫ (𝟙 s ⊗ₘ (assoc y₁ y₂ a)))))))) ≫
      (𝟙 p₁ ⊗ₘ (𝟙 p₂ ⊗ₘ (𝟙 p₃ ⊗ₘ (𝟙 p₄ ⊗ₘ (𝟙 s ⊗ₘ ((assocInv y₁ y₂ a) ≫ (braid (y₁ ⊗ y₂) a))))))) =
    𝟙 p₁ ⊗ₘ (𝟙 p₂ ⊗ₘ (𝟙 p₃ ⊗ₘ (𝟙 p₄ ⊗ₘ topCross s a y₁ y₂))) := by
  rw [← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, topCross_two_letters]

/-- `pairCross` as a coherence word (its `eval` is `pairCross`, definitionally). -/
def pairCrossWord (s a y₁ y₂ R : B) :
    Word ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor ((Obj.atom s).tensor ((Obj.atom a).tensor (Obj.atom R)))))
      ((Obj.atom s).tensor ((Obj.atom a).tensor ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom R))))) :=
  .comp (.assocInv (.atom y₁) (.atom y₂) ((Obj.atom s).tensor ((Obj.atom a).tensor (.atom R))))
    (.comp (.whiskerL ((Obj.atom y₁).tensor (.atom y₂)) (.assocInv (.atom s) (.atom a) (.atom R)))
      (.comp (.assocInv ((Obj.atom y₁).tensor (.atom y₂)) ((Obj.atom s).tensor (.atom a)) (.atom R))
        (.comp (.whiskerR (.braid ((Obj.atom y₁).tensor (.atom y₂)) ((Obj.atom s).tensor (.atom a))) (.atom R))
          (.comp (.assoc ((Obj.atom s).tensor (.atom a)) ((Obj.atom y₁).tensor (.atom y₂)) (.atom R))
            (.comp (.whiskerL ((Obj.atom s).tensor (.atom a)) (.assoc (.atom y₁) (.atom y₂) (.atom R)))
              (.assoc (.atom s) (.atom a) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (.atom R)))))))))

theorem pairCrossWord_eval (s a y₁ y₂ R : B) : (pairCrossWord s a y₁ y₂ R).eval = pairCross s a y₁ y₂ R := rfl

/-- (QS.3) The interchanger of the crossing `pairCross` with any letter is a cast. -/
theorem isCast_blockInterchange_pairCross (s a y₁ y₂ R : B) {Y Y' : B} (k : Y ⟶ Y') :
    IsCastIso (blockInterchange (pairCross s a y₁ y₂ R) k) := by
  rw [← pairCrossWord_eval]; exact isCast_blockInterchange_eval _ k

/-- (QS.2) A box `M` on the first strand of the pair slides along `pairCross`. -/
theorem box_slide_pairCross (s a y y₂ R : B) (M : y ⟶ y) :
    (M ⊗ₘ 𝟙 (y₂ ⊗ (s ⊗ (a ⊗ R)))) ≫ pairCross s a y y₂ R = pairCross s a y y₂ R ≫ (𝟙 s ⊗ₘ (𝟙 a ⊗ₘ (M ⊗ₘ 𝟙 (y₂ ⊗ R)))) := by
  have h := congrArg (· ⊗ₘ 𝟙 R) (braid_natural_id_snd (Y := s ⊗ a) (M ⊗ₘ 𝟙 y₂))
  simp only [comp_tensorHom_id] at h
  have e₁ : M ⊗ₘ 𝟙 (y₂ ⊗ (s ⊗ (a ⊗ R))) =
      eqToHom (by simp only [tensorObj_assoc]) ≫ (((M ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 (s ⊗ a)) ⊗ₘ 𝟙 R) ≫ eqToHom (by simp only [tensorObj_assoc]) := by
    rw [tensorHom_id_id_assoc, tensorHom_id_id_assoc, DualPair.tensorHom_id_cast M (show y₂ ⊗ ((s ⊗ a) ⊗ R) = y₂ ⊗ (s ⊗ (a ⊗ R)) by
      simp only [tensorObj_assoc])]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  have e₂ : 𝟙 s ⊗ₘ (𝟙 a ⊗ₘ (M ⊗ₘ 𝟙 (y₂ ⊗ R))) =
      eqToHom (by simp only [tensorObj_assoc]) ≫ ((𝟙 (s ⊗ a) ⊗ₘ (M ⊗ₘ 𝟙 y₂)) ⊗ₘ 𝟙 R) ≫ eqToHom (by simp only [tensorObj_assoc]) := by
    rw [id_tensorHom_id_assoc, tensorHom_id_id_assoc, ← id_tensorHom_id s a, tensorHom_assoc]
    simp only [id_tensorHom_comp, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  rw [e₁, e₂]
  simp only [pairCross, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp]
  rw [reassoc_of% h]

/-! ## §5 The box on the jumping pair, a top insertion as partner -/

/-- **The box past two strands with a top insertion above**: the box `M` on the first strand of the pair `(y, y₂)` jumps past the two strands
`(s, a)`; the partner is the unit-born insertion `runitInv D₀ ≫ (𝟙 D₀ ⊗ ε)` on the top strand `D₀` (the strands `r` between). Before the
jump the swap is `(blockInterchange M (nestHom [y₂, s, a, r] e)).symm` followed by the crossing `pairCross` carrying the inserted `E`; after it
the crossing `pairCross` precedes the swap at depth `s, a` with `[y₂, r]` between. `star_top` with `pairCross` as the crossing. -/
theorem boxPastTwoStrands_core (s a y y₂ r D₀ : B) (M : y ⟶ y) {E : B} (ε : unitObj B ⟶ E) :
    CastConj ((blockInterchange M (𝟙 y₂ ⊗ₘ (𝟙 s ⊗ₘ (𝟙 a ⊗ₘ (𝟙 r ⊗ₘ (runitInv D₀ ≫ (𝟙 D₀ ⊗ₘ ε))))))).symm.hom ▷
        pairCross s a y y₂ (r ⊗ (D₀ ⊗ E)))
      (pairCross s a y y₂ (r ⊗ D₀) ◁
        (tlComp₂₂ s (tlComp₂₂ a (blockInterchange M (𝟙 y₂ ⊗ₘ (𝟙 r ⊗ₘ (runitInv D₀ ≫ (𝟙 D₀ ⊗ₘ ε))))).symm)).hom) := by
  have hc' : pairCross s a y y₂ (r ⊗ (D₀ ⊗ E)) =
      eqToHom (nestObjE_eq [] [y₂, s, a, r] y D₀ E) ≫ (pairCross s a y y₂ (r ⊗ D₀) ⊗ₘ 𝟙 E) ≫
        eqToHom (nestObjE_eq [s, a] [y₂, r] y D₀ E).symm := by
    simp only [pairCross, comp_tensorHom_id, assoc_eqToHom, assocInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom,
      tensorHom_id_id_assoc, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rw [DualPair.tensorHom_id_cast (braid (y ⊗ y₂) (s ⊗ a)) (show r ⊗ (D₀ ⊗ E) = (r ⊗ D₀) ⊗ E by simp only [tensorObj_assoc])]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have star := star_top [] [y₂, s, a, r] [s, a] [y₂, r] M D₀ D₀ ε (pairCross s a y y₂ (r ⊗ D₀)) (pairCross s a y y₂ (r ⊗ (D₀ ⊗ E)))
    (box_slide_pairCross s a y y₂ (r ⊗ D₀) M) (isCast_blockInterchange_pairCross s a y y₂ (r ⊗ D₀) ε) hc'
  simpa only [nestComp₂₂, nestHom] using star

/-! ## §2 Splice glue -/

/-- If the crossing `c` before the swap `T` is conjugate to the swap `T'` followed by the crossing `c'`, the same holds for the engine's
splices with a common rest: `c ◁ (α⁻¹ ≫ T ▷ rest ≫ α)` against `α⁻¹ ≫ T' ▷ (c' ≫ rest) ≫ α`. -/
theorem splice_cross {X Y₀ Y' Y Z m m' n n' : B} {f₁ : Y₀ ⟶ m} {f₂ : m ⟶ Y} {g₁ : Y₀ ⟶ m'} {g₂ : m' ⟶ Y}
    {T : f₁ ≫ f₂ ⟶ g₁ ≫ g₂} {f₁' : X ⟶ n} {f₂' : n ⟶ Y'} {g₁' : X ⟶ n'} {g₂' : n' ⟶ Y'} {T' : f₁' ≫ f₂' ⟶ g₁' ≫ g₂'}
    (c : X ⟶ Y₀) (c' : Y' ⟶ Y) (rest : Y ⟶ Z) (h : CastConj (c ◁ T) (T' ▷ c')) :
    CastConj (c ◁ ((α_ f₁ f₂ rest).inv ≫ T ▷ rest ≫ (α_ g₁ g₂ rest).hom))
      ((α_ f₁' f₂' (c' ≫ rest)).inv ≫ T' ▷ (c' ≫ rest) ≫ (α_ g₁' g₂' (c' ≫ rest)).hom) := by
  have hW : CastConj ((c ◁ T) ▷ rest) (c ◁ ((α_ f₁ f₂ rest).inv ≫ T ▷ rest ≫ (α_ g₁ g₂ rest).hom)) :=
    (CastConj.whiskerLeft c (CastConj.comp_left (IsCastIso.associator _ _ _).inv
      ((CastConj.refl _).comp_right (IsCastIso.associator _ _ _)))).trans
      (CastConj.symm (CastConj.whiskerLeft_whiskerRight c T rest))
  have hθ : CastConj ((T' ▷ c') ▷ rest)
      ((α_ f₁' f₂' (c' ≫ rest)).inv ≫ T' ▷ (c' ≫ rest) ≫ (α_ g₁' g₂' (c' ≫ rest)).hom) :=
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv ((CastConj.refl _).comp_right (IsCastIso.associator _ _ _))).trans
      (CastConj.symm (CastConj.whiskerRight_whiskerRight T' c' rest))
  exact CastConj.of_both hW (hθ.trans (h.whiskerRight rest))

/-- `splice_cross` with the crossing after the atom spelled as two letters. -/
theorem splice_cross₂ {X Y₀ Y' Y₁ Y Z m m' n n' : B} {f₁ : Y₀ ⟶ m} {f₂ : m ⟶ Y} {g₁ : Y₀ ⟶ m'} {g₂ : m' ⟶ Y}
    {T : f₁ ≫ f₂ ⟶ g₁ ≫ g₂} {f₁' : X ⟶ n} {f₂' : n ⟶ Y'} {g₁' : X ⟶ n'} {g₂' : n' ⟶ Y'} {T' : f₁' ≫ f₂' ⟶ g₁' ≫ g₂'}
    (c : X ⟶ Y₀) (c'₁ : Y' ⟶ Y₁) (c'₂ : Y₁ ⟶ Y) (rest : Y ⟶ Z) (h : CastConj (c ◁ T) (T' ▷ (c'₁ ≫ c'₂))) :
    CastConj (c ◁ ((α_ f₁ f₂ rest).inv ≫ T ▷ rest ≫ (α_ g₁ g₂ rest).hom))
      ((α_ f₁' f₂' (c'₁ ≫ c'₂ ≫ rest)).inv ≫ T' ▷ (c'₁ ≫ c'₂ ≫ rest) ≫ (α_ g₁' g₂' (c'₁ ≫ c'₂ ≫ rest)).hom) := by
  have hW : CastConj ((c ◁ T) ▷ rest) (c ◁ ((α_ f₁ f₂ rest).inv ≫ T ▷ rest ≫ (α_ g₁ g₂ rest).hom)) :=
    (CastConj.whiskerLeft c (CastConj.comp_left (IsCastIso.associator _ _ _).inv
      ((CastConj.refl _).comp_right (IsCastIso.associator _ _ _)))).trans
      (CastConj.symm (CastConj.whiskerLeft_whiskerRight c T rest))
  have hθ₁ : CastConj (((T' ▷ c'₁) ▷ c'₂) ▷ rest) (T' ▷ (c'₁ ≫ c'₂ ≫ rest)) :=
    (CastConj.whiskerRight_whiskerRight T' c'₁ (c'₂ ≫ rest)).symm.trans
      ((CastConj.whiskerRight_whiskerRight (T' ▷ c'₁) c'₂ rest).symm)
  have hθ₂ : CastConj (((T' ▷ c'₁) ▷ c'₂) ▷ rest) ((T' ▷ (c'₁ ≫ c'₂)) ▷ rest) :=
    (CastConj.whiskerRight_whiskerRight T' c'₁ c'₂).symm.whiskerRight rest
  have hθ : CastConj ((T' ▷ (c'₁ ≫ c'₂)) ▷ rest)
      ((α_ f₁' f₂' (c'₁ ≫ c'₂ ≫ rest)).inv ≫ T' ▷ (c'₁ ≫ c'₂ ≫ rest) ≫ (α_ g₁' g₂' (c'₁ ≫ c'₂ ≫ rest)).hom) :=
    ((CastConj.comp_left (IsCastIso.associator _ _ _).inv ((CastConj.refl _).comp_right (IsCastIso.associator _ _ _))).trans hθ₁).trans
      hθ₂.symm
  exact CastConj.of_both hW (hθ.trans (h.whiskerRight rest))

/-- If the swap `T` is conjugate to the swap `T'` followed by the crossing `c'`, the same holds for the engine's splices with a common rest:
`α⁻¹ ≫ T ▷ rest ≫ α` against `α⁻¹ ≫ T' ▷ (c' ≫ rest) ≫ α`. -/
theorem splice_after {X Y' Y Z m m' n n' : B} {f₁ : X ⟶ m} {f₂ : m ⟶ Y} {g₁ : X ⟶ m'} {g₂ : m' ⟶ Y}
    {T : f₁ ≫ f₂ ⟶ g₁ ≫ g₂} {f₁' : X ⟶ n} {f₂' : n ⟶ Y'} {g₁' : X ⟶ n'} {g₂' : n' ⟶ Y'} {T' : f₁' ≫ f₂' ⟶ g₁' ≫ g₂'}
    (c' : Y' ⟶ Y) (rest : Y ⟶ Z) (h : CastConj T (T' ▷ c')) :
    CastConj ((α_ f₁ f₂ rest).inv ≫ T ▷ rest ≫ (α_ g₁ g₂ rest).hom)
      ((α_ f₁' f₂' (c' ≫ rest)).inv ≫ T' ▷ (c' ≫ rest) ≫ (α_ g₁' g₂' (c' ≫ rest)).hom) := by
  have hW : CastConj (T ▷ rest) ((α_ f₁ f₂ rest).inv ≫ T ▷ rest ≫ (α_ g₁ g₂ rest).hom) :=
    CastConj.comp_left (IsCastIso.associator _ _ _).inv ((CastConj.refl _).comp_right (IsCastIso.associator _ _ _))
  have hθ : CastConj ((T' ▷ c') ▷ rest)
      ((α_ f₁' f₂' (c' ≫ rest)).inv ≫ T' ▷ (c' ≫ rest) ≫ (α_ g₁' g₂' (c' ≫ rest)).hom) :=
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv ((CastConj.refl _).comp_right (IsCastIso.associator _ _ _))).trans
      (CastConj.symm (CastConj.whiskerRight_whiskerRight T' c' rest))
  exact CastConj.of_both hW (hθ.trans (h.whiskerRight rest))

/-! ## §3 The sink over the box's bundle -/

/-- `𝟙 (s ⊗ Z) ⊗ f` against `𝟙 s ⊗ (𝟙 Z ⊗ f)`, between the casts. -/
theorem id_tensorObj_tensorHom_eq (s Z : B) {W W' : B} (f : W ⟶ W') :
    𝟙 (s ⊗ Z) ⊗ₘ f = eqToHom (tensorObj_assoc s Z W) ≫ (𝟙 s ⊗ₘ (𝟙 Z ⊗ₘ f)) ≫ eqToHom (tensorObj_assoc s Z W').symm := by
  rw [← id_tensorHom_id s Z, tensorHom_assoc]

/-- The engine's atom `tlComp₂₂ s (topBoxPastSink F E)` (the box `E` on the strand `Z` under `s`, the top pair above `Z`) is
`topBoxPastSink F (𝟙 s ⊗ E)` up to the casts ((D-ii) on the inverses, `heq_topBoxPastSink`). -/
theorem heq_tlComp₂₂_topBoxPastSink (s : B) {Z Z' : B} (E : Z ⟶ Z') {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    HEq (tlComp₂₂ s (topBoxPastSink F E)).hom (topBoxPastSink F (𝟙 s ⊗ₘ E)).hom := by
  refine (heq_tlComp₂₂_tlWhisk s _).trans ?_
  refine HEq.trans ?_ (heq_topBoxPastSink F (𝟙 s ⊗ₘ E)).symm
  refine HEq.trans ?_ (heq_tlWhisk_interchanger_inv s E F)
  exact heq_tlWhisk_congr s rfl (tensorObj_unit Z').symm (heq_topBoxPastSink_src F E).symm (heq_topBoxPastSink_tgt F E).symm
    (heq_topBoxPastSink F E)

/-- **The sink over the box's bundle**: the swap `Σ_{F, 𝟙 s ⊗ E}` of the sink pair below the bundle `(s, Z)` (`sinkBottomPast`) is
conjugate to the two-strand crossing `topCross` followed by the engine's atom at the top (`tlComp₂₂ s (topBoxPastSink F E)`):
`slideOverTop_core` with the bundle as the box's strand. -/
theorem sinkOverBundle_core (s : B) {Z Z' : B} (E : Z ⟶ Z') {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    CastConj (sinkBottomPast F (𝟙 s ⊗ₘ E)).symm.hom (topCross s Z y₁ y₂ ◁ (tlComp₂₂ s (topBoxPastSink F E)).hom) := by
  have h0 := (slideOverTop_core F (𝟙 s ⊗ₘ E)).symm
  have hY : s ⊗ (Z ⊗ (y₁ ⊗ y₂)) = (s ⊗ Z) ⊗ (y₁ ⊗ y₂) := (tensorObj_assoc s Z (y₁ ⊗ y₂)).symm
  have hu : HEq (topCross s Z y₁ y₂) (topBlock y₁ y₂ (s ⊗ Z)) := by
    rw [topCross, assoc_eqToHom]; exact comp_eqToHom_heq _ _
  have hsrc : HEq ((𝟙 s ⊗ₘ ((𝟙 Z ⊗ₘ F) ≫ runit Z)) ≫ (𝟙 s ⊗ₘ E)) (((𝟙 (s ⊗ Z) ⊗ₘ F) ≫ runit (s ⊗ Z)) ≫ (𝟙 s ⊗ₘ E)) := by
    refine heq_comp_congr hY rfl rfl ?_ HEq.rfl
    refine heq_of_eq_conj hY rfl ?_
    simp only [id_tensorObj_tensorHom_eq, id_tensorHom_comp, runit_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
  have htgt : HEq ((𝟙 s ⊗ₘ (E ⊗ₘ 𝟙 (y₁ ⊗ y₂))) ≫ (𝟙 s ⊗ₘ ((𝟙 Z' ⊗ₘ F) ≫ runit Z')))
      (((𝟙 s ⊗ₘ E) ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ≫ ((𝟙 (s ⊗ Z') ⊗ₘ F) ≫ runit (s ⊗ Z'))) := by
    refine heq_comp_congr hY (tensorObj_assoc s Z' (y₁ ⊗ y₂)).symm rfl ?_ ?_
    · exact heq_of_eq_conj hY (tensorObj_assoc s Z' (y₁ ⊗ y₂)).symm (by
        simp only [id_tensorHom_id_assoc])
    · exact heq_of_eq_conj (tensorObj_assoc s Z' (y₁ ⊗ y₂)).symm rfl (by
        simp only [id_tensorObj_tensorHom_eq, id_tensorHom_comp, runit_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans,
          eqToHom_refl, Category.comp_id])
  have bridge : CastConj (topBlock y₁ y₂ (s ⊗ Z) ◁ (topBoxPastSink F (𝟙 s ⊗ₘ E)).hom)
      (topCross s Z y₁ y₂ ◁ (tlComp₂₂ s (topBoxPastSink F E)).hom) := by
    refine CastConj.of_heq_same ?_ ?_ (heq_whiskerLeft_congr rfl hY rfl hu hsrc htgt (heq_tlComp₂₂_topBoxPastSink s E F))
    · rw [topCross, assoc_eqToHom]
      simp only [id_tensorObj_tensorHom_eq, id_tensorHom_comp, runit_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans]
    · rw [topCross, assoc_eqToHom]
      simp only [id_tensorObj_tensorHom_eq, id_tensorHom_id_assoc, id_tensorHom_comp, runit_eqToHom, id_tensorHom_eqToHom,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact bridge.trans h0

/-! ## §4 The box on the bundle `(t, y)` crossing the strand `s`, with the top pair above -/

/-- The crossing of the strand `s` past the bundle `(t, y)` (the strand goes up), after the top pair is consumed: `b_{s, t ⊗ y} ⊙ a_{t,y,s}`. -/
abbrev strandCross (s t y : B) : s ⊗ (t ⊗ y) ⟶ t ⊗ (y ⊗ s) := (braid s (t ⊗ y)) ≫ (assoc t y s)

/-- The same crossing with the top pair `(y₁, y₂)` carried as the rest (the engine's letter before the pair is consumed). -/
abbrev strandCrossE (s t y y₁ y₂ : B) : s ⊗ (t ⊗ (y ⊗ (y₁ ⊗ y₂))) ⟶ t ⊗ (y ⊗ (s ⊗ (y₁ ⊗ y₂))) :=
  (((𝟙 s ⊗ₘ (assocInv t y (y₁ ⊗ y₂))) ≫ (assocInv s (t ⊗ y) (y₁ ⊗ y₂))) ≫ ((braid s (t ⊗ y)) ⊗ₘ 𝟙 (y₁ ⊗ y₂))) ≫
    ((assoc (t ⊗ y) s (y₁ ⊗ y₂)) ≫ (assoc t y (s ⊗ (y₁ ⊗ y₂))))

/-- The slide of the box `N` (on `y`) along the crossing (QS.2 `braid_natural_id_fst`, the associator a cast). -/
theorem strandCross_slide (s t y : B) (N : y ⟶ y) :
    nestHom [s, t] N ≫ strandCross s t y = strandCross s t y ≫ nestHom [t] (N ⊗ₘ 𝟙 s) := by
  show (𝟙 s ⊗ₘ (𝟙 t ⊗ₘ N)) ≫ (braid s (t ⊗ y) ≫ assoc t y s) = (braid s (t ⊗ y) ≫ assoc t y s) ≫ (𝟙 t ⊗ₘ (N ⊗ₘ 𝟙 s))
  rw [← Category.assoc, braid_natural_id_fst (𝟙 t ⊗ₘ N)]
  simp only [Category.assoc, id_tensorHom_id_assoc, assoc_eqToHom, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

/-- `Σ_{c, F}` is a cast for the crossing `c = b ⊙ a` (QS.3 and the associator). -/
theorem isCast_blockInterchange_strandCross (s t y : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    IsCastIso (blockInterchange (strandCross s t y) F) := by
  show IsCast (blockInterchange _ _).hom
  rw [blockInterchange_comp_left_hom]
  kit_closure

/-- The engine's letter with the top pair as the rest is the flat crossing tensored with the pair's identity, up to the casts. -/
theorem heq_strandCrossE (s t y y₁ y₂ : B) : HEq (strandCrossE s t y y₁ y₂) (strandCross s t y ⊗ₘ 𝟙 (y₁ ⊗ y₂)) := by
  have hX : s ⊗ (t ⊗ (y ⊗ (y₁ ⊗ y₂))) = (s ⊗ (t ⊗ y)) ⊗ (y₁ ⊗ y₂) := by simp only [tensorObj_assoc]
  have hY : t ⊗ (y ⊗ (s ⊗ (y₁ ⊗ y₂))) = (t ⊗ (y ⊗ s)) ⊗ (y₁ ⊗ y₂) := by simp only [tensorObj_assoc]
  refine heq_of_eq_conj hX hY ?_
  simp only [strandCrossE, strandCross, comp_tensorHom_id, assoc_eqToHom, assocInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- **The box past a strand with the top pair above**: under the strands `p₁ p₂ p₃`, the crossing letter `strandCrossE` (the strand `s`
up past the bundle `(t, y)` carrying the top pair) followed by the swap of the box `N` with the top pair over `s`
(`blockInterchange N ((𝟙 s ⊗ F) ≫ R_s)` at depth `t`), against the swap at depth `s, t` (`topBoxPastSink F N`) followed by the crossing
letter `strandCross` without the pair. `star_core_g` with `P = [p₁, p₂, p₃]`, `pre₁ = [s, t]`, `pre₂ = [t]`, `g₁ = N`, `g₂ = N ⊗ 𝟙 s`,
`k = F`. -/
theorem boxPastStrand_core (p₁ p₂ p₃ s t y : B) (N : y ⟶ y) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    CastConj ((𝟙 p₁ ⊗ₘ (𝟙 p₂ ⊗ₘ (𝟙 p₃ ⊗ₘ strandCrossE s t y y₁ y₂))) ◁
        (tlComp₂₂ p₁ (tlComp₂₂ p₂ (tlComp₂₂ p₃ (tlComp₂₂ t (blockInterchange N ((𝟙 s ⊗ₘ F) ≫ runit s)))))).hom)
      ((tlComp₂₂ p₁ (tlComp₂₂ p₂ (tlComp₂₂ p₃ (tlComp₂₂ s (tlComp₂₂ t (topBoxPastSink F N)))))).hom ▷
        (𝟙 p₁ ⊗ₘ (𝟙 p₂ ⊗ₘ (𝟙 p₃ ⊗ₘ strandCross s t y)))) := by
  have rows := braidSlide_rows_of_partner N F (M := s) (R := s ⊗ (y₁ ⊗ y₂)) rfl (tensorObj_unit s).symm
    ((𝟙 s ⊗ₘ F) ≫ runit s) (by rw [runit_eqToHom]; exact comp_eqToHom_heq _ _)
  have hσ₁ : HEq (topBoxPastSink F N).symm.hom (interchanger N F).hom :=
    Iso.heq_inv_of_heq_hom (e := topBoxPastSink F N) (e' := (interchanger N F).symm) rfl (tensorObj_unit y).symm
      (heq_topBoxPastSink_src F N).symm (heq_topBoxPastSink_tgt F N).symm (heq_topBoxPastSink F N)
  have star := star_core_g [p₁, p₂, p₃] [s, t] [t] N (N ⊗ₘ 𝟙 s) F (strandCross s t y) (strandCross s t y) (strandCross_slide s t y N)
    (isCast_blockInterchange_strandCross s t y F) (isCast_blockInterchange_strandCross s t y F)
    (topBoxPastSink F N).symm rfl (tensorObj_unit y).symm (heq_topBoxPastSink_tgt F N).symm (heq_topBoxPastSink_src F N).symm hσ₁
    (blockInterchange N ((𝟙 s ⊗ₘ F) ≫ runit s)).symm (tensorObj_assoc y s (y₁ ⊗ y₂)).symm (tensorObj_unit (y ⊗ s)).symm
    rows.2.1 rows.2.2 rows.1
    (strandCrossE s t y y₁ y₂) (heq_strandCrossE s t y y₁ y₂) (strandCross s t y) (heq_tensorHom_id_unit _).symm
  simp only [nestComp₂₂, nestHom, MonoidalBicategory.tlComp₂₂_symm, Iso.symm_hom] at star
  have star' := CastConj.inv
    (W := (whiskerRightIso (tlComp₂₂ p₁ (tlComp₂₂ p₂ (tlComp₂₂ p₃ (tlComp₂₂ s (tlComp₂₂ t (topBoxPastSink F N))))))
      (𝟙 p₁ ⊗ₘ (𝟙 p₂ ⊗ₘ (𝟙 p₃ ⊗ₘ strandCross s t y)))).symm)
    (e := (whiskerLeftIso (𝟙 p₁ ⊗ₘ (𝟙 p₂ ⊗ₘ (𝟙 p₃ ⊗ₘ strandCrossE s t y y₁ y₂)))
      (tlComp₂₂ p₁ (tlComp₂₂ p₂ (tlComp₂₂ p₃ (tlComp₂₂ t (blockInterchange N ((𝟙 s ⊗ₘ F) ≫ runit s))))))).symm)
    (by simpa only [Iso.symm_hom, whiskerRightIso_inv, whiskerLeftIso_inv] using star)
  simp only [Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom] at star'
  exact star'.symm


/-! ## §6 The sink pair changing depth across a crossing -/

/-- **The sink pair jumping under a strand**: the sink `F` of the pair `(y₁, y₂)` at the bottom passing the partner `k` with the strand `w`
absorbed into the partner (`sinkBottomPast F (𝟙 w ⊗ k)`), against the pair's jump under `w` (the engine's crossing letter, rest `R`) followed
by the sink one strand deeper (`tlComp₂₂ w (sinkBottomPast F k)`). `star_core_g` with the sink as the slot (`g₁ = F ⊗ 𝟙 w` at depth 0,
`g₂ = F` under `[w]`), the crossings `b_{(y₁ y₂), w}` and `b_{𝟙, w}` (a cast), the slide `braid_natural_id_snd F`, SinkSlide's rows and
`braidSlide_rows_of_partner`; the cells in the engine's plain orientation (`CastConj.inv` on the `.symm` core). Under a common prefix `P`. -/
theorem sink_under_strand (P : List B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (w : B) {R R' : B} (k : R ⟶ R') :
    CastConj (nestComp₂₂ P (sinkBottomPast F (𝟙 w ⊗ₘ k))).hom
      (nestHom P ((((assocInv y₁ y₂ (w ⊗ R)) ≫ (assocInv (y₁ ⊗ y₂) w R)) ≫ ((braid (y₁ ⊗ y₂) w) ⊗ₘ 𝟙 R)) ≫
          ((assoc w (y₁ ⊗ y₂) R) ≫ (𝟙 w ⊗ₘ (assoc y₁ y₂ R)))) ◁
        (nestComp₂₂ P (tlComp₂₂ w (sinkBottomPast F k))).hom) := by
  have rows := braidSlide_rows_of_partner F k (M := w) (R := w ⊗ R) (R' := w ⊗ R') rfl rfl (𝟙 w ⊗ₘ k) HEq.rfl
  have hX : (unitObj B ⊗ w) ⊗ R' = w ⊗ R' := by simp only [unit_tensorObj]
  have hY : (w ⊗ unitObj B) ⊗ R' = w ⊗ R' := by simp only [tensorObj_unit]
  have hc : eqToHom hX.symm ≫ (braid (unitObj B) w ⊗ₘ 𝟙 R') ≫ eqToHom hY = 𝟙 (w ⊗ R') := by
    rw [braid_unit_fst, eqToHom_tensorHom_id]; simp only [eqToHom_trans, eqToHom_refl]
  have hce : HEq ((((assocInv y₁ y₂ (w ⊗ R)) ≫ (assocInv (y₁ ⊗ y₂) w R)) ≫ ((braid (y₁ ⊗ y₂) w) ⊗ₘ 𝟙 R)) ≫
      ((assoc w (y₁ ⊗ y₂) R) ≫ (𝟙 w ⊗ₘ (assoc y₁ y₂ R)))) (braid (y₁ ⊗ y₂) w ⊗ₘ 𝟙 R) := by
    refine heq_of_eq_conj (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc]) ?_
    simp only [assocInv_eqToHom, assoc_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, Category.comp_id]
  have star := star_core_g P [] [w] (F ⊗ₘ 𝟙 w) F k (braid (y₁ ⊗ y₂) w) (braid (unitObj B) w)
    (by simp only [nestHom]; exact braid_natural_id_snd F) (isCast_blockInterchange_braid_fst k)
    (isCast_blockInterchange_braid_fst k)
    (sinkBottomPast F (𝟙 w ⊗ₘ k)).symm (by simp only [tensorObj_assoc]) (by simp only [unit_tensorObj])
    ((heq_sink_src F (𝟙 w ⊗ₘ k)).symm.trans rows.2.1) ((heq_sink_tgt F (𝟙 w ⊗ₘ k)).symm.trans rows.2.2)
    ((heq_sinkBottomPast_inv F (𝟙 w ⊗ₘ k)).trans (interchanger_tensorHom_id_id_tensorHom_heq F w k).symm)
    (sinkBottomPast F k).symm (by simp only [tensorObj_assoc]) (by simp only [unit_tensorObj])
    (heq_sink_src F k).symm (heq_sink_tgt F k).symm (heq_sinkBottomPast_inv F k)
    _ hce (𝟙 (w ⊗ R')) (heq_of_eq_conj hX hY hc.symm).symm
  simp only [nestComp₂₂] at star
  have hnest : CastConj ((nestComp₂₂ P (sinkBottomPast F (𝟙 w ⊗ₘ k)).symm).hom ▷ nestHom P (𝟙 (w ⊗ R')))
      (nestComp₂₂ P (sinkBottomPast F (𝟙 w ⊗ₘ k)).symm).hom := by
    rw [nestHom_id]; exact CastConj.whiskerRight_id_castConj _
  have core := CastConj.of_both hnest star
  rw [nestComp₂₂_symm, tlComp₂₂_symm, nestComp₂₂_symm] at core
  have core' := CastConj.inv (W := (nestComp₂₂ P (sinkBottomPast F (𝟙 w ⊗ₘ k))).symm)
    (e := (whiskerLeftIso (nestHom P ((((assocInv y₁ y₂ (w ⊗ R)) ≫ (assocInv (y₁ ⊗ y₂) w R)) ≫ ((braid (y₁ ⊗ y₂) w) ⊗ₘ 𝟙 R)) ≫
          ((assoc w (y₁ ⊗ y₂) R) ≫ (𝟙 w ⊗ₘ (assoc y₁ y₂ R))))) (nestComp₂₂ P (tlComp₂₂ w (sinkBottomPast F k)))).symm)
    (by simpa only [Iso.symm_hom, whiskerLeftIso_inv] using core)
  simpa only [Iso.symm_inv, whiskerLeftIso_hom] using core'

/-- **The sink pair coming to the bottom past two strands**: the sink `F` of the pair `(y₁, y₂)` under the two strands `w₁ w₂`
(`tlComp₂₂ w₁ (tlComp₂₂ w₂ (sinkBottomPast F k).symm)`), against the bundle `(w₁, w₂)` crossing over the pair (the engine's letter, rest
`R`) followed by the sink at the bottom with the two strands absorbed into the partner (`sinkBottomPast F (𝟙 w₁ ⊗ (𝟙 w₂ ⊗ k))`): `star_top_sink`
for a two-strand bundle. `star_core_g` with the sink as the slot (`g₁ = F` under `[w₁, w₂]`, `g₂ = F ⊗ 𝟙 (w₁ ⊗ w₂)` at depth 0), the crossings
`a• ⊙ b_{(w₁ w₂), (y₁ y₂)}` and `a• ⊙ b_{(w₁ w₂), 𝟙}` (casts), the slide `braid_natural_id_fst F`; the engine's `.symm` orientation. -/
theorem star_top_sink_two (P : List B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (w₁ w₂ : B) {R R' : B} (k : R ⟶ R') :
    CastConj (nestComp₂₂ P (tlComp₂₂ w₁ (tlComp₂₂ w₂ (sinkBottomPast F k).symm))).hom
      (nestHom P (((((𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ (assocInv y₁ y₂ R))) ≫ (assocInv w₁ w₂ ((y₁ ⊗ y₂) ⊗ R))) ≫
            (assocInv (w₁ ⊗ w₂) (y₁ ⊗ y₂) R)) ≫ ((braid (w₁ ⊗ w₂) (y₁ ⊗ y₂)) ⊗ₘ 𝟙 R)) ≫
          ((assoc (y₁ ⊗ y₂) (w₁ ⊗ w₂) R) ≫ ((assoc y₁ y₂ ((w₁ ⊗ w₂) ⊗ R)) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (assoc w₁ w₂ R)))))) ◁
        (nestComp₂₂ P (sinkBottomPast F (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ k))).symm).hom) := by
  have rows := braidSlide_rows_of_partner F k (M := w₁ ⊗ w₂) (R := w₁ ⊗ (w₂ ⊗ R)) (R' := w₁ ⊗ (w₂ ⊗ R'))
    (tensorObj_assoc w₁ w₂ R).symm (tensorObj_assoc w₁ w₂ R').symm (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ k)) (heq_id_id_tensorHom w₁ w₂ k).symm
  have hσ₂ := rows.1
  rw [blockInterchange_inv_eq_interchanger_hom] at hσ₂
  have hX : (w₁ ⊗ (w₂ ⊗ unitObj B)) ⊗ R' = w₁ ⊗ (w₂ ⊗ R') := by simp only [tensorObj_unit, tensorObj_assoc]
  have hY : (unitObj B ⊗ (w₁ ⊗ w₂)) ⊗ R' = w₁ ⊗ (w₂ ⊗ R') := by simp only [unit_tensorObj, tensorObj_assoc]
  have hc : eqToHom hX.symm ≫ ((assocInv w₁ w₂ (unitObj B) ≫ braid (w₁ ⊗ w₂) (unitObj B)) ⊗ₘ 𝟙 R') ≫ eqToHom hY =
      𝟙 (w₁ ⊗ (w₂ ⊗ R')) := by
    simp only [assocInv_eqToHom, braid_unit_snd, eqToHom_tensorHom_id, eqToHom_trans, eqToHom_refl]
  have hce : HEq (((((𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ (assocInv y₁ y₂ R))) ≫ (assocInv w₁ w₂ ((y₁ ⊗ y₂) ⊗ R))) ≫
            (assocInv (w₁ ⊗ w₂) (y₁ ⊗ y₂) R)) ≫ ((braid (w₁ ⊗ w₂) (y₁ ⊗ y₂)) ⊗ₘ 𝟙 R)) ≫
          ((assoc (y₁ ⊗ y₂) (w₁ ⊗ w₂) R) ≫ ((assoc y₁ y₂ ((w₁ ⊗ w₂) ⊗ R)) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (assoc w₁ w₂ R))))))
      ((assocInv w₁ w₂ (y₁ ⊗ y₂) ≫ braid (w₁ ⊗ w₂) (y₁ ⊗ y₂)) ⊗ₘ 𝟙 R) := by
    refine heq_of_eq_conj (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc]) ?_
    simp only [comp_tensorHom_id, assocInv_eqToHom, assoc_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, Category.assoc,
      eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]
  have hslide : nestHom [w₁, w₂] F ≫ (assocInv w₁ w₂ (unitObj B) ≫ braid (w₁ ⊗ w₂) (unitObj B)) =
      (assocInv w₁ w₂ (y₁ ⊗ y₂) ≫ braid (w₁ ⊗ w₂) (y₁ ⊗ y₂)) ≫ nestHom [] (F ⊗ₘ 𝟙 (w₁ ⊗ w₂)) := by
    simp only [nestHom, Category.assoc]
    rw [← braid_natural_id_fst, id_tensorObj_tensorHom_eq]
    simp only [assocInv_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have star := star_core_g P [w₁, w₂] [] F (F ⊗ₘ 𝟙 (w₁ ⊗ w₂)) k
    (assocInv w₁ w₂ (y₁ ⊗ y₂) ≫ braid (w₁ ⊗ w₂) (y₁ ⊗ y₂)) (assocInv w₁ w₂ (unitObj B) ≫ braid (w₁ ⊗ w₂) (unitObj B)) hslide
    (isCast_blockInterchange_assocInv_braid k) (isCast_blockInterchange_assocInv_braid k)
    (sinkBottomPast F k).symm (by simp only [tensorObj_assoc]) (by simp only [unit_tensorObj])
    (heq_sink_src F k).symm (heq_sink_tgt F k).symm (heq_sinkBottomPast_inv F k)
    (sinkBottomPast F (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ k))).symm (by simp only [tensorObj_assoc]) (by simp only [unit_tensorObj, tensorObj_assoc])
    ((heq_sink_src F (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ k))).symm.trans rows.2.1) ((heq_sink_tgt F (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ k))).symm.trans rows.2.2)
    ((heq_sinkBottomPast_inv F (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ k))).trans hσ₂)
    _ hce (𝟙 (w₁ ⊗ (w₂ ⊗ R'))) (heq_of_eq_conj hX hY hc.symm).symm
  simp only [nestComp₂₂] at star
  have hnest : CastConj ((nestComp₂₂ P (tlComp₂₂ w₁ (tlComp₂₂ w₂ (sinkBottomPast F k).symm))).hom ▷ nestHom P (𝟙 (w₁ ⊗ (w₂ ⊗ R'))))
      (nestComp₂₂ P (tlComp₂₂ w₁ (tlComp₂₂ w₂ (sinkBottomPast F k).symm))).hom := by
    rw [nestHom_id]; exact CastConj.whiskerRight_id_castConj _
  exact CastConj.of_both hnest star

end

end Cattrace.MonoidalBicategory
