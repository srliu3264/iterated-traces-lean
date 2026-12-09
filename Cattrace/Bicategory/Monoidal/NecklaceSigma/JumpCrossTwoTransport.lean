import Cattrace.Bicategory.Monoidal.NecklaceSigma.JumpCross
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkPastStrand
import Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarPartner

/-!
# The Σ-commutation library, part 14: the transport of the two-strand jump cross (`NecklaceSigma.JumpCrossTwoTransport`)

(G3 hand UGROUP4, 2026-10-31; the "no-crossing" κ-squares of the rcL_sideA leaf (`Sq/RcLblockSwapOpStep37`) and the R-A steps of the same
shape.) Two κ-runs on the same events can spell their words with a pair `(z₁, z₂)` *above* or *below* two strands `w₁ w₂` without any crossing
letter in either word: the pair is born on one side at the top (`lunitInv R ≫ (S ⊗ 𝟙 R) ≫ assoc`) and on the other side under the two strands
(`𝟙 w₁ ⊗ (𝟙 w₂ ⊗ −)`), and the two spellings are equal 1-cells because the strands the pair passed are sunk later. The equality is carried by a
VIRTUAL crossing, the two-letter jump cross of `jumpUnderStrand_two`

`J(z₁ z₂ ▷ w₁ w₂; T) = Jc(w₁, w₂ ⊗ T) ≫ (U_{w₁} ⊗ Jc(w₂, T))`,
`Jc(w, R) = a• ≫ a• ≫ (b_{(z₁ z₂), w} ⊗ U_R) ≫ a ≫ (U_w ⊗ a)`,

born at the pair's insertion (`jumpUnderStrand_two`), travelling to the right through the letters between (the rows below) and absorbed by the
sink of the strands jumped under (`jumpCross_two_sink`) or by the sink of the pair itself (`jumpCrossTwo_sink_pair`). Every row is a 1-cell
equation `J ≫ (letter in the spelling with the pair BELOW) = (letter in the spelling with the pair ABOVE) ≫ J'` (`J` first, so that
`simp only [row_assoc]` pushes `J` to the right), by the transport of the letter through the coherence word (`Word.transport_isCast`, QS.3)
and the Gray casts; all rows are `@[reassoc]`. The one-strand twins are JumpCross's `jumpCross_rest_past`, `jumpCross_pair_box_past(_fst)`;
BoxJump/BoxJump2 hold the 2-cell cores (the box on the jumped strand), not these 1-cells.

* §1 The jump words with an arbitrary rest word: `jcWord` (one strand), `jcTopWord` (one strand, nothing below), `jcTwoWord`, `jrTwoWord`
  (two strands, with / without rest), `jcBlockWord`, `jrBlockWord` (the pair as one block), `blkWord` (the kit's block crossing).
* §2 Letters passing `J` (rest `T`): below both pairs (`jumpCrossTwo_rest_past`); a box on the pair's lower / upper strand
  (`jumpCrossTwo_pair_box_past_fst`, `jumpCrossTwo_pair_box_past`); a block letter on the pair, e.g. its braid (`jumpCrossTwo_pair_block_past`);
  a box on the first / second jumped strand (`jumpCrossTwo_under_box_past_fst`, `jumpCrossTwo_under_box_past`); a block letter on the two
  jumped strands (`jumpCrossTwo_under_block_past`).
* §3 Birth, death and inverse: `jumpCrossTwo_comp_inv` (`J(z ▷ w) ≫ J(w ▷ z) = 𝟙`), `jumpCrossTwo_sink_pair` (the jumping pair sunk after its
  jump = sunk before, `sink_jump_under_two`), `jumpCrossTwo_src_above` (the strands born above the pair = born under it, then the jump; the
  mirror of `jumpUnderStrand_two`).
* §4 The restless family `Jr` (nothing below the two pairs, the engine's `runitInv` spellings): the birth `jumpCrossTwo_restless_src_under`
  (`src_jump_top` under one more strand), the letters `jumpCrossTwo_restless_pair_block_past`, `jumpCrossTwo_restless_pair_box_past_fst`,
  `jumpCrossTwo_restless_under_block_past`, `jumpCrossTwo_restless_under_box_past_fst`, and `jumpCrossTwo_restless_insert`: a pair born at the
  bottom under both pairs turns `Jr` into `J` with that pair as the rest.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-! ## §1 The jump words -/

/-- The one-strand jump cross `Jc` of the pair `(a, b)` under `c` with rest `r`, every part an arbitrary object word (holes anywhere). -/
def jcWord (a b c r : Obj (Option B)) : Word (.tensor a (.tensor b (.tensor c r))) (.tensor c (.tensor a (.tensor b r))) :=
  .comp (.assocInv a b (.tensor c r)) (.comp (.assocInv (.tensor a b) c r) (.comp (.whiskerR (.braid (.tensor a b) c) r)
    (.comp (.assoc c (.tensor a b) r) (.whiskerL c (.assoc a b r)))))

/-- The restless one-strand jump `a• ≫ b_{(a b), c}` (nothing below the strand `c`). -/
def jcTopWord (a b c : Obj (Option B)) : Word (.tensor a (.tensor b c)) (.tensor c (.tensor a b)) :=
  .comp (.assocInv a b c) (.braid (.tensor a b) c)

/-- The two-letter jump `J` of the pair `(a, b)` under `c, d` with rest `r`. -/
def jcTwoWord (a b c d r : Obj (Option B)) :
    Word (.tensor a (.tensor b (.tensor c (.tensor d r)))) (.tensor c (.tensor d (.tensor a (.tensor b r)))) :=
  .comp (jcWord a b c (.tensor d r)) (.whiskerL c (jcWord a b d r))

/-- The restless two-letter jump `Jr` (nothing below `c, d`). -/
def jrTwoWord (a b c d : Obj (Option B)) : Word (.tensor a (.tensor b (.tensor c d))) (.tensor c (.tensor d (.tensor a b))) :=
  .comp (jcWord a b c d) (.whiskerL c (jcTopWord a b d))

/-- The two-letter jump with the pair as ONE block `p` (the block letters of the pair pass it: `Word.transport` on `p`). -/
def jcBlockWord (p c d r : Obj (Option B)) : Word (.tensor p (.tensor c (.tensor d r))) (.tensor c (.tensor d (.tensor p r))) :=
  .comp (.assocInv p c (.tensor d r)) (.comp (.whiskerR (.braid p c) (.tensor d r)) (.comp (.assoc c p (.tensor d r))
    (.whiskerL c (.comp (.assocInv p d r) (.comp (.whiskerR (.braid p d) r) (.assoc d p r))))))

/-- The restless two-letter jump with the pair as one block. -/
def jrBlockWord (p c d : Obj (Option B)) : Word (.tensor p (.tensor c d)) (.tensor c (.tensor d p)) :=
  .comp (.assocInv p c d) (.comp (.whiskerR (.braid p c) d) (.comp (.assoc c p d) (.whiskerL c (.braid p d))))

/-- The kit's block crossing `a• ≫ (b_{Z,q} ⊗ U_r) ≫ a` of the block `Z` past the block `q` with rest `r` (`jumpCross_two_eq_block`'s core). -/
def blkWord (Z q r : Obj (Option B)) : Word (.tensor Z (.tensor q r)) (.tensor q (.tensor Z r)) :=
  .comp (.assocInv Z q r) (.comp (.whiskerR (.braid Z q) r) (.assoc q Z r))

/-- The eqToHom normal form of the Gray casts used by every row: associators and unitors as casts, whiskerings of composites and casts split,
the nested identity whiskers flattened. -/
macro "jct_norm" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [Category.assoc, assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom,
  lunitInv_eqToHom, runit_eqToHom, runitInv_eqToHom, id_tensorHom_comp, comp_tensorHom_id, id_tensorHom_eqToHom, eqToHom_tensorHom_id,
  id_tensorHom_id, id_id_tensorHom_eq, tensorHom_id_id_assoc, id_tensorHom_id_assoc, tensorHom_assoc, eqToHom_trans, eqToHom_trans_assoc,
  eqToHom_refl, Category.id_comp, Category.comp_id] $(loc)?)

/-! ## §2 Letters passing `J` -/

/-- **A letter below both pairs passes `J`** (the transport of `k` through the jump word with the rest as its hole, QS.3). -/
@[reassoc]
theorem jumpCrossTwo_rest_past (z₁ z₂ w₁ w₂ : B) {T T' : B} (k : T ⟶ T') :
    (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫
      assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫
      (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T))) ≫ (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ k)))) =
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ k)))) ≫ (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T')) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T') ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T')) ≫
      assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T') ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T'))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T') ≫ assocInv (z₁ ⊗ z₂) w₂ T' ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T') ≫ assoc w₂ (z₁ ⊗ z₂) T' ≫
      (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T'))) := by
  have h := (Word.transport_isCast k (jcTwoWord (.atom (some z₁)) (.atom (some z₂)) (.atom (some w₁)) (.atom (some w₂)) (.atom none))).choose
  simp only [jcTwoWord, jcWord, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom] at h
  simpa only [Category.assoc] using h.symm

/-- **A box on the pair's lower strand `z₁` passes `J`** (the strand is carried: the hole at `z₁`). -/
@[reassoc]
theorem jumpCrossTwo_pair_box_past_fst {z₁ z₁' : B} (g : z₁ ⟶ z₁') (z₂ w₁ w₂ T : B) :
    (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫
      assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫
      (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T))) ≫ (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ (g ⊗ₘ 𝟙 (z₂ ⊗ T)))) =
    (g ⊗ₘ 𝟙 (z₂ ⊗ (w₁ ⊗ (w₂ ⊗ T)))) ≫ (assocInv z₁' z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁' ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁' ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫
      assoc w₁ (z₁' ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁' z₂ (w₂ ⊗ T))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁' z₂ (w₂ ⊗ T) ≫ assocInv (z₁' ⊗ z₂) w₂ T ≫ (braid (z₁' ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁' ⊗ z₂) T ≫
      (𝟙 w₂ ⊗ₘ assoc z₁' z₂ T))) := by
  have h := (Word.transport_isCast g (jcTwoWord (.atom none) (.atom (some z₂)) (.atom (some w₁)) (.atom (some w₂)) (.atom (some T)))).choose
  simp only [jcTwoWord, jcWord, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, id_tensorHom_id] at h
  simpa only [Category.assoc] using h.symm

/-- **A box on the pair's upper strand `z₂` passes `J`** (the hole at `z₂`). -/
@[reassoc]
theorem jumpCrossTwo_pair_box_past (z₁ : B) {z₂ z₂' : B} (g : z₂ ⟶ z₂') (w₁ w₂ T : B) :
    (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫
      assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫
      (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T))) ≫ (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ (𝟙 z₁ ⊗ₘ (g ⊗ₘ 𝟙 T)))) =
    (𝟙 z₁ ⊗ₘ (g ⊗ₘ 𝟙 (w₁ ⊗ (w₂ ⊗ T)))) ≫ (assocInv z₁ z₂' (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂') w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂') w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫
      assoc w₁ (z₁ ⊗ z₂') (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂' (w₂ ⊗ T))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂' (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂') w₂ T ≫ (braid (z₁ ⊗ z₂') w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂') T ≫
      (𝟙 w₂ ⊗ₘ assoc z₁ z₂' T))) := by
  have h := (Word.transport_isCast g (jcTwoWord (.atom (some z₁)) (.atom none) (.atom (some w₁)) (.atom (some w₂)) (.atom (some T)))).choose
  simp only [jcTwoWord, jcWord, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, id_tensorHom_id] at h
  simpa only [Category.assoc] using h.symm

/-- **A box on the first jumped strand `w₁` passes `J`** (the hole at `w₁`; the two-strand twin of BoxJump2's `jumpCross_strand_box_past`). -/
@[reassoc]
theorem jumpCrossTwo_under_box_past_fst (z₁ z₂ : B) {w₁ w₁' : B} (g : w₁ ⟶ w₁') (w₂ T : B) :
    (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫
      assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫
      (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T))) ≫ (g ⊗ₘ 𝟙 (w₂ ⊗ (z₁ ⊗ (z₂ ⊗ T)))) =
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (g ⊗ₘ 𝟙 (w₂ ⊗ T)))) ≫ (assocInv z₁ z₂ (w₁' ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁' (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁' ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫
      assoc w₁' (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁' ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫
    (𝟙 w₁' ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫
      (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T))) := by
  have h := (Word.transport_isCast g (jcTwoWord (.atom (some z₁)) (.atom (some z₂)) (.atom none) (.atom (some w₂)) (.atom (some T)))).choose
  simp only [jcTwoWord, jcWord, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, id_tensorHom_id] at h
  simpa only [Category.assoc] using h.symm

/-- **A box on the second jumped strand `w₂` passes `J`** (the hole at `w₂`). -/
@[reassoc]
theorem jumpCrossTwo_under_box_past (z₁ z₂ w₁ : B) {w₂ w₂' : B} (g : w₂ ⟶ w₂') (T : B) :
    (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫
      assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫
      (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T))) ≫ (𝟙 w₁ ⊗ₘ (g ⊗ₘ 𝟙 (z₁ ⊗ (z₂ ⊗ T)))) =
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ (g ⊗ₘ 𝟙 T)))) ≫ (assocInv z₁ z₂ (w₁ ⊗ (w₂' ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂' ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂' ⊗ T)) ≫
      assoc w₁ (z₁ ⊗ z₂) (w₂' ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂' ⊗ T))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂' ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂' T ≫ (braid (z₁ ⊗ z₂) w₂' ⊗ₘ 𝟙 T) ≫ assoc w₂' (z₁ ⊗ z₂) T ≫
      (𝟙 w₂' ⊗ₘ assoc z₁ z₂ T))) := by
  have h := (Word.transport_isCast g (jcTwoWord (.atom (some z₁)) (.atom (some z₂)) (.atom (some w₁)) (.atom none) (.atom (some T)))).choose
  simp only [jcTwoWord, jcWord, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, id_tensorHom_id] at h
  simpa only [Category.assoc] using h.symm

/-- **A block letter on the pair passes `J`** — `a• ≫ (f ⊗ U) ≫ a` for any `f : z₁ ⊗ z₂ ⟶ z₁' ⊗ z₂'`, e.g. the pair's own braid `b_{z₁,z₂}` (the transport of `f` through the jump word with the pair as one block, then the Gray casts). -/
@[reassoc]
theorem jumpCrossTwo_pair_block_past {z₁ z₂ z₁' z₂' : B} (f : z₁ ⊗ z₂ ⟶ z₁' ⊗ z₂') (w₁ w₂ T : B) :
    (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫
      assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫
      (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T))) ≫ (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ (assocInv z₁ z₂ T ≫ (f ⊗ₘ 𝟙 T) ≫ assoc z₁' z₂' T))) =
    (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ (f ⊗ₘ 𝟙 (w₁ ⊗ (w₂ ⊗ T))) ≫ assoc z₁' z₂' (w₁ ⊗ (w₂ ⊗ T))) ≫ (assocInv z₁' z₂' (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁' ⊗ z₂') w₁ (w₂ ⊗ T) ≫ (braid (z₁' ⊗ z₂') w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫
      assoc w₁ (z₁' ⊗ z₂') (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁' z₂' (w₂ ⊗ T))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁' z₂' (w₂ ⊗ T) ≫ assocInv (z₁' ⊗ z₂') w₂ T ≫ (braid (z₁' ⊗ z₂') w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁' ⊗ z₂') T ≫
      (𝟙 w₂ ⊗ₘ assoc z₁' z₂' T))) := by
  have h := (Word.transport_isCast f (jcBlockWord (.atom none) (.atom (some w₁)) (.atom (some w₂)) (.atom (some T)))).choose
  simp only [jcBlockWord, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, id_tensorHom_id] at h
  jct_norm at h ⊢
  have h₂ := congrArg (fun x => x ≫ eqToHom (show w₁ ⊗ (w₂ ⊗ ((z₁' ⊗ z₂') ⊗ T)) = w₁ ⊗ (w₂ ⊗ (z₁' ⊗ (z₂' ⊗ T))) by
    simp only [tensorObj_assoc])) h
  simp only [Category.assoc, eqToHom_trans] at h₂
  rw [h₂]
  jct_norm

/-- **A block letter on the two jumped strands passes `J`** — `a• ≫ (f ⊗ U) ≫ a` for any `f : w₁ ⊗ w₂ ⟶ w₁' ⊗ w₂'`, e.g. their braid (the transport of `f` through the kit's block crossing `blkWord`, the block braid split by the hexagon `braid_hex`, then the Gray casts). -/
@[reassoc]
theorem jumpCrossTwo_under_block_past (z₁ z₂ : B) {w₁ w₂ w₁' w₂' : B} (f : w₁ ⊗ w₂ ⟶ w₁' ⊗ w₂') (T : B) :
    (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫
      assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫
      (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T))) ≫ (assocInv w₁ w₂ (z₁ ⊗ (z₂ ⊗ T)) ≫ (f ⊗ₘ 𝟙 (z₁ ⊗ (z₂ ⊗ T))) ≫ assoc w₁' w₂' (z₁ ⊗ (z₂ ⊗ T))) =
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (assocInv w₁ w₂ T ≫ (f ⊗ₘ 𝟙 T) ≫ assoc w₁' w₂' T))) ≫ (assocInv z₁ z₂ (w₁' ⊗ (w₂' ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁' (w₂' ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁' ⊗ₘ 𝟙 (w₂' ⊗ T)) ≫
      assoc w₁' (z₁ ⊗ z₂) (w₂' ⊗ T) ≫ (𝟙 w₁' ⊗ₘ assoc z₁ z₂ (w₂' ⊗ T))) ≫
    (𝟙 w₁' ⊗ₘ (assocInv z₁ z₂ (w₂' ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂' T ≫ (braid (z₁ ⊗ z₂) w₂' ⊗ₘ 𝟙 T) ≫ assoc w₂' (z₁ ⊗ z₂) T ≫
      (𝟙 w₂' ⊗ₘ assoc z₁ z₂ T))) := by
  have h := (Word.transport_isCast f (blkWord (.tensor (.atom (some z₁)) (.atom (some z₂))) (.atom none) (.atom (some T)))).choose
  simp only [blkWord, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, id_tensorHom_id] at h
  rw [braid_hex (z₁ ⊗ z₂) w₁ w₂, braid_hex (z₁ ⊗ z₂) w₁' w₂', tensorHom_id_congr_eq f (tensorObj_assoc z₁ z₂ T)] at h
  jct_norm at h ⊢
  rw [eqToHom_comp_iff] at h
  have h₂ := congrArg (fun x => x ≫ eqToHom (show (w₁' ⊗ w₂') ⊗ ((z₁ ⊗ z₂) ⊗ T) = w₁' ⊗ (w₂' ⊗ (z₁ ⊗ (z₂ ⊗ T))) by
    simp only [tensorObj_assoc])) h
  simp only [Category.assoc, eqToHom_trans] at h₂
  rw [h₂]
  jct_norm

/-! ## §3 Birth, death and inverse -/

/-- **The jump and its reverse cancel**: `J(z₁ z₂ ▷ w₁ w₂) ≫ J(w₁ w₂ ▷ z₁ z₂) = 𝟙` (the block crossings `jumpCross_two_eq_block`, `braid_braid_eq_id`). -/
@[reassoc]
theorem jumpCrossTwo_comp_inv (z₁ z₂ w₁ w₂ T : B) :
    (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫
      assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫
      (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T))) ≫ (assocInv w₁ w₂ (z₁ ⊗ (z₂ ⊗ T)) ≫ assocInv (w₁ ⊗ w₂) z₁ (z₂ ⊗ T) ≫ (braid (w₁ ⊗ w₂) z₁ ⊗ₘ 𝟙 (z₂ ⊗ T)) ≫
      assoc z₁ (w₁ ⊗ w₂) (z₂ ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc w₁ w₂ (z₂ ⊗ T))) ≫
    (𝟙 z₁ ⊗ₘ (assocInv w₁ w₂ (z₂ ⊗ T) ≫ assocInv (w₁ ⊗ w₂) z₂ T ≫ (braid (w₁ ⊗ w₂) z₂ ⊗ₘ 𝟙 T) ≫ assoc z₂ (w₁ ⊗ w₂) T ≫
      (𝟙 z₂ ⊗ₘ assoc w₁ w₂ T))) =
    𝟙 (z₁ ⊗ (z₂ ⊗ (w₁ ⊗ (w₂ ⊗ T)))) := by
  have e1 := jumpCross_two_eq_block z₁ z₂ w₁ w₂ T
  have e2 := jumpCross_two_eq_block w₁ w₂ z₁ z₂ T
  simp only [Category.assoc] at e1 e2 ⊢
  rw [reassoc_of% e1, e2]
  have e : (braid (z₁ ⊗ z₂) (w₁ ⊗ w₂) ⊗ₘ 𝟙 T) ≫ (braid (w₁ ⊗ w₂) (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) = 𝟙 _ := by
    rw [← comp_tensorHom_id, SyllepticMonoidalBicategoryStruct.braid_braid_eq_id, id_tensorHom_id]
  jct_norm
  rw [reassoc_of% e]
  simp only [eqToHom_trans, eqToHom_refl]

/-- **The jumping pair sunk after its jump is the pair sunk before it**: `J ≫ (U_{w₁} ⊗ (U_{w₂} ⊗ sink F T)) = sink F (w₁ ⊗ (w₂ ⊗ T))` (`sink_jump_under_two` on the block crossing, `jumpCross_two_eq_block`); the twin of `jumpCross_two_sink`, which sinks the strands jumped under. -/
@[reassoc]
theorem jumpCrossTwo_sink_pair (z₁ z₂ w₁ w₂ T : B) (F : z₁ ⊗ z₂ ⟶ unitObj B) :
    (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫
      assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫
      (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T))) ≫ (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ (assocInv z₁ z₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) =
    assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ (F ⊗ₘ 𝟙 (w₁ ⊗ (w₂ ⊗ T))) ≫ lunit (w₁ ⊗ (w₂ ⊗ T)) := by
  rw [← Category.assoc, jumpCross_two_eq_block]
  simpa only [Category.assoc] using sink_jump_under_two w₁ w₂ T F

/-- **The two strands born above the pair are the strands born under it, then the pair's jump under them** (the mirror of `jumpUnderStrand_two`, by `jumpCrossTwo_comp_inv`). -/
@[reassoc]
theorem jumpCrossTwo_src_above {w₁ w₂ : B} (S : unitObj B ⟶ w₁ ⊗ w₂) (z₁ z₂ T : B) :
    lunitInv (z₁ ⊗ (z₂ ⊗ T)) ≫ (S ⊗ₘ 𝟙 (z₁ ⊗ (z₂ ⊗ T))) ≫ assoc w₁ w₂ (z₁ ⊗ (z₂ ⊗ T)) =
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (lunitInv T ≫ (S ⊗ₘ 𝟙 T) ≫ assoc w₁ w₂ T))) ≫ (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫
      assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫
      (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T))) := by
  have h := jumpCrossTwo_comp_inv w₁ w₂ z₁ z₂ T
  simp only [Category.assoc] at h
  rw [jumpUnderStrand_two S z₁ z₂ T]
  simp only [Category.assoc]
  rw [h, Category.comp_id]

/-! ## §4 The restless family: nothing below the two pairs -/

/-- **Birth with nothing below**: the pair inserted under the two strands `w₁ w₂` at the bottom (`U_{w₁} ⊗ (r• ≫ (U_{w₂} ⊗ S))`) is its insertion at the top followed by the restless jump `Jr` (`src_jump_top` under `w₁`, `jumpUnderStrand_src_eq_tgt`). -/
@[reassoc]
theorem jumpCrossTwo_restless_src_under {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (w₁ w₂ : B) :
    𝟙 w₁ ⊗ₘ (runitInv w₂ ≫ (𝟙 w₂ ⊗ₘ S)) =
    (lunitInv (w₁ ⊗ w₂) ≫ (S ⊗ₘ 𝟙 (w₁ ⊗ w₂)) ≫ assoc z₁ z₂ (w₁ ⊗ w₂)) ≫ (assocInv z₁ z₂ (w₁ ⊗ w₂) ≫ assocInv (z₁ ⊗ z₂) w₁ w₂ ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 w₂) ≫ assoc w₁ (z₁ ⊗ z₂) w₂ ≫
      (𝟙 w₁ ⊗ₘ assoc z₁ z₂ w₂)) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ w₂ ≫ braid (z₁ ⊗ z₂) w₂)) := by
  rw [src_jump_top S w₂, id_tensorHom_comp, jumpUnderStrand_src_eq_tgt w₁ w₂ S]
  simp only [Category.assoc]

/-- **A restless block letter on the pair passes `Jr`** (`U_{w₁} ⊗ (U_{w₂} ⊗ f)` below, `a• ≫ (f ⊗ U) ≫ a` above; the transport through `jrBlockWord`). -/
@[reassoc]
theorem jumpCrossTwo_restless_pair_block_past {z₁ z₂ z₁' z₂' : B} (f : z₁ ⊗ z₂ ⟶ z₁' ⊗ z₂') (w₁ w₂ : B) :
    (assocInv z₁ z₂ (w₁ ⊗ w₂) ≫ assocInv (z₁ ⊗ z₂) w₁ w₂ ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 w₂) ≫ assoc w₁ (z₁ ⊗ z₂) w₂ ≫
      (𝟙 w₁ ⊗ₘ assoc z₁ z₂ w₂)) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ w₂ ≫ braid (z₁ ⊗ z₂) w₂)) ≫ (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ f)) =
    (assocInv z₁ z₂ (w₁ ⊗ w₂) ≫ (f ⊗ₘ 𝟙 (w₁ ⊗ w₂)) ≫ assoc z₁' z₂' (w₁ ⊗ w₂)) ≫ (assocInv z₁' z₂' (w₁ ⊗ w₂) ≫ assocInv (z₁' ⊗ z₂') w₁ w₂ ≫ (braid (z₁' ⊗ z₂') w₁ ⊗ₘ 𝟙 w₂) ≫ assoc w₁ (z₁' ⊗ z₂') w₂ ≫
      (𝟙 w₁ ⊗ₘ assoc z₁' z₂' w₂)) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁' z₂' w₂ ≫ braid (z₁' ⊗ z₂') w₂)) := by
  have h := (Word.transport_isCast f (jrBlockWord (.atom none) (.atom (some w₁)) (.atom (some w₂)))).choose
  simp only [jrBlockWord, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, id_tensorHom_id] at h
  jct_norm at h ⊢
  rw [h]
  jct_norm

/-- **A box on the pair's lower strand passes `Jr`** (the restless spelling `g ⊗ U_{z₂}` below; the hole at `z₁` of `jrTwoWord`). -/
@[reassoc]
theorem jumpCrossTwo_restless_pair_box_past_fst {z₁ z₁' : B} (g : z₁ ⟶ z₁') (z₂ w₁ w₂ : B) :
    (assocInv z₁ z₂ (w₁ ⊗ w₂) ≫ assocInv (z₁ ⊗ z₂) w₁ w₂ ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 w₂) ≫ assoc w₁ (z₁ ⊗ z₂) w₂ ≫
      (𝟙 w₁ ⊗ₘ assoc z₁ z₂ w₂)) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ w₂ ≫ braid (z₁ ⊗ z₂) w₂)) ≫ (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ (g ⊗ₘ 𝟙 z₂))) =
    (g ⊗ₘ 𝟙 (z₂ ⊗ (w₁ ⊗ w₂))) ≫ (assocInv z₁' z₂ (w₁ ⊗ w₂) ≫ assocInv (z₁' ⊗ z₂) w₁ w₂ ≫ (braid (z₁' ⊗ z₂) w₁ ⊗ₘ 𝟙 w₂) ≫ assoc w₁ (z₁' ⊗ z₂) w₂ ≫
      (𝟙 w₁ ⊗ₘ assoc z₁' z₂ w₂)) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁' z₂ w₂ ≫ braid (z₁' ⊗ z₂) w₂)) := by
  have h := (Word.transport_isCast g (jrTwoWord (.atom none) (.atom (some z₂)) (.atom (some w₁)) (.atom (some w₂)))).choose
  simp only [jrTwoWord, jcWord, jcTopWord, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, id_tensorHom_id] at h
  simpa only [Category.assoc] using h.symm

/-- **A block letter on the two jumped strands passes `Jr`** (restless `U_{z₁} ⊗ (U_{z₂} ⊗ f)` above the pair, `a• ≫ (f ⊗ U) ≫ a` with the pair as rest below; the braid's naturality `braid_natural_id_fst` as the transport through `.braid`, split by `braid_hex`). -/
@[reassoc]
theorem jumpCrossTwo_restless_under_block_past (z₁ z₂ : B) {w₁ w₂ w₁' w₂' : B} (f : w₁ ⊗ w₂ ⟶ w₁' ⊗ w₂') :
    (assocInv z₁ z₂ (w₁ ⊗ w₂) ≫ assocInv (z₁ ⊗ z₂) w₁ w₂ ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 w₂) ≫ assoc w₁ (z₁ ⊗ z₂) w₂ ≫
      (𝟙 w₁ ⊗ₘ assoc z₁ z₂ w₂)) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ w₂ ≫ braid (z₁ ⊗ z₂) w₂)) ≫ (assocInv w₁ w₂ (z₁ ⊗ z₂) ≫ (f ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ assoc w₁' w₂' (z₁ ⊗ z₂)) =
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ f)) ≫ (assocInv z₁ z₂ (w₁' ⊗ w₂') ≫ assocInv (z₁ ⊗ z₂) w₁' w₂' ≫ (braid (z₁ ⊗ z₂) w₁' ⊗ₘ 𝟙 w₂') ≫ assoc w₁' (z₁ ⊗ z₂) w₂' ≫
      (𝟙 w₁' ⊗ₘ assoc z₁ z₂ w₂')) ≫ (𝟙 w₁' ⊗ₘ (assocInv z₁ z₂ w₂' ≫ braid (z₁ ⊗ z₂) w₂')) := by
  have h := (Word.transport_isCast f (.braid (.tensor (.atom (some z₁)) (.atom (some z₂))) (.atom none))).choose
  simp only [Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, id_tensorHom_id] at h
  rw [braid_hex (z₁ ⊗ z₂) w₁ w₂, braid_hex (z₁ ⊗ z₂) w₁' w₂'] at h
  jct_norm at h ⊢
  rw [eqToHom_comp_iff] at h
  have h₂ := congrArg (fun x => x ≫ eqToHom (show (w₁' ⊗ w₂') ⊗ (z₁ ⊗ z₂) = w₁' ⊗ (w₂' ⊗ (z₁ ⊗ z₂)) by
    simp only [tensorObj_assoc])) h
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h₂
  rw [h₂]
  jct_norm

/-- **A box on the first jumped strand passes `Jr`** (the hole at `w₁` of `jrTwoWord`). -/
@[reassoc]
theorem jumpCrossTwo_restless_under_box_past_fst (z₁ z₂ : B) {w₁ w₁' : B} (g : w₁ ⟶ w₁') (w₂ : B) :
    (assocInv z₁ z₂ (w₁ ⊗ w₂) ≫ assocInv (z₁ ⊗ z₂) w₁ w₂ ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 w₂) ≫ assoc w₁ (z₁ ⊗ z₂) w₂ ≫
      (𝟙 w₁ ⊗ₘ assoc z₁ z₂ w₂)) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ w₂ ≫ braid (z₁ ⊗ z₂) w₂)) ≫ (g ⊗ₘ 𝟙 (w₂ ⊗ (z₁ ⊗ z₂))) =
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (g ⊗ₘ 𝟙 w₂))) ≫ (assocInv z₁ z₂ (w₁' ⊗ w₂) ≫ assocInv (z₁ ⊗ z₂) w₁' w₂ ≫ (braid (z₁ ⊗ z₂) w₁' ⊗ₘ 𝟙 w₂) ≫ assoc w₁' (z₁ ⊗ z₂) w₂ ≫
      (𝟙 w₁' ⊗ₘ assoc z₁ z₂ w₂)) ≫ (𝟙 w₁' ⊗ₘ (assocInv z₁ z₂ w₂ ≫ braid (z₁ ⊗ z₂) w₂)) := by
  have h := (Word.transport_isCast g (jrTwoWord (.atom (some z₁)) (.atom (some z₂)) (.atom none) (.atom (some w₂)))).choose
  simp only [jrTwoWord, jcWord, jcTopWord, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, id_tensorHom_id] at h
  simpa only [Category.assoc] using h.symm

/-- **A pair born at the bottom under both pairs turns `Jr` into `J`**: the bottom insertion `r• ≫ (U ⊗ S')` on the last strand, spelled under `w₁ w₂ z₁` (the pair below) or under `z₁ z₂ w₁` (the pair above), passes the restless jump, which acquires the new pair as its rest (the transport of `S'` through the jump word with the rest as its hole, the unit casts `tensorHom_id_unit_eq`). -/
@[reassoc]
theorem jumpCrossTwo_restless_insert (z₁ z₂ w₁ w₂ : B) {T' : B} (S' : unitObj B ⟶ T') :
    (assocInv z₁ z₂ (w₁ ⊗ w₂) ≫ assocInv (z₁ ⊗ z₂) w₁ w₂ ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 w₂) ≫ assoc w₁ (z₁ ⊗ z₂) w₂ ≫
      (𝟙 w₁ ⊗ₘ assoc z₁ z₂ w₂)) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ w₂ ≫ braid (z₁ ⊗ z₂) w₂)) ≫ (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ (𝟙 z₁ ⊗ₘ (runitInv z₂ ≫ (𝟙 z₂ ⊗ₘ S'))))) =
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ (runitInv w₂ ≫ (𝟙 w₂ ⊗ₘ S'))))) ≫ (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T')) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T') ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T')) ≫
      assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T') ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T'))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T') ≫ assocInv (z₁ ⊗ z₂) w₂ T' ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T') ≫ assoc w₂ (z₁ ⊗ z₂) T' ≫
      (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T'))) := by
  have h := (Word.transport_isCast S' (jcTwoWord (.atom (some z₁)) (.atom (some z₂)) (.atom (some w₁)) (.atom (some w₂)) (.atom none))).choose
  simp only [jcTwoWord, jcWord, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom] at h
  rw [tensorHom_id_congr_eq (braid (z₁ ⊗ z₂) w₁) (tensorObj_unit w₂)] at h
  simp only [tensorHom_id_unit_eq] at h
  jct_norm at h ⊢
  rw [h]
  jct_norm


/-! ## The restless sink-pair: the two-letter jump absorbed by the sink (UGROUP4, 2026-10-31; the lcp1 KIND-DIFF heads)

The restless twin of `jumpCrossTwo_sink_pair`: a sink `F` on the pair `(z₁, z₂)` that has jumped under the last two strands `w₁, w₂`
(nothing below) is the sink above `w₁ ⊗ w₂`. The lcp1 heads `Ed past E6` (`Sq/Lcp1s1BStep91` head1, `Sq/Lcp1s1BStep87` head4) spell
the `E6` sink both ways. -/

/-- **Restless sink-pair**: the restless two-letter jump of the pair `(z₁, z₂)` under `w₁, w₂` followed by the sink `F` at the bottom
(`(𝟙 w₂ ⊗ₘ F) ≫ runit w₂` under `w₁`) is the sink `F` above the rest `w₁ ⊗ w₂`. Cores: the fold of the two crossings into the block
crossing `braid (z₁ ⊗ z₂) (w₁ ⊗ w₂)` (the hexagon `isCast_hexRVar₁`, the core of the landed `jumpPair_two_eq_block_last`) and the sink's
braid slide, the strict naturality `braid_natural_id_snd F` with the unit braid `braid_unit_fst`. -/
@[reassoc]
theorem jumpCrossTwo_restless_sink_pair (z₁ z₂ w₁ w₂ : B) (F : z₁ ⊗ z₂ ⟶ unitObj B) :
    (assocInv z₁ z₂ (w₁ ⊗ w₂) ≫ assocInv (z₁ ⊗ z₂) w₁ w₂ ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 w₂) ≫ assoc w₁ (z₁ ⊗ z₂) w₂ ≫
      (𝟙 w₁ ⊗ₘ assoc z₁ z₂ w₂)) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ w₂ ≫ braid (z₁ ⊗ z₂) w₂)) ≫ (𝟙 w₁ ⊗ₘ ((𝟙 w₂ ⊗ₘ F) ≫ runit w₂)) =
    assocInv z₁ z₂ (w₁ ⊗ w₂) ≫ (F ⊗ₘ 𝟙 (w₁ ⊗ w₂)) ≫ lunit (w₁ ⊗ w₂) := by
  have hb : (F ⊗ₘ 𝟙 (w₁ ⊗ w₂)) ≫ lunit (w₁ ⊗ w₂) =
      braid (z₁ ⊗ z₂) (w₁ ⊗ w₂) ≫ (𝟙 (w₁ ⊗ w₂) ⊗ₘ F) ≫ runit (w₁ ⊗ w₂) := by
    rw [← Category.assoc, ← braid_natural_id_snd F, braid_unit_fst]
    jct_norm
  rw [hb, (isCast_hexRVar₁ (z₁ ⊗ z₂) w₁ w₂).choose]
  jct_norm

end

end Cattrace.MonoidalBicategory
