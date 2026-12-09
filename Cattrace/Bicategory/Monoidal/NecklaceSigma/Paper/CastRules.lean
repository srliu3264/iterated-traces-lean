import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.PaperWord
import Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores

/-!
# The core-instance encoding kit, v4.2: the two cast rules of the hand side (`cast_normalize_open`)

After `cast_normalize`, a core's hand-side equation can leave two whisker shapes the normalization does not rewrite (G1 hand LC's left core,
19 hand words; V4_2_NOTES item 18): (R1) a whisker by a TENSOR OF IDENTITIES, `𝟙 (X ⊗ Y) ⊗ₘ f`, where the paper words nest per strand
(`whiskerNest`: `𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ f)`) — Gray's `tensorHom_assoc` at identities; (R2) a UNIT inside a whisker object, `f ⊗ₘ 𝟙 (unitObj B ⊗ X)` and
its three mirrors (from the openings of composites such as `T`, `T*`), where the paper has `f ⊗ₘ 𝟙 X` — `tensorHom_id_congr`/`id_tensorHom_congr`
at `unit_tensorObj`/`tensorObj_unit`; and (R2') the unit one level down, `f ⊗ₘ 𝟙 (A ⊗ (unitObj B ⊗ X))`. `cast_normalize_rules` is the pass applying
them by `erw` (the seams are definitional, not syntactic); `cast_normalize_open` runs it around `cast_normalize`, which fuses the casts the rules
introduce. The landed `cast_normalize` is unchanged. R1 is also layer W's own seam between a block lifting layer `𝟙 (paperObj obj X) ⊗ₘ -` and the
word's per-strand whiskers. R1 is the library's `id_id_tensorHom_eq` (JumpCross; rule 5: cited, not restated). The four statements R2a–d and their proofs are G1 hand
LC's (kit_p/CASTRULES_TEXTS.md 7948b3d7, by text protocol); R2e–f are RA's. Node `lem_necklace_sigma_core_instance_kit`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! (R1) is the library's `id_id_tensorHom_eq P S ψ : 𝟙 (P ⊗ S) ⊗ₘ ψ = eqToHom (tensorObj_assoc P S Y) ≫ (𝟙 P ⊗ₘ (𝟙 S ⊗ₘ ψ)) ≫
eqToHom (tensorObj_assoc P S Y').symm` (NecklaceSigma/JumpCross; `id_tensorObj_tensorHom_eq` in DepthCores is the same fact), cited below. -/

/-- A unit on the left inside a right-whisker object is erased between the unit casts. -/
theorem tensorHom_id_unitLeft {Z Z' : B} (f : Z ⟶ Z') (X : B) :
    f ⊗ₘ 𝟙 (unitObj B ⊗ X) = eqToHom (congrArg (Z ⊗ ·) (unit_tensorObj X).symm).symm ≫ (f ⊗ₘ 𝟙 X) ≫
      eqToHom (congrArg (Z' ⊗ ·) (unit_tensorObj X).symm) := by
  have h := tensorHom_id_congr f (unit_tensorObj X)
  simpa using h

/-- A unit on the right inside a right-whisker object. -/
theorem tensorHom_id_unitRight {Z Z' : B} (f : Z ⟶ Z') (X : B) :
    f ⊗ₘ 𝟙 (X ⊗ unitObj B) = eqToHom (congrArg (Z ⊗ ·) (tensorObj_unit X).symm).symm ≫ (f ⊗ₘ 𝟙 X) ≫
      eqToHom (congrArg (Z' ⊗ ·) (tensorObj_unit X).symm) := by
  have h := tensorHom_id_congr f (tensorObj_unit X)
  simpa using h

/-- A unit on the left inside a left-whisker object. -/
theorem id_unitLeft_tensorHom (X : B) {Z Z' : B} (f : Z ⟶ Z') :
    𝟙 (unitObj B ⊗ X) ⊗ₘ f = eqToHom (congrArg (· ⊗ Z) (unit_tensorObj X).symm).symm ≫ (𝟙 X ⊗ₘ f) ≫
      eqToHom (congrArg (· ⊗ Z') (unit_tensorObj X).symm) := by
  have h := id_tensorHom_congr f (unit_tensorObj X)
  simpa using h

/-- A unit on the right inside a left-whisker object. -/
theorem id_unitRight_tensorHom (X : B) {Z Z' : B} (f : Z ⟶ Z') :
    𝟙 (X ⊗ unitObj B) ⊗ₘ f = eqToHom (congrArg (· ⊗ Z) (tensorObj_unit X).symm).symm ≫ (𝟙 X ⊗ₘ f) ≫
      eqToHom (congrArg (· ⊗ Z') (tensorObj_unit X).symm) := by
  have h := id_tensorHom_congr f (tensorObj_unit X)
  simpa using h

/-- (R2e) A unit one level down inside a right-whisker object, `f ⊗ₘ 𝟙 (A ⊗ (unitObj B ⊗ X))` (LC's hand atoms `… ⊗ₘ 𝟙 (A ⊗ unitObj B ⊗ X)`). -/
theorem tensorHom_id_unitMid {Z Z' : B} (f : Z ⟶ Z') (A X : B) :
    f ⊗ₘ 𝟙 (A ⊗ (unitObj B ⊗ X)) = eqToHom (congrArg (Z ⊗ ·) (congrArg (A ⊗ ·) (unit_tensorObj X)).symm).symm ≫ (f ⊗ₘ 𝟙 (A ⊗ X)) ≫
      eqToHom (congrArg (Z' ⊗ ·) (congrArg (A ⊗ ·) (unit_tensorObj X)).symm) := by
  have h := tensorHom_id_congr f (congrArg (A ⊗ ·) (unit_tensorObj X))
  simpa using h

/-- (R2f) A unit one level down inside a left-whisker object. -/
theorem id_unitMid_tensorHom (A X : B) {Z Z' : B} (f : Z ⟶ Z') :
    𝟙 (A ⊗ (unitObj B ⊗ X)) ⊗ₘ f = eqToHom (congrArg (· ⊗ Z) (congrArg (A ⊗ ·) (unit_tensorObj X)).symm).symm ≫ (𝟙 (A ⊗ X) ⊗ₘ f) ≫
      eqToHom (congrArg (· ⊗ Z') (congrArg (A ⊗ ·) (unit_tensorObj X)).symm) := by
  have h := id_tensorHom_congr f (congrArg (A ⊗ ·) (unit_tensorObj X))
  simpa using h

/-- The pass: R1, R2a–f by `erw` (the seams are definitional, not syntactic), the casts re-associated. -/
macro "cast_normalize_rules" : tactic =>
  `(tactic| (repeat erw [Category.assoc]
             repeat erw [id_id_tensorHom_eq]
             repeat erw [tensorHom_id_unitLeft]
             repeat erw [tensorHom_id_unitRight]
             repeat erw [id_unitLeft_tensorHom]
             repeat erw [id_unitRight_tensorHom]
             repeat erw [tensorHom_id_unitMid]
             repeat erw [id_unitMid_tensorHom]
             repeat erw [Category.assoc]))

/-- `cast_normalize` for the hand side: the rules before and after one normalization pass, then the full normalization, then a
DEFAULT-transparency `rfl` (G1 LC: after the kit's pass the two sides of a hand equation differ only by datum-spelling seams such as
`d.lowerDatum.dual` vs `d.dual`, definitional through `toShadowDatum` and invisible to the macros' reducible `erw`). -/
macro "cast_normalize_open" : tactic =>
  `(tactic| (cast_normalize_rules
             cast_normalize_pass
             cast_normalize_rules
             cast_normalize
             try rfl))

/-! ### Round 3 (V4_2_NOTES item 31): the re-association pass (R3, G1 LC's texts, CASTRULES_TEXTS_R3.md 88b83578), the guarded bundle split
(R4), the braid expansion (R5), and the hand-side entry point `cast_normalize_hand`. -/

/-- A left-nested whisker object re-associated to the paper's right nesting, between the strict associator casts. -/
theorem tensorHom_id_assocObj {Z Z' : B} (f : Z ⟶ Z') (X Y W : B) :
    f ⊗ₘ 𝟙 ((X ⊗ Y) ⊗ W) = eqToHom (congrArg (Z ⊗ ·) (tensorObj_assoc X Y W).symm).symm ≫ (f ⊗ₘ 𝟙 (X ⊗ (Y ⊗ W))) ≫
      eqToHom (congrArg (Z' ⊗ ·) (tensorObj_assoc X Y W).symm) := by
  have h := tensorHom_id_congr f (tensorObj_assoc X Y W)
  simpa using h

/-- The mirror: a left-nested object on the left of the whisker. -/
theorem id_assocObj_tensorHom (X Y W : B) {Z Z' : B} (f : Z ⟶ Z') :
    𝟙 ((X ⊗ Y) ⊗ W) ⊗ₘ f = eqToHom (congrArg (· ⊗ Z) (tensorObj_assoc X Y W).symm).symm ≫ (𝟙 (X ⊗ (Y ⊗ W)) ⊗ₘ f) ≫
      eqToHom (congrArg (· ⊗ Z') (tensorObj_assoc X Y W).symm) := by
  have h := id_tensorHom_congr f (tensorObj_assoc X Y W)
  simpa using h

/-- One level down: the left-nested object is the second factor of the whisker object. -/
theorem tensorHom_id_assocObjMid {Z Z' : B} (f : Z ⟶ Z') (A X Y W : B) :
    f ⊗ₘ 𝟙 (A ⊗ ((X ⊗ Y) ⊗ W)) =
      eqToHom (congrArg (Z ⊗ ·) (congrArg (A ⊗ ·) (tensorObj_assoc X Y W)).symm).symm ≫ (f ⊗ₘ 𝟙 (A ⊗ (X ⊗ (Y ⊗ W)))) ≫
        eqToHom (congrArg (Z' ⊗ ·) (congrArg (A ⊗ ·) (tensorObj_assoc X Y W)).symm) := by
  have h := tensorHom_id_congr f (congrArg (A ⊗ ·) (tensorObj_assoc X Y W))
  simpa using h

/-- One level down, on the left of the whisker. -/
theorem id_assocObjMid_tensorHom (A X Y W : B) {Z Z' : B} (f : Z ⟶ Z') :
    𝟙 (A ⊗ ((X ⊗ Y) ⊗ W)) ⊗ₘ f =
      eqToHom (congrArg (· ⊗ Z) (congrArg (A ⊗ ·) (tensorObj_assoc X Y W)).symm).symm ≫ (𝟙 (A ⊗ (X ⊗ (Y ⊗ W))) ⊗ₘ f) ≫
        eqToHom (congrArg (· ⊗ Z') (congrArg (A ⊗ ·) (tensorObj_assoc X Y W)).symm) := by
  have h := id_tensorHom_congr f (congrArg (A ⊗ ·) (tensorObj_assoc X Y W))
  simpa using h

/-- (R4, guarded) A tensor of two right-whiskered cells is the composite of the two, first factor first (`tensorHom_eq_comp` at this shape;
the shape, with both factors syntactically non-identities, keeps `repeat erw` from looping on `f ⊗ₘ 𝟙 Y`). The sink bundle `f ⊗ₘ g` with
`f g : _ ⟶ unitObj B` has no loop-free pattern: the emitter rewrites it ONCE by `erw [tensorHom_eq_comp f g]` with `f` and `g` explicit, before
`cast_normalize_hand`. -/
theorem tensorHom_id_tensorHom_id_eq_comp {X X' Y Y' : B} (a : X ⟶ X') (P : B) (b : Y ⟶ Y') (Q : B) :
    (a ⊗ₘ 𝟙 P) ⊗ₘ (b ⊗ₘ 𝟙 Q) = ((a ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (Y ⊗ Q)) ≫ (𝟙 (X' ⊗ P) ⊗ₘ (b ⊗ₘ 𝟙 Q)) :=
  tensorHom_eq_comp _ _

/-- The re-association pass (R3): whisker objects towards the paper's right nesting, the casts re-associated. -/
macro "assoc_obj_pass" : tactic =>
  `(tactic| (repeat erw [tensorHom_id_assocObj]
             repeat erw [id_assocObj_tensorHom]
             repeat erw [tensorHom_id_assocObjMid]
             repeat erw [id_assocObjMid_tensorHom]
             repeat erw [Category.assoc]))

/-- (R5) Block braids expanded to adjacent crossings by the hexagons as 1-cell equations (`braid_hex`, `braid_hex_fst`, DepthCores); a
`cyclicShift` or other named composite is unfolded by the emitter first. -/
macro "braid_expand_pass" : tactic =>
  `(tactic| (repeat erw [braid_hex]
             repeat erw [braid_hex_fst]
             repeat erw [Category.assoc]))

/-- The hand-side entry point: the guarded bundle split FIRST (before any distribution opens a factor), the braid expansion, then the
rules and the re-association around the normalization passes, the full normalization, and the default-transparency `rfl`. -/
macro "cast_normalize_hand" : tactic =>
  `(tactic| (repeat erw [tensorHom_id_tensorHom_id_eq_comp]
             braid_expand_pass
             cast_normalize_rules
             assoc_obj_pass
             cast_normalize_pass
             cast_normalize_rules
             assoc_obj_pass
             cast_normalize
             try rfl))

/-! ### Round 4 (V4_2_NOTES item 64, G1 LC's finding 2026-11-18): the ONE-PASS fuse. `cast_normalize_pass`'s lemma list and the cast-fusing
lemmas (`eqToHom_trans`, `eqToHom_trans_assoc`, `eqToHom_refl`, `Category.id_comp`, `Category.comp_id`) run ONCE by `simp only` instead of the
`repeat erw` passes: on the route-R box-fused text equations the simp alone closes the goal (31.8 s → 5.1 s on LC's W12); the old macros stay as
the fallback. The hand side adds the CastRules rules (R2a–d, the Mid pair, R3) to the same simp set after the guarded bundle split and the braid
expansion, `cast_normalize_hand` as fallback (the datum-spelling seams stop `simp`'s `eqToHom_trans`). -/

/-- The one-pass fuse: `cast_normalize_pass`'s lemmas plus the cast fusion, as one `simp only`. -/
macro "cast_fuse_pass" : tactic =>
  `(tactic| simp only [Category.assoc, assocInv_eqToHom, assoc_eqToHom, lunitInv_eqToHom, lunit_eqToHom, runitInv_eqToHom, runit_eqToHom,
      id_tensorHom_comp, comp_tensorHom_id, id_tensorHom_eqToHom, eqToHom_tensorHom_id, id_tensorHom_id, tensorHom_id_id_assoc,
      id_tensorHom_id_assoc, tensorHom_id_unit_eq, id_tensorHom_unit, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Category.comp_id])

/-- `cast_normalize`, fast: the one-pass fuse first (it closes the route-R text equations by itself), the full normalization as fallback. -/
macro "cast_normalize_fast" : tactic =>
  `(tactic| (try cast_fuse_pass
             first | done | cast_normalize))

/-- `cast_normalize_hand`, fast: the guarded bundle split, the braid expansion, the one-pass fuse WITH the CastRules rules (R2a–d, the Mid
pair, R3), then `rfl` at default transparency or the full hand normalization as fallback. -/
macro "cast_normalize_hand_fast" : tactic =>
  `(tactic| (repeat erw [tensorHom_id_tensorHom_id_eq_comp]
             braid_expand_pass
             try simp only [Category.assoc, assocInv_eqToHom, assoc_eqToHom, lunitInv_eqToHom, lunit_eqToHom, runitInv_eqToHom, runit_eqToHom,
               id_tensorHom_comp, comp_tensorHom_id, id_tensorHom_eqToHom, eqToHom_tensorHom_id, id_tensorHom_id, tensorHom_id_id_assoc,
               id_tensorHom_id_assoc, tensorHom_id_unit_eq, id_tensorHom_unit, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
               Category.id_comp, Category.comp_id, id_id_tensorHom_eq, tensorHom_id_unitLeft, tensorHom_id_unitRight, id_unitLeft_tensorHom,
               id_unitRight_tensorHom, tensorHom_id_unitMid, id_unitMid_tensorHom, tensorHom_id_assocObj, id_assocObj_tensorHom,
               tensorHom_id_assocObjMid, id_assocObjMid_tensorHom]
             first | done | rfl | cast_normalize_hand))

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
