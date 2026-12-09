import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.PaperWord
import Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores

/-!
# The core-instance encoding kit, layer P (module 2): the bubbles are block braids, the event passes a strand

`bubbleUp`/`bubbleDown` are the block braidings between the strict casts (the strict hexagons `hexR_src_eq_tgt`/`hexS_src_eq_tgt`),
and QS.2 in the kit's form: `placedCell_bubble`. Node `lem_necklace_sigma_core_instance_kit`; contract kit/INTERFACE.md v4.1.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
  Cattrace.BraidedMonoidalBicategory
open scoped Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### Piece 4c — the bubbles are block braids (the strict hexagons) and the event passes a strand (QS.2) -/

/-! The strict hexagons solved for the braiding are the library's `braid_hex` (a strand crossing a block on the right) and
`braid_hex_fst` (`Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores`), used below. -/

/-- `bubbleUp` is the block braiding `braid (obj s) (tensorStrands block)`, whiskered by the rest, between the strict casts. -/
theorem bubbleUp_eq (obj : Strand m → B) (s : Strand m) : ∀ (block rest : List (Strand m)),
    bubbleUp obj s block rest =
      eqToHom ((congrArg (obj s ⊗ ·) (tensorStrands_append obj block rest)).trans (tensorObj_assoc _ _ _).symm) ≫
        (braid (obj s) (tensorStrands obj block) ⊗ₘ 𝟙 (tensorStrands obj rest)) ≫
        eqToHom ((tensorObj_assoc _ _ _).trans (tensorStrands_append obj block (s :: rest)).symm)
  | [], rest => by
    simp only [bubbleUp]
    erw [braid_unit_snd, eqToHom_tensorHom_id]
    fuse_casts
    all_goals rfl
  | y :: block, rest => by
    rw [bubbleUp, bubbleUp_eq obj s block rest]
    erw [braid_hex (obj s) (obj y) (tensorStrands obj block)]
    dsimp only [letterCell]
    erw [tensorHom_id_congr (braid (obj s) (obj y)) (tensorStrands_append obj block rest)]
    cast_normalize
    all_goals rfl

/-- `bubbleDown` is the block braiding `braid (tensorStrands block) (obj s)`, whiskered by the rest, between the strict casts. -/
theorem bubbleDown_eq (obj : Strand m → B) (s : Strand m) : ∀ (block rest : List (Strand m)),
    bubbleDown obj s block rest =
      eqToHom ((tensorStrands_append obj block (s :: rest)).trans (tensorObj_assoc _ _ _).symm) ≫
        (braid (tensorStrands obj block) (obj s) ⊗ₘ 𝟙 (tensorStrands obj rest)) ≫
        eqToHom ((tensorObj_assoc _ _ _).trans (congrArg (obj s ⊗ ·) (tensorStrands_append obj block rest)).symm)
  | [], rest => by
    simp only [bubbleDown]
    erw [braid_unit_fst, eqToHom_tensorHom_id]
    fuse_casts
    all_goals rfl
  | y :: block, rest => by
    rw [bubbleDown, bubbleDown_eq obj s block rest]
    erw [braid_hex_fst (obj y) (tensorStrands obj block) (obj s)]
    dsimp only [letterCell]
    erw [tensorHom_id_congr (braid (obj y) (obj s)) (tensorStrands_append obj block rest)]
    cast_normalize
    all_goals rfl


/-! ### Piece 4d — the event passes a strand (QS.2), the depth lemma, `toChain_eval` -/

/-- QS.2 whiskered: a strand `X` crossing the block `I`, then `g : I ⟶ O` with `X` above, then `X` crossing back down, is `g`
under `X` — `braid_natural_id_fst`, `braid_braid_eq_id`, with the strict associators as casts. -/
@[reassoc]
theorem braid_whisker_natural (X I O R : B) (g : I ⟶ O) :
    (braid X I ⊗ₘ 𝟙 R) ≫ eqToHom (tensorObj_assoc I X R) ≫ (g ⊗ₘ 𝟙 (X ⊗ R)) ≫ eqToHom (tensorObj_assoc O X R).symm ≫
        (braid O X ⊗ₘ 𝟙 R) =
      eqToHom (tensorObj_assoc X I R) ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 R)) ≫ eqToHom (tensorObj_assoc X O R).symm := by
  have h : (braid X I ⊗ₘ 𝟙 R) ≫
      (eqToHom (tensorObj_assoc I X R) ≫ (g ⊗ₘ 𝟙 (X ⊗ R)) ≫ eqToHom (tensorObj_assoc O X R).symm) ≫ (braid O X ⊗ₘ 𝟙 R) =
      eqToHom (tensorObj_assoc X I R) ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 R)) ≫ eqToHom (tensorObj_assoc X O R).symm := by
    rw [← tensorHom_id_id_assoc, ← comp_tensorHom_id, ← comp_tensorHom_id, ← Category.assoc (braid X I),
      ← braid_natural_id_fst g, Category.assoc ((𝟙 X ⊗ₘ g)), SyllepticMonoidalBicategoryStruct.braid_braid_eq_id, Category.comp_id,
      id_tensorHom_id_assoc]
  simpa only [Category.assoc] using h

/-- The event passes the strand `s` (QS.2 in the kit's form): bubbling `s` up past the inputs, the event at the bottom under
`s :: rest`, and `s` bubbled down past the outputs, is the event under `rest` whiskered by `s` (`bubbleUp_eq`, `bubbleDown_eq`
and `braid_whisker_natural`). -/
@[reassoc]
theorem placedCell_bubble (obj : Strand m → B) (s : Strand m) {ins outs : List (Strand m)}
    (c : paperObj obj ins ⟶ paperObj obj outs) (rest : List (Strand m)) :
    bubbleUp obj s ins rest ≫ placedCell obj c (s :: rest) ≫ bubbleDown obj s outs rest =
      (𝟙 (obj s) ⊗ₘ placedCell obj c rest :
        obj s ⊗ tensorStrands obj (ins ++ rest) ⟶ obj s ⊗ tensorStrands obj (outs ++ rest)) := by
  rw [bubbleUp_eq, bubbleDown_eq]
  dsimp only [placedCell]
  generalize (eqToHom (paperObj_eq_tensorStrands obj ins).symm ≫ c ≫ eqToHom (paperObj_eq_tensorStrands obj outs)) = g
  cast_normalize
  erw [braid_whisker_natural_assoc (obj s) (tensorStrands obj ins) (tensorStrands obj outs) (tensorStrands obj rest) g]
  cast_normalize
  all_goals rfl

/-- `placedCell_bubble` in the shape `rotDown`/`rotUp` produce (the outer factors `A`, `B` are the wrappers' whiskers). -/
theorem placedCell_bubble_mid (obj : Strand m → B) (s : Strand m) {ins outs : List (Strand m)}
    (c : paperObj obj ins ⟶ paperObj obj outs) (rest : List (Strand m)) {X Y : B}
    (A : X ⟶ tensorStrands obj (s :: (ins ++ rest))) (Bc : tensorStrands obj (s :: (outs ++ rest)) ⟶ Y) :
    (A ≫ bubbleUp obj s ins rest) ≫ placedCell obj c (s :: rest) ≫ (bubbleDown obj s outs rest ≫ Bc) =
      A ≫ (𝟙 (obj s) ⊗ₘ placedCell obj c rest :
        obj s ⊗ tensorStrands obj (ins ++ rest) ⟶ obj s ⊗ tensorStrands obj (outs ++ rest)) ≫ Bc := by
  simp only [Category.assoc]
  rw [placedCell_bubble_assoc]
  rfl

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
