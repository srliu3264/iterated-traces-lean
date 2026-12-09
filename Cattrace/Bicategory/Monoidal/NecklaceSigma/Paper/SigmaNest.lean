import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.SigmaConj
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.PaperDepth
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport

/-!
# The core-instance encoding kit, layer W (module 4d): the nest and gap engine (W4d) — TEXT, compiles after the green

A landed brick sits under `tlComp₂₂` layers (the strands below both letters) and its upper letter under gap strands (the strands between
the two footprints). Both are moved out as braid words onto the standard layout: a `tlComp₂₂ Z` layer is `blockInterchange (𝟙 Z ⊗ₘ f) k` up to
casts ((D-ii), `blockInterchange_castConj_tensorLeft`; the tensorator casts of the layer by the library's `tlComp₂₂_castConj_tlWhisk`, HEqTransport), the strand `Z` then passes `f` by the depth lemma of a one-strand letter
(`rotDown`/`rotUp` are braid words) and joins the gap by (D-iii) (`blockInterchange_castConj_tensorHom_id_id_tensorHom`); a letter under the
gap `G` is its `placedCell` at the bottom between the rotations `gapForm` (`Letter.depth_eq`), and `gapForm_cons` absorbs one more strand.
Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {m : ℕ}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### The (D) moves of `blockInterchange` in the cast-conjugation calculus -/

/-- (D-ii): `𝟙 Z ⊗ₘ Σ_{f,k}` (the 2-cell tensor, between the associator casts) is `Σ_{𝟙 Z ⊗ₘ f, k}`. -/
theorem blockInterchange_castConj_tensorLeft (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    CastConj (blockInterchange (𝟙 Z ⊗ₘ f) k).hom
      ((eqToHom (tensorObj_assoc Z X Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (blockInterchange f k).hom)) ▷
        eqToHom (tensorObj_assoc Z X' Y').symm) :=
  ⟨id_tensorHom_interchanger_tgt_eq Z f k, (id_tensorHom_interchanger_src_eq Z f k).symm,
    id_tensorHom_blockInterchange_eqToHom_conj Z f k⟩

/-- (D-iii): `Σ_{f ⊗ₘ 𝟙 Z, k}` (between the associator casts) is `Σ_{f, 𝟙 Z ⊗ₘ k}`: a strand between the two letters moves from the lower
letter's side to the upper letter's. -/
theorem blockInterchange_castConj_tensorHom_id_id_tensorHom {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    CastConj (blockInterchange f (𝟙 Z ⊗ₘ k)).hom
      ((eqToHom (tensorObj_assoc X Z Y).symm ◁ (blockInterchange (f ⊗ₘ 𝟙 Z) k).hom) ▷ eqToHom (tensorObj_assoc X' Z Y')) :=
  ⟨interchanger_tensorHom_id_id_tensorHom_tgt_eq f Z k, (interchanger_tensorHom_id_id_tensorHom_src_eq f Z k).symm,
    blockInterchange_tensorHom_id_id_tensorHom_eqToHom_conj f Z k⟩

/-- **One nest layer.** `tlComp₂₂ Z (Σ_{f,k})`, between the associator casts, is `Σ_{𝟙 Z ⊗ₘ f, k}`. -/
theorem tlComp₂₂_blockInterchange_castConj (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    CastConj (blockInterchange (𝟙 Z ⊗ₘ f) k).hom
      ((eqToHom (tensorObj_assoc Z X Y) ◁ (tlComp₂₂ Z (blockInterchange f k)).hom) ▷ eqToHom (tensorObj_assoc Z X' Y').symm) :=
  (((tlComp₂₂_castConj_tlWhisk Z (blockInterchange f k)).whiskerLeft _).whiskerRight _).trans
    (blockInterchange_castConj_tensorLeft Z f k)

/-! ### The gap form of a letter: its `placedCell` at the bottom between the rotations -/

/-- A letter's cell under the gap strands `G` (and above the rest `ρ₀`), as a cell on the arrangement: the rotations are braid words. -/
def gapForm (obj : Strand m → B) (G : List (Strand m)) {ins outs : List (Strand m)} (c : paperObj obj ins ⟶ paperObj obj outs)
    (ρ₀ : List (Strand m)) : tensorStrands obj (G ++ ins ++ ρ₀) ⟶ tensorStrands obj (G ++ outs ++ ρ₀) :=
  rotDown obj G ins ρ₀ ≫ placedCell obj c (G ++ ρ₀) ≫ rotUp obj G outs ρ₀

/-- A letter under `lower` is its gap form (`Letter.depth_eq`). -/
theorem Letter.eval_eq_gapForm {obj : Strand m → B} {ins outs : List (Strand m)} {c : paperObj obj ins ⟶ paperObj obj outs}
    {σ τ : List (Strand m)} (l : Letter obj ins outs c σ τ) :
    l.eval = eqToHom ((paperObj_eq_tensorStrands obj σ).trans (congrArg (tensorStrands obj) l.src_eq)) ≫
      gapForm obj l.lower c l.upper ≫
      eqToHom ((congrArg (tensorStrands obj) l.tgt_eq).symm.trans (paperObj_eq_tensorStrands obj τ).symm) := by
  have h := Letter.depth_eq l
  unfold gapForm
  rw [h]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- The gap form under one more strand: `𝟙 (obj s) ⊗ₘ gapForm G` is `gapForm (s :: G)` (`placedCell_bubble_mid`). -/
theorem gapForm_cons (obj : Strand m → B) (s : Strand m) (G : List (Strand m)) {ins outs : List (Strand m)}
    (c : paperObj obj ins ⟶ paperObj obj outs) (ρ₀ : List (Strand m)) :
    (𝟙 (obj s) ⊗ₘ gapForm obj G c ρ₀ :
      obj s ⊗ tensorStrands obj (G ++ ins ++ ρ₀) ⟶ obj s ⊗ tensorStrands obj (G ++ outs ++ ρ₀)) = gapForm obj (s :: G) c ρ₀ := by
  have h := placedCell_bubble_mid obj s c (G ++ ρ₀) (𝟙 (obj s) ⊗ₘ rotDown obj G ins ρ₀) (𝟙 (obj s) ⊗ₘ rotUp obj G outs ρ₀)
  refine Eq.trans ?_ h.symm
  simp only [gapForm, id_tensorHom_comp]
  rfl

/-- The gap form is the `placedCell` at the standard layout between braid words: the sandwich of `Σ_{f, gapForm}`. -/
theorem blockInterchange_castConj_gapForm {X X' : B} (f : X ⟶ X') (obj : Strand m → B) (G : List (Strand m))
    {ins outs : List (Strand m)} (c : paperObj obj ins ⟶ paperObj obj outs) (ρ₀ : List (Strand m)) :
    CastConj ((𝟙 X ⊗ₘ rotDown obj G ins ρ₀) ◁ ((blockInterchange f (placedCell obj c (G ++ ρ₀))).hom ▷ (𝟙 X' ⊗ₘ rotUp obj G outs ρ₀)))
      (blockInterchange f (gapForm obj G c ρ₀)).hom :=
  blockInterchange_castConj_braidWord_snd f (rotDown_isBraidWord obj G ins ρ₀) (placedCell obj c (G ++ ρ₀))
    (rotUp_isBraidWord obj G outs ρ₀)

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
