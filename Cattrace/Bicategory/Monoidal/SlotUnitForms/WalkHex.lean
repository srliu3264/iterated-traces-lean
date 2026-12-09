import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCarry
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossNat

/-! # Walk hexagons of the carries (part `SlotUnitForms.WalkHex`)

The walk blocks of the right identity's side B (G4's `outRB/`: `g1eRBSq4Blk104`, `g1eRBSq5Blk152`, `g1eRBSq13Blk48`, …) are
Yang–Baxter hexagons: a mover (the bottom source `C5`, the bottom sink `C7`, a box `M, N, P`) carried past two events on disjoint
strands in the two orders, the events interchanged before and after. Each is the letter hexagon of `SlotUnitForms.Hex`,
`whiskerRightIso I₁.symm wfg ≪≫ squarePaste σ τ' = squarePaste τ σ' ≪≫ whiskerLeftIso w I₂.symm`, and the hom-level block
follows by `Hex.blockSquare_of_squarePaste`. This part has the hexagon **providers** per mover kind that `Hex` lacks (G3 worker
a450e, 2026-10-26; the source mover's `srcBottomPast_hex'` is in `Hex`):

* `blockInterchange_hex' f τ`: a box `f` carried past two events `g`, `ℓ₁` / `ℓ`, `g'` interchanged by `τ : g ≫ ℓ₁ ≅ ℓ ≫ g'`
  (`blockInterchange_comp_right`, `blockInterchange_natural_right`; `[MonoidalBicategory B]`);
* `sinkBottomPast_hex' F τ`: the bottom sink `F` carried past two events (`sinkBottomPast_comp`, `sinkBottomPast_natural_right`;
  `[BraidedMonoidalBicategory B]`, as the lemmas it uses).

Both are proved from the naturality of the carry in the passed event and its composition law by cancelling the two
tensorator/associator conjugations (`cancel_epi`, `cancel_mono`). Instances: with `τ` the interchange cell of G4's block (a
`blockInterchange`, a `sinkBottomPast`, a `Word.transport` cell, possibly under `tlComp₂₂`), the provider's two `whiskerNatLeft
(𝟙 _) …` are G4's `tlComp₂₂ _ …` by `Modif.tlComp₂₂_eq_whiskerNatLeft` and `BrickNat.whiskerNatLeft_id_symm`, and the block is
`blockSquare_of_squarePaste _ _ _ _ _ _ H _` after the cells are unfolded by `show … from rfl` and the common whiskers stripped
(`lean/.sandbox/G3/sideRB/BRIEF_RB.md`, `BODIES_RB_G3.md`: `g1eRBSq4Blk104` in 3.3 s). Namespace `Cattrace.MonoidalBicategory`;
axioms `propext, Classical.choice, Quot.sound`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Monoidal

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **The box carry past an event commutes with the box carry across a letter**: for a box `f` and events `g`, `ℓ₁`
against `ℓ`, `g'` with `τ : g ⊙ ℓ₁ ≅ ℓ ⊙ g'`, carrying `f` past `g` and then across `ℓ₁` equals carrying across `ℓ` and
then past `g'`, the events interchanged by `U_X ⊗ τ` before and `U_{X'} ⊗ τ` after (`blockInterchange_comp_right`,
`blockInterchange_natural_right`; the box twin of `srcBottomPast_hex'`). -/
theorem blockInterchange_hex' {X X' Y Y' Y₁ Y₁' : B} (f : X ⟶ X') {g : Y ⟶ Y₁} {ℓ : Y ⟶ Y'} {ℓ₁ : Y₁ ⟶ Y₁'}
    {g' : Y' ⟶ Y₁'} (τ : g ≫ ℓ₁ ≅ ℓ ≫ g') :
    whiskerRightIso (blockInterchange f g) (𝟙 X' ⊗ₘ ℓ₁) ≪≫
        squarePaste (blockInterchange f ℓ).symm (whiskerNatLeft (𝟙 X') τ) =
      squarePaste (whiskerNatLeft (𝟙 X) τ) (blockInterchange f ℓ₁).symm ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ ℓ) (blockInterchange f g') := by
  have hn := blockInterchange_natural_right f τ.hom
  rw [blockInterchange_comp_right, blockInterchange_comp_right] at hn
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, squarePaste_hom, Iso.symm_hom, Category.assoc] at hn
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, squarePaste_hom, Category.assoc,
    whiskerNatLeft_id_hom, comp_whiskerRight, whiskerLeft_comp]
  rw [← cancel_epi ((tensorLeftComp X g ℓ₁).inv ▷ (f ⊗ₘ 𝟙 Y₁') ≫ (α_ _ _ _).hom ≫
    (𝟙 X ⊗ₘ g) ◁ (blockInterchange f ℓ₁).hom ≫ (α_ _ _ _).inv)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv_assoc]
  rw [← cancel_mono ((α_ _ _ _).inv ≫ (blockInterchange f ℓ).hom ▷ (𝟙 X' ⊗ₘ g') ≫ (α_ _ _ _).hom ≫
    (f ⊗ₘ 𝟙 Y) ◁ (tensorLeftComp X' ℓ g').hom)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom,
    Category.comp_id]
  exact hn.symm

end Monoidal

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- **The sink carry past an event commutes with the sink carry across a letter**: for the bottom sink `F`, events
`e`, `ℓ₁` against `ℓ`, `e'` with `τ : e ⊙ ℓ₁ ≅ ℓ ⊙ e'`, carrying `F` past `e` and then across `ℓ₁` equals carrying across `ℓ`
and then past `e'`, the carried events `U ⊗ (U ⊗ −)` interchanged by `U ⊗ (U ⊗ τ)` (`sinkBottomPast_comp`,
`sinkBottomPast_natural_right`; the sink twin of `srcBottomPast_hex'`). -/
theorem sinkBottomPast_hex' {y₁ y₂ R R' R₁ R₁' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {e : R ⟶ R₁} {ℓ : R ⟶ R'}
    {ℓ₁ : R₁ ⟶ R₁'} {e' : R' ⟶ R₁'} (τ : e ≫ ℓ₁ ≅ ℓ ≫ e') :
    whiskerRightIso (sinkBottomPast F e) ℓ₁ ≪≫ squarePaste (sinkBottomPast F ℓ).symm τ =
      squarePaste (whiskerNatLeft (𝟙 y₁) (whiskerNatLeft (𝟙 y₂) τ)) (sinkBottomPast F ℓ₁).symm ≪≫
        whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ ℓ)) (sinkBottomPast F e') := by
  have hn := sinkBottomPast_natural_right F τ.hom
  rw [sinkBottomPast_comp, sinkBottomPast_comp] at hn
  simp only [Iso.trans_hom, whiskerRightIso_hom, squarePaste_hom, Iso.symm_hom, Category.assoc] at hn
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, squarePaste_hom, Category.assoc,
    whiskerNatLeft₂_id_hom, comp_whiskerRight]
  rw [← cancel_epi ((tlComp₂₁ y₁ (tensorLeftComp y₂ e ℓ₁)).inv ▷ (assocInv y₁ y₂ R₁' ≫ (F ⊗ₘ 𝟙 R₁') ≫ lunit R₁') ≫
    (α_ _ _ _).hom ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ e)) ◁ (sinkBottomPast F ℓ₁).hom ≫ (α_ _ _ _).inv)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv_assoc]
  rw [← cancel_mono ((α_ _ _ _).inv ≫ (sinkBottomPast F ℓ).hom ▷ e' ≫ (α_ _ _ _).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc,
    inv_hom_whiskerRight_assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact hn.symm

end Braided

/-! ### The block lemmas (v2, G3 worker a450e)

One `exact` per generated walk block. A block of the slot program at depth `k` reads, after `iterate k congr 1`,
`σ-cell ≫ Y₀ ◁ br₁-cell ≫ J₁-cell = X ◁ J₂-cell ≫ br-cell ≫ E₀' ◁ σ'-cell`, each cell `(α_ _ _ _).symm ≪≫ whiskerRightIso c _ ≪≫ α_ _ _ _`
(`blockSquare_of_squarePaste`). `σ : ℓ ≫ e' ≅ e ≫ ℓ₁` is the core of the FIRST cell of the left side, as written in the generated
part, so that `exact srcWalkBlock S _ _` infers it by unification; the hexagon and the `tlComp₂₂`/`whiskerNatLeft` conversions
are inside. `srcWalkBlock`: the mover is a source `S` at the bottom (`srcBottomPast`, Hex's `srcBottomPast_hex'`), the carried
events gain two strands (`tlComp₂₂ z₁ (tlComp₂₂ z₂ σ)` on the right). `sinkWalkBlock`: the mover is a sink `F` at the bottom
(`sinkBottomPast_hex'`), the events lose the two strands. `boxWalkBlock`: the mover is a box `f` on the first strand
(`blockInterchange_hex'`), the events are under `𝟙 X ⊗ₘ −` before and `𝟙 X' ⊗ₘ −` after. -/

section BlockMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The walk block of a box mover `f : X ⟶ X'` across the interchange `σ : ℓ ≫ g' ≅ g ≫ ℓ₁` of two events on the other strands. -/
theorem boxWalkBlock {X X' Y Y' Y₁ Y₁' Q : B} (f : X ⟶ X') {g : Y ⟶ Y₁} {ℓ : Y ⟶ Y'} {ℓ₁ : Y₁ ⟶ Y₁'} {g' : Y' ⟶ Y₁'}
    (σ : ℓ ≫ g' ≅ g ≫ ℓ₁) (r : X' ⊗ Y₁' ⟶ Q) :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ X σ) _ ≪≫ α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ g) ◁ ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange f ℓ₁) r ≪≫ α_ _ _ _).hom ≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange f g) _ ≪≫ α_ _ _ _).hom =
      (𝟙 X ⊗ₘ ℓ) ◁ ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange f g') r ≪≫ α_ _ _ _).hom ≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange f ℓ) _ ≪≫ α_ _ _ _).hom ≫
        (f ⊗ₘ 𝟙 Y) ◁ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ X' σ) r ≪≫ α_ _ _ _).hom := by
  have H := blockInterchange_hex' f σ.symm
  rw [whiskerNatLeft_id_symm, whiskerNatLeft_id_symm, ← tlComp₂₂_eq_whiskerNatLeft, ← tlComp₂₂_eq_whiskerNatLeft] at H
  exact blockSquare_of_squarePaste _ _ _ _ _ _ H _

end BlockMonoidal

section BlockBraided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The walk block of a source mover `S` at the bottom across the interchange `σ : ℓ ≫ e' ≅ e ≫ ℓ₁` of two events above it. -/
theorem srcWalkBlock {z₁ z₂ R R' R₁ R₁' Q : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {e : R ⟶ R₁} {ℓ : R ⟶ R'} {ℓ₁ : R₁ ⟶ R₁'}
    {e' : R' ⟶ R₁'} (σ : ℓ ≫ e' ≅ e ≫ ℓ₁) (r : z₁ ⊗ (z₂ ⊗ R₁') ⟶ Q) :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso σ _ ≪≫ α_ _ _ _).hom ≫
        e ◁ ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S ℓ₁) r ≪≫ α_ _ _ _).hom ≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S e) _ ≪≫ α_ _ _ _).hom =
      ℓ ◁ ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S e') r ≪≫ α_ _ _ _).hom ≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S ℓ) _ ≪≫ α_ _ _ _).hom ≫
        (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R) ◁
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ z₁ (tlComp₂₂ z₂ σ)) r ≪≫ α_ _ _ _).hom := by
  have H := srcBottomPast_hex' S σ.symm
  rw [whiskerNatLeft_id_symm, whiskerNatLeft_id_symm, ← tlComp₂₂_eq_whiskerNatLeft, ← tlComp₂₂_eq_whiskerNatLeft] at H
  exact blockSquare_of_squarePaste _ _ _ _ _ _ H _

/-- The walk block of a sink mover `F` at the bottom across the interchange `σ : ℓ ≫ e' ≅ e ≫ ℓ₁` of two events above it. -/
theorem sinkWalkBlock {y₁ y₂ R R' R₁ R₁' Q : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {e : R ⟶ R₁} {ℓ : R ⟶ R'} {ℓ₁ : R₁ ⟶ R₁'}
    {e' : R' ⟶ R₁'} (σ : ℓ ≫ e' ≅ e ≫ ℓ₁) (r : R₁' ⟶ Q) :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ y₁ (tlComp₂₂ y₂ σ)) _ ≪≫ α_ _ _ _).hom ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ e)) ◁ ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F ℓ₁) r ≪≫ α_ _ _ _).hom ≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F e) _ ≪≫ α_ _ _ _).hom =
      (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ ℓ)) ◁ ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F e') r ≪≫ α_ _ _ _).hom ≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F ℓ) _ ≪≫ α_ _ _ _).hom ≫
        _ ◁ ((α_ _ _ _).symm ≪≫ whiskerRightIso σ r ≪≫ α_ _ _ _).hom := by
  have H := sinkBottomPast_hex' F σ.symm
  rw [whiskerNatLeft_id_symm, whiskerNatLeft_id_symm, ← tlComp₂₂_eq_whiskerNatLeft, ← tlComp₂₂_eq_whiskerNatLeft] at H
  exact blockSquare_of_squarePaste _ _ _ _ _ _ H _

end BlockBraided

/-! ### The glue of inverted carries (v3; G1 (worker C), for Blk181)

`blockSquare_of_isModif`: the modification axiom of a brick (`IsModif` of the two `compNat`s of the carries through the old and
the new letters), read as the hom-level 3-vs-3 block in the `(… ≪≫ …).hom` form of the generated cells, with the carries
inverted (the letter moving back through the brick's letters). `[Bicategory B]` only. -/

section Glue

variable {B : Type u} [Bicategory.{w, v} B]

/-- **A modification axiom as a walk block, read from the brick's side** (the glue of the inverted carries, in the
`≪≫` form of the generated cells): the brick `θ'` fired on the two letters before the letter `y` and the rest `r`, then `y`
passing back through the brick's new letters `G₂`, `G₁` (the inverse squares `n₂'`, `n₁'`), equals `y` passing back through
the old letters `F₂`, `F₁` (the inverse squares `n₂`, `n₁`), then the brick `θ` after the letter `x` (`IsModif.swap_H`,
whiskered by the rest; the twin of `swap_rest_of_left` for a letter moving leftward). G1 (worker C), for Blk181. -/
theorem blockSquare_of_isModif {P Q R S T U V W Z : B} {x : P ⟶ Q} {F₁' : Q ⟶ R} {F₂' : R ⟶ S} {F₁ : P ⟶ U}
    {x₁ : U ⟶ R} {F₂ : U ⟶ V} {y : V ⟶ S} {G₁' : Q ⟶ W} {G₂' : W ⟶ S} {G₁ : P ⟶ T} {x₁' : T ⟶ W} {G₂ : T ⟶ V}
    {n₁ : x ≫ F₁' ≅ F₁ ≫ x₁} {n₂ : x₁ ≫ F₂' ≅ F₂ ≫ y} {n₁' : x ≫ G₁' ≅ G₁ ≫ x₁'} {n₂' : x₁' ≫ G₂' ≅ G₂ ≫ y}
    {θ : F₁' ≫ F₂' ≅ G₁' ≫ G₂'} {θ' : F₁ ≫ F₂ ≅ G₁ ≫ G₂}
    (h : IsModif (compNat n₁ n₂) (compNat n₁' n₂') θ.hom θ'.hom) (r : S ⟶ Z) :
    ((α_ F₁ F₂ (y ≫ r)).symm ≪≫ whiskerRightIso θ' (y ≫ r) ≪≫ α_ G₁ G₂ (y ≫ r)).hom ≫
        G₁ ◁ ((α_ G₂ y r).symm ≪≫ whiskerRightIso n₂'.symm r ≪≫ α_ x₁' G₂' r).hom ≫
        ((α_ G₁ x₁' (G₂' ≫ r)).symm ≪≫ whiskerRightIso n₁'.symm (G₂' ≫ r) ≪≫ α_ x G₁' (G₂' ≫ r)).hom =
      F₁ ◁ ((α_ F₂ y r).symm ≪≫ whiskerRightIso n₂.symm r ≪≫ α_ x₁ F₂' r).hom ≫
        ((α_ F₁ x₁ (F₂' ≫ r)).symm ≪≫ whiskerRightIso n₁.symm (F₂' ≫ r) ≪≫ α_ x F₁' (F₂' ≫ r)).hom ≫
        x ◁ ((α_ F₁' F₂' r).symm ≪≫ whiskerRightIso θ r ≪≫ α_ G₁' G₂' r).hom := by
  have key := IsModif.swap_H h
  simp only [squarePaste_hom, Iso.symm_hom, Category.assoc] at key
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = (α_ F₁ F₂ (y ≫ r)).inv ≫ (α_ (F₁ ≫ F₂) y r).inv ≫
        (θ'.hom ▷ y ≫ (α_ G₁ G₂ y).hom ≫ G₁ ◁ n₂'.inv ≫ (α_ G₁ x₁' G₂').inv ≫ n₁'.inv ▷ G₂' ≫
          (α_ x G₁' G₂').hom) ▷ r ≫ (α_ x (G₁' ≫ G₂') r).hom ≫ x ◁ (α_ G₁' G₂' r).hom := by
        bicategory
    _ = (α_ F₁ F₂ (y ≫ r)).inv ≫ (α_ (F₁ ≫ F₂) y r).inv ≫
        ((α_ F₁ F₂ y).hom ≫ F₁ ◁ n₂.inv ≫ (α_ F₁ x₁ F₂').inv ≫ n₁.inv ▷ F₂' ≫ (α_ x F₁' F₂').hom ≫
          x ◁ θ.hom) ▷ r ≫ (α_ x (G₁' ≫ G₂') r).hom ≫ x ◁ (α_ G₁' G₂' r).hom := by rw [key]
    _ = _ := by bicategory

end Glue

end Cattrace.MonoidalBicategory
