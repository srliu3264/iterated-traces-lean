import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.PaperBubbles

/-!
# The core-instance encoding kit, layer P (module 3): the depth lemma and `toChain_eval` (P4)

The letter's block rotated to the bottom, the event placed there, and the block rotated back IS the letter's text between the
inner-unit casts (`Letter.depth_eq`, by induction on the letter: the eight idioms at depth 0 and one wrapper), hence the chain of
a paper word evaluates to the word's text (`PWord.toChain_eval`). Node `lem_necklace_sigma_core_instance_kit`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
  Cattrace.BraidedMonoidalBicategory
open scoped Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- THE DEPTH LEMMA (P4's step): the letter's block rotated to the bottom, the event placed there, and the block rotated back
IS the letter's text between the inner-unit casts — by induction on the letter: the eight idioms at depth 0 (the unitors and
associators are casts, `tensorHom_id_congr` moves the rest's inner unit) and one wrapper (`placedCell_bubble`). -/
@[reassoc]
theorem Letter.depth_eq {obj : Strand m → B} : ∀ {ins outs : List (Strand m)} {c : paperObj obj ins ⟶ paperObj obj outs}
    {σ τ : List (Strand m)} (l : Letter obj ins outs c σ τ),
    rotDown obj l.lower ins l.upper ≫ placedCell obj c (l.lower ++ l.upper) ≫ rotUp obj l.lower outs l.upper =
      eqToHom ((congrArg (tensorStrands obj) l.src_eq).symm.trans (paperObj_eq_tensorStrands obj σ).symm) ≫ l.eval ≫
        eqToHom ((paperObj_eq_tensorStrands obj τ).trans (congrArg (tensorStrands obj) l.tgt_eq))
  | _, _, _, _, _, .bottomSrc z₁ z₂ r ρ c => by
    dsimp only [Letter.eval, Letter.lower, Letter.upper, rotDown, rotUp, placedCell]
    erw [tensorHom_id_congr c (paperObj_eq_tensorStrands obj (r :: ρ))]
    cast_normalize
    all_goals rfl
  | _, _, _, _, _, .topSrc z z₁ z₂ c => by
    show rotDown obj [z] [] [] ≫ placedCell obj c ([z] ++ []) ≫ rotUp obj [z] [z₁, z₂] [] = _
    rw [rotDown, rotDown, rotUp, rotUp]
    erw [placedCell_bubble_mid]
    dsimp only [Letter.eval, placedCell]
    cast_normalize
    all_goals rfl
  | _, _, _, _, _, .bareSrc z₁ z₂ c => by
    dsimp only [Letter.eval, Letter.lower, Letter.upper, rotDown, rotUp, placedCell]
    cast_normalize
    all_goals rfl
  | _, _, _, _, _, .bottomSink y₁ y₂ r ρ c => by
    dsimp only [Letter.eval, Letter.lower, Letter.upper, rotDown, rotUp, placedCell]
    erw [tensorHom_id_congr c (paperObj_eq_tensorStrands obj (r :: ρ))]
    cast_normalize
    all_goals rfl
  | _, _, _, _, _, .topSink z y₁ y₂ c => by
    show rotDown obj [z] [y₁, y₂] [] ≫ placedCell obj c ([z] ++ []) ≫ rotUp obj [z] [] [] = _
    rw [rotDown, rotDown, rotUp, rotUp]
    erw [placedCell_bubble_mid]
    dsimp only [Letter.eval, placedCell]
    cast_normalize
    all_goals rfl
  | _, _, _, _, _, .bareSink y₁ y₂ c => by
    dsimp only [Letter.eval, Letter.lower, Letter.upper, rotDown, rotUp, placedCell]
    cast_normalize
    all_goals rfl
  | _, _, _, _, _, .box x x' r ρ c => by
    dsimp only [Letter.eval, Letter.lower, Letter.upper, rotDown, rotUp, placedCell]
    erw [tensorHom_id_congr c (paperObj_eq_tensorStrands obj (r :: ρ))]
    cast_normalize
    all_goals rfl
  | _, _, _, _, _, .topBox x x' c => by
    dsimp only [Letter.eval, Letter.lower, Letter.upper, rotDown, rotUp, placedCell]
    cast_normalize
    all_goals rfl
  | _, _, c, _, _, .under s hσ hτ l => by
    have ih := Letter.depth_eq l
    show rotDown obj (s :: l.lower) _ l.upper ≫ placedCell obj c ((s :: l.lower) ++ l.upper) ≫
      rotUp obj (s :: l.lower) _ l.upper = _
    rw [rotDown, rotUp]
    erw [placedCell_bubble_mid, ← id_tensorHom_comp, ← id_tensorHom_comp, ih]
    dsimp only [Letter.eval]
    rw [whiskerNest_eq]
    cast_normalize
    all_goals rfl

/-- The depth lemma in the shape `Chain.eval` produces from `toChainAux`'s `cons`. -/
theorem Letter.depth_eq_chain {obj : Strand m → B} {ins outs : List (Strand m)} {c : paperObj obj ins ⟶ paperObj obj outs}
    {σ τ : List (Strand m)} (l : Letter obj ins outs c σ τ) {X Y : B} (β : X ⟶ tensorStrands obj σ)
    (tail : tensorStrands obj τ ⟶ Y) :
    (β ≫ eqToHom (congrArg (tensorStrands obj) l.src_eq) ≫ rotDown obj l.lower ins l.upper) ≫
        placedCell obj c (l.lower ++ l.upper) ≫
        (rotUp obj l.lower outs l.upper ≫ eqToHom (congrArg (tensorStrands obj) l.tgt_eq.symm)) ≫ tail =
      β ≫ eqToHom (paperObj_eq_tensorStrands obj σ).symm ≫ l.eval ≫ eqToHom (paperObj_eq_tensorStrands obj τ) ≫ tail := by
  simp only [Category.assoc]
  rw [Letter.depth_eq_assoc]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- `toChainAux` evaluates to the accumulated braid, then the word's text, between the inner-unit casts. -/
theorem PWord.toChainAux_eval {J : PaperInterp r B} {σ₀ σ τ : List (Strand m)} (w : PWord J σ τ) :
    ∀ (β : tensorStrands J.obj σ₀ ⟶ tensorStrands J.obj σ),
      (PWord.toChainAux β w).eval =
        β ≫ eqToHom (paperObj_eq_tensorStrands J.obj σ).symm ≫ w.eval ≫ eqToHom (paperObj_eq_tensorStrands J.obj τ) := by
  induction w generalizing σ₀ with
  | nil σ =>
    intro β
    rw [PWord.toChainAux]
    simp only [Chain.eval, PWord.eval_nil, Category.id_comp, eqToHom_trans, eqToHom_refl, Category.comp_id]
    try rfl
  | ev e l w ih =>
    intro β
    rw [PWord.toChainAux]
    dsimp only [Chain.eval]
    rw [PWord.eval_ev, ih, placed_toInterp]
    erw [Letter.depth_eq_chain]
    fuse_casts
    all_goals rfl
  | brd f hf w ih =>
    intro β
    rw [PWord.toChainAux]
    erw [ih]
    simp only [PWord.eval_brd, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    try rfl

/-- P4: the chain of a paper word evaluates to the word's text between the inner-unit casts. -/
theorem PWord.toChain_eval {J : PaperInterp r B} {σ τ : List (Strand m)} (w : PWord J σ τ) :
    (PWord.toChain w).eval =
      eqToHom (paperObj_eq_tensorStrands J.obj σ).symm ≫ w.eval ≫ eqToHom (paperObj_eq_tensorStrands J.obj τ) := by
  rw [PWord.toChain, PWord.toChainAux_eval, Category.id_comp]

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
