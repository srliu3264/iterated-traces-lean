import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Cattrace.Bicategory.Functor.Prod
import Cattrace.Bicategory.StrongTransWhisker

/-!
# The square calculus behind `Word.transport`, weak form: the bricks of `lem_e3_bookkeeping_cell_natural`

Part of DAG node `lem_e3_bookkeeping_cell_natural` (G4 hand P4, 2026-11-14; `lean.parts`). A *square* in a bicategory is a
2-cell `θ : v ≫ c' ⟶ c ≫ v'` — `v`, `v'` the vertical 1-cells carried by the strands of a template, `c`, `c'` the horizontal
coherence 1-cells at the two fillings — and the pseudonaturality `Word.transport f w` of a coherence word
(`ThreeFoldBraidCompat.Syntax` l. 136-160) is a square built by three operations, which are the clauses of `Word.transport`:
the horizontal pasting `sqComp` (the `comp` clause), and the image `pfSquare ⊗ (…)` of a square of the product bicategory
under the tensor pseudofunctor (the `whiskerL`/`whiskerR` clauses, with the unitor pair `ρ_ ≫ λ_⁻¹` on the identity factor).
This module proves, in a bare bicategory and for an arbitrary pseudofunctor and strong transformation, the identities by which
a 2-cell between horizontal 1-cells "commutes with the squares": these are the per-generator squares of the E3 cells once the
generators' structure cells are read as the axioms they are (`Cattrace.Bicategory.Monoidal.Weak.E3CellsNatural`).

* `sq_symm`, `sq_trans`, `sqComp_natural_left`, `sqComp_natural_right`: the closure operations `symm`, `trans`, `compL`,
  `compR` of the cells preserve the naturality square (`whisker_exchange`, the associators of `B`).
* `sqComp_lunitor`, `sqComp_runitor`, `sqComp_assoc`, `sqComp_unitorPair_left`, `sqComp_unitorPair_right`: the unitors and
  the associator of `B` for `⊙` commute with any square (`mathlib_associator_unitor_naturality`, `mathlib_bicategory_coherence`).
* `pfSquare_natural`, `pfSquare_sqComp`, `pfSquare_unitor`, `pfSquare_unitor_inv`: the image of a square under a pseudofunctor
  `F` is natural in 2-cells, turns pastings into pastings modulo `F.mapComp` and unitor pairs into unitor pairs modulo
  `F.mapId` (the pseudofunctor axioms `map₂_whisker_left/right`, `map₂_associator`, `map₂_left/right_unitor`;
  `mathlib_pseudofunctor`, `lem_tensorator_natural` at `F = ⊗`).
* `pfSquare_comp`, `pfSquare_prod`, `pfSquare_id`: how `pfSquare` unfolds along composites, products and the identity (the
  endpoint pseudofunctors `assocSource`, `assocTarget`, `braidTarget` of `Cattrace.Bicategory.Monoidal.Struct`, `Weak.Braided`,
  whose strict rebracketing/swap factors have constraints that are casts of `rfl`, handled by `change` at the use).
* `sq_paste_left`, `sq_paste_right`, `pfSquare_tensoratorL/R`, `pfSquare_interchange`: the composed bricks that are, verbatim
  up to unfolding, the squares of the generators `assocNatL/R`, `assocInvNatL/R`, `whiskerLComp/RComp`, `interchange`.
* `transSquare`: for a strong transformation `σ : F ⟶ G` and a square `S` of the source bicategory, the pseudonaturality
  2-cells of `σ` at the horizontal 1-cells commute with the squares `pfSquare F S`, `pfSquare G S` and the pseudonaturality
  2-cells at the vertical 1-cells: Mathlib's `StrongTrans.naturality_comp` at the two composites `a ≫ b'`, `b ≫ a'` and
  `StrongTrans.naturality_naturality` at `S` (`mathlib_pseudonatural_transformation`, `lem_strong_trans_naturality_composite`
  (1)). It is the one brick behind the eight `assocNat*`/`assocInvNat*`/`braidNat*` generators.

Generic over bicategories; no monoidal structure, no class of the project is bound.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace.E3Natural

/-! ### Squares and their horizontal pasting -/

section Squares

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The horizontal pasting of two squares `θ₁ : v ≫ c₁' ⟶ c₁ ≫ v₁`, `θ₂ : v₁ ≫ c₂' ⟶ c₂ ≫ v₂` along the middle vertical
1-cell `v₁`: the `comp` clause of `Word.transport` (`Syntax.lean` l. 143-146) and Mathlib's `StrongTrans.vcomp`. -/
def sqComp {V V₁ V₂ Y Y₁ Y₂ : C} {v : V ⟶ Y} {c₁ : V ⟶ V₁} {c₁' : Y ⟶ Y₁} {v₁ : V₁ ⟶ Y₁} {c₂ : V₁ ⟶ V₂} {c₂' : Y₁ ⟶ Y₂}
    {v₂ : V₂ ⟶ Y₂} (θ₁ : v ≫ c₁' ⟶ c₁ ≫ v₁) (θ₂ : v₁ ≫ c₂' ⟶ c₂ ≫ v₂) : v ≫ (c₁' ≫ c₂') ⟶ (c₁ ≫ c₂) ≫ v₂ :=
  (α_ _ _ _).inv ≫ θ₁ ▷ c₂' ≫ (α_ _ _ _).hom ≫ c₁ ◁ θ₂ ≫ (α_ _ _ _).inv

variable {V Y W W' : C} {v : V ⟶ Y}

/-- The inverse of a cell that commutes with two squares commutes with them the other way (`symm`). -/
theorem sq_symm {c₁ c₂ : V ⟶ W} {c₁' c₂' : Y ⟶ W'} {v' : W ⟶ W'} (e : c₁ ≅ c₂) (e' : c₁' ≅ c₂')
    {θ₁ : v ≫ c₁' ⟶ c₁ ≫ v'} {θ₂ : v ≫ c₂' ⟶ c₂ ≫ v'} (h : v ◁ e'.hom ≫ θ₂ = θ₁ ≫ e.hom ▷ v') :
    v ◁ e'.inv ≫ θ₁ = θ₂ ≫ e.inv ▷ v' := by
  rw [← cancel_epi (v ◁ e'.hom), reassoc_of% h]
  simp

/-- Two cells that commute with the squares compose to one (`trans`). -/
theorem sq_trans {c₁ c₂ c₃ : V ⟶ W} {c₁' c₂' c₃' : Y ⟶ W'} {v' : W ⟶ W'} {d : c₁ ⟶ c₂} {d' : c₁' ⟶ c₂'} {e : c₂ ⟶ c₃}
    {e' : c₂' ⟶ c₃'} {θ₁ : v ≫ c₁' ⟶ c₁ ≫ v'} {θ₂ : v ≫ c₂' ⟶ c₂ ≫ v'} {θ₃ : v ≫ c₃' ⟶ c₃ ≫ v'}
    (h₁ : v ◁ d' ≫ θ₂ = θ₁ ≫ d ▷ v') (h₂ : v ◁ e' ≫ θ₃ = θ₂ ≫ e ▷ v') :
    v ◁ (d' ≫ e') ≫ θ₃ = θ₁ ≫ (d ≫ e) ▷ v' := by
  rw [whiskerLeft_comp, comp_whiskerRight, Category.assoc, h₂, reassoc_of% h₁]

variable {V₁ V₂ Y₁ Y₂ : C} {c₁ : V ⟶ V₁} {c₁' : Y ⟶ Y₁} {v₁ : V₁ ⟶ Y₁} {v₂ : V₂ ⟶ Y₂}

/-- A cell on the second factor that commutes with the second square commutes, whiskered by the first horizontal
1-cell, with the pasting (`compL`). -/
theorem sqComp_natural_left {c₂ d₂ : V₁ ⟶ V₂} {c₂' d₂' : Y₁ ⟶ Y₂} (θ₁ : v ≫ c₁' ⟶ c₁ ≫ v₁) {η : c₂ ⟶ d₂} {η' : c₂' ⟶ d₂'}
    {θ₂ : v₁ ≫ c₂' ⟶ c₂ ≫ v₂} {θ₂' : v₁ ≫ d₂' ⟶ d₂ ≫ v₂} (h : v₁ ◁ η' ≫ θ₂' = θ₂ ≫ η ▷ v₂) :
    v ◁ (c₁' ◁ η') ≫ sqComp θ₁ θ₂' = sqComp θ₁ θ₂ ≫ (c₁ ◁ η) ▷ v₂ := by
  simp only [sqComp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, h, whiskerLeft_comp_assoc, associator_inv_naturality_middle]

/-- A cell on the first factor that commutes with the first square commutes, whiskered by the second horizontal
1-cell, with the pasting (`compR`). -/
theorem sqComp_natural_right {d₁ : V ⟶ V₁} {d₁' : Y ⟶ Y₁} {c₂ : V₁ ⟶ V₂} {c₂' : Y₁ ⟶ Y₂} {η : c₁ ⟶ d₁} {η' : c₁' ⟶ d₁'}
    {θ₁ : v ≫ c₁' ⟶ c₁ ≫ v₁} {θ₁' : v ≫ d₁' ⟶ d₁ ≫ v₁} (θ₂ : v₁ ≫ c₂' ⟶ c₂ ≫ v₂) (h : v ◁ η' ≫ θ₁' = θ₁ ≫ η ▷ v₁) :
    v ◁ (η' ▷ c₂') ≫ sqComp θ₁' θ₂ = sqComp θ₁ θ₂ ≫ (η ▷ c₂) ▷ v₂ := by
  simp only [sqComp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]

/-- The left unitor of `B` commutes with any square: the `idComp` generator. -/
theorem sqComp_lunitor {c : V ⟶ W} {c' : Y ⟶ W'} {v' : W ⟶ W'} (θ : v ≫ c' ⟶ c ≫ v') :
    v ◁ (λ_ c').hom ≫ θ = sqComp ((ρ_ v).hom ≫ (λ_ v).inv) θ ≫ (λ_ c).hom ▷ v' := by
  simp only [sqComp]
  bicategory

/-- The right unitor of `B` commutes with any square: the `compId` generator. -/
theorem sqComp_runitor {c : V ⟶ W} {c' : Y ⟶ W'} {v' : W ⟶ W'} (θ : v ≫ c' ⟶ c ≫ v') :
    v ◁ (ρ_ c').hom ≫ θ = sqComp θ ((ρ_ v').hom ≫ (λ_ v').inv) ≫ (ρ_ c).hom ▷ v' := by
  simp only [sqComp]
  bicategory

/-- The associator of `B` commutes with the pasting of three squares: the `compAssoc` generator. -/
theorem sqComp_assoc {V₃ Y₃ : C} {c₂ : V₁ ⟶ V₂} {c₂' : Y₁ ⟶ Y₂} {c₃ : V₂ ⟶ V₃} {c₃' : Y₂ ⟶ Y₃} {v₃ : V₃ ⟶ Y₃}
    (θ₁ : v ≫ c₁' ⟶ c₁ ≫ v₁) (θ₂ : v₁ ≫ c₂' ⟶ c₂ ≫ v₂) (θ₃ : v₂ ≫ c₃' ⟶ c₃ ≫ v₃) :
    v ◁ (α_ c₁' c₂' c₃').hom ≫ sqComp θ₁ (sqComp θ₂ θ₃) = sqComp (sqComp θ₁ θ₂) θ₃ ≫ (α_ c₁ c₂ c₃).hom ▷ v₃ := by
  simp only [sqComp]
  bicategory

/-- The unitor pair `ρ_ ≫ λ_⁻¹ : c ≫ 𝟙 ⟶ 𝟙 ≫ c` commutes with any square (the first component of the `interchange`
generator: the block on the left strand passes the identity of the right one). -/
theorem sqComp_unitorPair_left {c : V ⟶ W} {c' : Y ⟶ W'} {v' : W ⟶ W'} (θ : v ≫ c' ⟶ c ≫ v') :
    v ◁ ((ρ_ c').hom ≫ (λ_ c').inv) ≫ sqComp ((ρ_ v).hom ≫ (λ_ v).inv) θ =
      sqComp θ ((ρ_ v').hom ≫ (λ_ v').inv) ≫ ((ρ_ c).hom ≫ (λ_ c).inv) ▷ v' := by
  simp only [sqComp]
  bicategory

/-- The inverse unitor pair `λ_ ≫ ρ_⁻¹ : 𝟙 ≫ c ⟶ c ≫ 𝟙` commutes with any square (the second component of the
`interchange` generator). -/
theorem sqComp_unitorPair_right {c : V ⟶ W} {c' : Y ⟶ W'} {v' : W ⟶ W'} (θ : v ≫ c' ⟶ c ≫ v') :
    v ◁ ((λ_ c').hom ≫ (ρ_ c').inv) ≫ sqComp θ ((ρ_ v').hom ≫ (λ_ v').inv) =
      sqComp ((ρ_ v).hom ≫ (λ_ v).inv) θ ≫ ((λ_ c).hom ≫ (ρ_ c).inv) ▷ v' := by
  simp only [sqComp]
  bicategory

/-- The unitor pair of `v` passes the left unitor of an identity: `v ◁ λ_{𝟙} ; (ρ_ v ; λ_ v⁻¹) = ((ρ_ v ; λ_ v⁻¹) ⊙ (ρ_ v ; λ_ v⁻¹)) ;
λ_{𝟙} ▷ v` (the identity-factor component of the `whiskerLComp`/`whiskerRComp` generators). -/
theorem sqComp_unitorPair_lunitor :
    v ◁ (λ_ (𝟙 Y)).hom ≫ ((ρ_ v).hom ≫ (λ_ v).inv) =
      sqComp ((ρ_ v).hom ≫ (λ_ v).inv) ((ρ_ v).hom ≫ (λ_ v).inv) ≫ (λ_ (𝟙 V)).hom ▷ v := by
  simp only [sqComp]
  bicategory

end Squares

section Prod

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- The pasting of two pairs of squares in a product bicategory is the pair of the pastings. -/
theorem sqComp_prod {V V₁ V₂ Y Y₁ Y₂ : C} {v : V ⟶ Y} {c₁ : V ⟶ V₁} {c₁' : Y ⟶ Y₁} {v₁ : V₁ ⟶ Y₁} {c₂ : V₁ ⟶ V₂}
    {c₂' : Y₁ ⟶ Y₂} {v₂ : V₂ ⟶ Y₂} (θ₁ : v ≫ c₁' ⟶ c₁ ≫ v₁) (θ₂ : v₁ ≫ c₂' ⟶ c₂ ≫ v₂)
    {W W₁ W₂ Z Z₁ Z₂ : D} {w : W ⟶ Z} {d₁ : W ⟶ W₁} {d₁' : Z ⟶ Z₁} {w₁ : W₁ ⟶ Z₁} {d₂ : W₁ ⟶ W₂} {d₂' : Z₁ ⟶ Z₂}
    {w₂ : W₂ ⟶ Z₂} (ξ₁ : w ≫ d₁' ⟶ d₁ ≫ w₁) (ξ₂ : w₁ ≫ d₂' ⟶ d₂ ≫ w₂) :
    sqComp (v := v ×ₘ w) (c₁ := c₁ ×ₘ d₁) (c₁' := c₁' ×ₘ d₁') (v₁ := v₁ ×ₘ w₁) (c₂ := c₂ ×ₘ d₂) (c₂' := c₂' ×ₘ d₂')
        (v₂ := v₂ ×ₘ w₂) (θ₁ ×ₘ ξ₁) (θ₂ ×ₘ ξ₂) =
      (sqComp θ₁ θ₂ ×ₘ sqComp ξ₁ ξ₂ : (v ≫ (c₁' ≫ c₂'), w ≫ (d₁' ≫ d₂')) ⟶ ((c₁ ≫ c₂) ≫ v₂, (d₁ ≫ d₂) ≫ w₂)) :=
  rfl

end Prod

/-! ### The image of a square under a pseudofunctor -/

section Pseudofunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- The image of a square `S : a ≫ b' ⟶ b ≫ a'` under a pseudofunctor `F`, read as a square between the images of the
1-cells: `F.mapComp⁻¹ ; F.map₂ S ; F.mapComp`. At `F = ⊗` this is the `whiskerL`/`whiskerR` clause of `Word.transport`
(`Syntax.lean` l. 147-156) and the project's `whiskerNatLeft`/`whiskerNatRight` (`Struct.lean`). -/
def pfSquare (F : C ⥤ᵖ D) {x x' y y' : C} {a : x ⟶ x'} {b : x ⟶ y} {b' : x' ⟶ y'} {a' : y ⟶ y'} (S : a ≫ b' ⟶ b ≫ a') :
    F.map a ≫ F.map b' ⟶ F.map b ≫ F.map a' :=
  (F.mapComp a b').inv ≫ F.map₂ S ≫ (F.mapComp b a').hom

variable (F : C ⥤ᵖ D) {x x' y y' : C} {a : x ⟶ x'} {a' : y ⟶ y'}

/-- A cell of the source bicategory that commutes with two squares has an image that commutes with their images
(`map₂_whisker_left`, `map₂_whisker_right`): the `whiskerL`/`whiskerR` closure of the cells, and the lifting of a
square into a slot of `⊗`. -/
theorem pfSquare_natural {b₁ b₂ : x ⟶ y} {b₁' b₂' : x' ⟶ y'} {η : b₁ ⟶ b₂} {η' : b₁' ⟶ b₂'}
    {S₁ : a ≫ b₁' ⟶ b₁ ≫ a'} {S₂ : a ≫ b₂' ⟶ b₂ ≫ a'} (h : a ◁ η' ≫ S₂ = S₁ ≫ η ▷ a') :
    F.map a ◁ F.map₂ η' ≫ pfSquare F S₂ = pfSquare F S₁ ≫ F.map₂ η ▷ F.map a' := by
  have h₁ : F.map a ◁ F.map₂ η' ≫ (F.mapComp a b₂').inv = (F.mapComp a b₁').inv ≫ F.map₂ (a ◁ η') := by
    rw [F.map₂_whisker_left]; simp
  have h₂ : F.map₂ (η ▷ a') ≫ (F.mapComp b₂ a').hom = (F.mapComp b₁ a').hom ≫ F.map₂ η ▷ F.map a' := by
    rw [F.map₂_whisker_right]; simp
  simp only [pfSquare, Category.assoc]
  rw [reassoc_of% h₁, ← F.map₂_comp_assoc, h, F.map₂_comp_assoc, h₂]

/-- The image of a pasting is the pasting of the images, up to the composition constraints of `F` on the two
horizontal composites (`map₂_associator` with `map₂_whisker_left/right`): the `whiskerLComp`/`whiskerRComp` generators
(the tensorator at a composite) and the `interchange` generator. -/
theorem pfSquare_sqComp {z z' : C} {b₁ : x ⟶ y} {b₁' : x' ⟶ y'} {b₂ : y ⟶ z} {b₂' : y' ⟶ z'} {a₂ : z ⟶ z'}
    (S₁ : a ≫ b₁' ⟶ b₁ ≫ a') (S₂ : a' ≫ b₂' ⟶ b₂ ≫ a₂) :
    F.map a ◁ (F.mapComp b₁' b₂').inv ≫ pfSquare F (sqComp S₁ S₂) =
      sqComp (pfSquare F S₁) (pfSquare F S₂) ≫ (F.mapComp b₁ b₂).inv ▷ F.map a₂ := by
  simp only [pfSquare, sqComp, PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_associator,
    Pseudofunctor.map₂_associator_inv, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp, comp_whiskerRight]
  simp

/-- The image of the unitor pair of a 1-cell is the unitor pair of its image, up to the unit constraints of `F`
(`map₂_left_unitor`, `map₂_right_unitor`): the `whiskerLId`/`whiskerRId` generators (the unit constraint `ι` of `⊗`). -/
theorem pfSquare_unitor :
    F.map a ◁ (F.mapId x').hom ≫ ((ρ_ (F.map a)).hom ≫ (λ_ (F.map a)).inv) =
      pfSquare F ((ρ_ a).hom ≫ (λ_ a).inv) ≫ (F.mapId x).hom ▷ F.map a := by
  simp only [pfSquare, PrelaxFunctor.map₂_comp, F.map₂_right_unitor, Pseudofunctor.map₂_left_unitor_inv, Category.assoc,
    Iso.inv_hom_id_assoc]
  simp

/-- `pfSquare_unitor` read with the inverse unit constraints. -/
theorem pfSquare_unitor_inv :
    F.map a ◁ (F.mapId x').inv ≫ pfSquare F ((ρ_ a).hom ≫ (λ_ a).inv) =
      ((ρ_ (F.map a)).hom ≫ (λ_ (F.map a)).inv) ≫ (F.mapId x).inv ▷ F.map a := by
  rw [← cancel_mono ((F.mapId x).hom ▷ F.map a)]
  simp only [Category.assoc]
  rw [← pfSquare_unitor]
  simp

/-- The image of a square under a composite pseudofunctor. -/
theorem pfSquare_comp {E : Type u₃} [Bicategory.{w₃, v₃} E] (G : D ⥤ᵖ E) {b : x ⟶ y} {b' : x' ⟶ y'}
    (S : a ≫ b' ⟶ b ≫ a') : pfSquare (F.comp G) S = pfSquare G (pfSquare F S) := by
  show ((G.mapComp (F.map a) (F.map b')).inv ≫ G.map₂ (F.mapComp a b').inv) ≫ G.map₂ (F.map₂ S) ≫
      (G.map₂ (F.mapComp b a').hom ≫ (G.mapComp (F.map b) (F.map a')).hom) =
    (G.mapComp (F.map a) (F.map b')).inv ≫ G.map₂ ((F.mapComp a b').inv ≫ F.map₂ S ≫ (F.mapComp b a').hom) ≫
      (G.mapComp (F.map b) (F.map a')).hom
  simp only [Category.assoc, PrelaxFunctor.map₂_comp]

/-- The image of a square under the identity pseudofunctor. -/
theorem pfSquare_id {b : x ⟶ y} {b' : x' ⟶ y'} (S : a ≫ b' ⟶ b ≫ a') : pfSquare (Pseudofunctor.id C) S = S := by
  show (Iso.refl (a ≫ b')).inv ≫ S ≫ (Iso.refl (b ≫ a')).hom = S
  simp

/-- The image of a pair of squares under a product pseudofunctor is the pair of the images. -/
theorem pfSquare_prod {C' : Type u₃} [Bicategory.{w₃, v₃} C'] {D' : Type u₂} [Bicategory.{w₂, v₂} D'] (G : C' ⥤ᵖ D')
    {b : x ⟶ y} {b' : x' ⟶ y'} (S : a ≫ b' ⟶ b ≫ a') {p p' q q' : C'} {k : p ⟶ p'} {l : p ⟶ q} {l' : p' ⟶ q'}
    {k' : q ⟶ q'} (T : k ≫ l' ⟶ l ≫ k') :
    pfSquare (F.prod G) (a := a ×ₘ k) (b := b ×ₘ l) (b' := b' ×ₘ l') (a' := a' ×ₘ k') (S ×ₘ T) =
      (pfSquare F S ×ₘ pfSquare G T : (F.map a ≫ F.map b', G.map k ≫ G.map l') ⟶ (F.map b ≫ F.map a', G.map l ≫ G.map k')) :=
  rfl

end Pseudofunctor

section ProdNatural

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {C' : Type u₃} [Bicategory.{w₃, v₃} C'] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- `pfSquare_natural` for a pseudofunctor on a product bicategory, the hypothesis given componentwise: the two
components of the cell commute with the two components of the squares. -/
theorem pfSquare_natural₂ (F : (C × C') ⥤ᵖ D) {x x' y y' : C} {a : x ⟶ x'} {a' : y ⟶ y'} {b₁ b₂ : x ⟶ y}
    {b₁' b₂' : x' ⟶ y'} {η : b₁ ⟶ b₂} {η' : b₁' ⟶ b₂'} {S₁ : a ≫ b₁' ⟶ b₁ ≫ a'} {S₂ : a ≫ b₂' ⟶ b₂ ≫ a'}
    (h : a ◁ η' ≫ S₂ = S₁ ≫ η ▷ a') {p p' q q' : C'} {k : p ⟶ p'} {k' : q ⟶ q'} {l₁ l₂ : p ⟶ q} {l₁' l₂' : p' ⟶ q'}
    {θ : l₁ ⟶ l₂} {θ' : l₁' ⟶ l₂'} {T₁ : k ≫ l₁' ⟶ l₁ ≫ k'} {T₂ : k ≫ l₂' ⟶ l₂ ≫ k'} (h' : k ◁ θ' ≫ T₂ = T₁ ≫ θ ▷ k') :
    F.map (a ×ₘ k) ◁ F.map₂ (η' ×ₘ θ') ≫
        pfSquare F (a := a ×ₘ k) (b := b₂ ×ₘ l₂) (b' := b₂' ×ₘ l₂') (a' := a' ×ₘ k') (S₂ ×ₘ T₂) =
      pfSquare F (a := a ×ₘ k) (b := b₁ ×ₘ l₁) (b' := b₁' ×ₘ l₁') (a' := a' ×ₘ k') (S₁ ×ₘ T₁) ≫
        F.map₂ (η ×ₘ θ) ▷ F.map (a' ×ₘ k') :=
  pfSquare_natural F (Prod.ext h h')

end ProdNatural

section Composite

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- A cell `n' ≫ c₁' ◁ η'` (a cell `n'` into a composite, then a correction on the second factor) commutes with the squares
when `n'` does (`k`) and the correction does on the second square (`hX`): the `assocNatL`/`assocInvNatR` generators, whose
cell is the pseudonaturality 2-cell of `a`/`a•` followed by the unit constraint `ι` on the identity arguments. -/
theorem sq_paste_left {V Y V₁ Y₁ V₂ Y₂ : C} {v : V ⟶ Y} {c₁ : V ⟶ V₁} {c₁' : Y ⟶ Y₁} {v₁ : V₁ ⟶ Y₁} {c₂ d₂ : V₁ ⟶ V₂}
    {c₂' d₂' : Y₁ ⟶ Y₂} {v₂ : V₂ ⟶ Y₂} {e : V ⟶ V₂} {e' : Y ⟶ Y₂} {θ₁ : v ≫ c₁' ⟶ c₁ ≫ v₁} {θ₂ : v₁ ≫ c₂' ⟶ c₂ ≫ v₂}
    {θ₂' : v₁ ≫ d₂' ⟶ d₂ ≫ v₂} {ψ : v ≫ e' ⟶ e ≫ v₂} {n : e ⟶ c₁ ≫ c₂} {n' : e' ⟶ c₁' ≫ c₂'} {η : c₂ ⟶ d₂} {η' : c₂' ⟶ d₂'}
    (k : v ◁ n' ≫ sqComp θ₁ θ₂ = ψ ≫ n ▷ v₂) (hX : v₁ ◁ η' ≫ θ₂' = θ₂ ≫ η ▷ v₂) :
    v ◁ (n' ≫ c₁' ◁ η') ≫ sqComp θ₁ θ₂' = ψ ≫ (n ≫ c₁ ◁ η) ▷ v₂ := by
  rw [whiskerLeft_comp, Category.assoc, sqComp_natural_left θ₁ hX, ← Category.assoc, k, Category.assoc,
    comp_whiskerRight]

/-- A cell `η' ▷ c₂' ≫ n'` (a correction on the first factor, then a cell `n'` out of the composite) commutes with the squares
when `n'` does (`k`) and the correction does on the first square (`hX`): the `assocNatR`/`assocInvNatL` generators. -/
theorem sq_paste_right {V Y V₁ Y₁ V₂ Y₂ : C} {v : V ⟶ Y} {c₁ d₁ : V ⟶ V₁} {c₁' d₁' : Y ⟶ Y₁} {v₁ : V₁ ⟶ Y₁} {c₂ : V₁ ⟶ V₂}
    {c₂' : Y₁ ⟶ Y₂} {v₂ : V₂ ⟶ Y₂} {e : V ⟶ V₂} {e' : Y ⟶ Y₂} {θ₁ : v ≫ c₁' ⟶ c₁ ≫ v₁} {θ₁' : v ≫ d₁' ⟶ d₁ ≫ v₁}
    {θ₂ : v₁ ≫ c₂' ⟶ c₂ ≫ v₂} {ψ : v ≫ e' ⟶ e ≫ v₂} {n : c₁ ≫ c₂ ⟶ e} {n' : c₁' ≫ c₂' ⟶ e'} {η : d₁ ⟶ c₁} {η' : d₁' ⟶ c₁'}
    (k : v ◁ n' ≫ ψ = sqComp θ₁ θ₂ ≫ n ▷ v₂) (hX : v ◁ η' ≫ θ₁ = θ₁' ≫ η ▷ v₁) :
    v ◁ (η' ▷ c₂' ≫ n') ≫ ψ = sqComp θ₁' θ₂ ≫ (η ▷ c₂ ≫ n) ▷ v₂ := by
  rw [whiskerLeft_comp, Category.assoc, k, ← Category.assoc, sqComp_natural_right θ₂ hX, Category.assoc,
    comp_whiskerRight]

end Composite

section ProdComposite

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {C' : Type u₃} [Bicategory.{w₃, v₃} C'] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (F : (C × C') ⥤ᵖ D)

/-- **The tensorator at a composite commutes with the squares** (identity factor on the left): for a 1-cell `v` of `C` and
two squares `T₁`, `T₂` of `C'` that paste, the cell `F.mapComp⁻¹ ; F.map₂ (λ_{𝟙} × 𝟙)` from `F(𝟙, l₁') ⊙ F(𝟙, l₂')` to
`F(𝟙, l₁' ⊙ l₂')` commutes with the pasted square. The `whiskerLComp` generator at `F = ⊗`. -/
theorem pfSquare_tensoratorL {V V' : C} (v : V ⟶ V') {p p' q q' r r' : C'} {k : p ⟶ p'} {l₁ : p ⟶ q} {l₁' : p' ⟶ q'}
    {k' : q ⟶ q'} {l₂ : q ⟶ r} {l₂' : q' ⟶ r'} {k'' : r ⟶ r'} (T₁ : k ≫ l₁' ⟶ l₁ ≫ k') (T₂ : k' ≫ l₂' ⟶ l₂ ≫ k'') :
    F.map (v ×ₘ k) ◁ ((F.mapComp (𝟙 V' ×ₘ l₁') (𝟙 V' ×ₘ l₂')).inv ≫ F.map₂ ((λ_ (𝟙 V')).hom ×ₘ 𝟙 (l₁' ≫ l₂'))) ≫
        pfSquare F (a := v ×ₘ k) (b := 𝟙 V ×ₘ (l₁ ≫ l₂)) (b' := 𝟙 V' ×ₘ (l₁' ≫ l₂')) (a' := v ×ₘ k'')
          (((ρ_ v).hom ≫ (λ_ v).inv) ×ₘ sqComp T₁ T₂) =
      sqComp (pfSquare F (a := v ×ₘ k) (b := 𝟙 V ×ₘ l₁) (b' := 𝟙 V' ×ₘ l₁') (a' := v ×ₘ k') (((ρ_ v).hom ≫ (λ_ v).inv) ×ₘ T₁))
          (pfSquare F (a := v ×ₘ k') (b := 𝟙 V ×ₘ l₂) (b' := 𝟙 V' ×ₘ l₂') (a' := v ×ₘ k'')
            (((ρ_ v).hom ≫ (λ_ v).inv) ×ₘ T₂)) ≫
        ((F.mapComp (𝟙 V ×ₘ l₁) (𝟙 V ×ₘ l₂)).inv ≫ F.map₂ ((λ_ (𝟙 V)).hom ×ₘ 𝟙 (l₁ ≫ l₂))) ▷ F.map (v ×ₘ k'') := by
  have h₂ : k ◁ 𝟙 (l₁' ≫ l₂') ≫ sqComp T₁ T₂ = sqComp T₁ T₂ ≫ 𝟙 (l₁ ≫ l₂) ▷ k'' := by simp
  rw [whiskerLeft_comp, comp_whiskerRight, Category.assoc, pfSquare_natural₂ F (sqComp_unitorPair_lunitor (v := v)) h₂,
    ← sqComp_prod, ← Category.assoc, pfSquare_sqComp, Category.assoc]

/-- `pfSquare_tensoratorL` with the identity factor on the right: the `whiskerRComp` generator at `F = ⊗`. -/
theorem pfSquare_tensoratorR {p p' q q' r r' : C} {k : p ⟶ p'} {l₁ : p ⟶ q} {l₁' : p' ⟶ q'} {k' : q ⟶ q'} {l₂ : q ⟶ r}
    {l₂' : q' ⟶ r'} {k'' : r ⟶ r'} (T₁ : k ≫ l₁' ⟶ l₁ ≫ k') (T₂ : k' ≫ l₂' ⟶ l₂ ≫ k'') {V V' : C'} (v : V ⟶ V') :
    F.map (k ×ₘ v) ◁ ((F.mapComp (l₁' ×ₘ 𝟙 V') (l₂' ×ₘ 𝟙 V')).inv ≫ F.map₂ (𝟙 (l₁' ≫ l₂') ×ₘ (λ_ (𝟙 V')).hom)) ≫
        pfSquare F (a := k ×ₘ v) (b := (l₁ ≫ l₂) ×ₘ 𝟙 V) (b' := (l₁' ≫ l₂') ×ₘ 𝟙 V') (a' := k'' ×ₘ v)
          (sqComp T₁ T₂ ×ₘ ((ρ_ v).hom ≫ (λ_ v).inv)) =
      sqComp (pfSquare F (a := k ×ₘ v) (b := l₁ ×ₘ 𝟙 V) (b' := l₁' ×ₘ 𝟙 V') (a' := k' ×ₘ v) (T₁ ×ₘ ((ρ_ v).hom ≫ (λ_ v).inv)))
          (pfSquare F (a := k' ×ₘ v) (b := l₂ ×ₘ 𝟙 V) (b' := l₂' ×ₘ 𝟙 V') (a' := k'' ×ₘ v)
            (T₂ ×ₘ ((ρ_ v).hom ≫ (λ_ v).inv))) ≫
        ((F.mapComp (l₁ ×ₘ 𝟙 V) (l₂ ×ₘ 𝟙 V)).inv ≫ F.map₂ (𝟙 (l₁ ≫ l₂) ×ₘ (λ_ (𝟙 V)).hom)) ▷ F.map (k'' ×ₘ v) := by
  have h₁ : k ◁ 𝟙 (l₁' ≫ l₂') ≫ sqComp T₁ T₂ = sqComp T₁ T₂ ≫ 𝟙 (l₁ ≫ l₂) ▷ k'' := by simp
  rw [whiskerLeft_comp, comp_whiskerRight, Category.assoc, pfSquare_natural₂ F h₁ (sqComp_unitorPair_lunitor (v := v)),
    ← sqComp_prod, ← Category.assoc, pfSquare_sqComp, Category.assoc]

/-- **The interchanger of two blocks commutes with the squares**: for squares `Tu` of `C` and `Tv` of `C'`, the interchanger
`F.mapComp⁻¹ ; F.map₂ (ρ_ × λ_) ; F.map₂ (λ_⁻¹ × ρ_⁻¹) ; F.mapComp` from `F(u', 𝟙) ⊙ F(𝟙, w')` to `F(𝟙, w') ⊙ F(u', 𝟙)`
commutes with the pastings of the two squares in either order (`pfSquare_sqComp` twice, `pfSquare_natural₂` with the unitor
pairs passing the squares). The `interchange` generator at `F = ⊗`: the cell is `(blockInterchange u' w').inv`, bracketed as
`Iso.trans` and `Iso.symm` unfold it. -/
theorem pfSquare_interchange {x x' y y' : C} {a : x ⟶ x'} {u : x ⟶ y} {u' : x' ⟶ y'} {a' : y ⟶ y'}
    (Tu : a ≫ u' ⟶ u ≫ a') {p p' q q' : C'} {k : p ⟶ p'} {w : p ⟶ q} {w' : p' ⟶ q'} {k' : q ⟶ q'}
    (Tv : k ≫ w' ⟶ w ≫ k') :
    F.map (a ×ₘ k) ◁ (((F.mapComp (u' ×ₘ 𝟙 p') (𝟙 y' ×ₘ w')).inv ≫ F.map₂ ((ρ_ u').hom ×ₘ (λ_ w').hom)) ≫
          (F.map₂ ((λ_ u').inv ×ₘ (ρ_ w').inv) ≫ (F.mapComp (𝟙 x' ×ₘ w') (u' ×ₘ 𝟙 q')).hom)) ≫
        sqComp (pfSquare F (a := a ×ₘ k) (b := 𝟙 x ×ₘ w) (b' := 𝟙 x' ×ₘ w') (a' := a ×ₘ k') (((ρ_ a).hom ≫ (λ_ a).inv) ×ₘ Tv))
          (pfSquare F (a := a ×ₘ k') (b := u ×ₘ 𝟙 q) (b' := u' ×ₘ 𝟙 q') (a' := a' ×ₘ k')
            (Tu ×ₘ ((ρ_ k').hom ≫ (λ_ k').inv))) =
      sqComp (pfSquare F (a := a ×ₘ k) (b := u ×ₘ 𝟙 p) (b' := u' ×ₘ 𝟙 p') (a' := a' ×ₘ k) (Tu ×ₘ ((ρ_ k).hom ≫ (λ_ k).inv)))
          (pfSquare F (a := a' ×ₘ k) (b := 𝟙 y ×ₘ w) (b' := 𝟙 y' ×ₘ w') (a' := a' ×ₘ k')
            (((ρ_ a').hom ≫ (λ_ a').inv) ×ₘ Tv)) ≫
        (((F.mapComp (u ×ₘ 𝟙 p) (𝟙 y ×ₘ w)).inv ≫ F.map₂ ((ρ_ u).hom ×ₘ (λ_ w).hom)) ≫
          (F.map₂ ((λ_ u).inv ×ₘ (ρ_ w).inv) ≫ (F.mapComp (𝟙 x ×ₘ w) (u ×ₘ 𝟙 q)).hom)) ▷ F.map (a' ×ₘ k') := by
  have k₁ := pfSquare_sqComp F (a := a ×ₘ k) (b₁ := 𝟙 x ×ₘ w) (b₁' := 𝟙 x' ×ₘ w') (a' := a ×ₘ k')
    (((ρ_ a).hom ≫ (λ_ a).inv) ×ₘ Tv) (b₂ := u ×ₘ 𝟙 q) (b₂' := u' ×ₘ 𝟙 q') (a₂ := a' ×ₘ k')
    (Tu ×ₘ ((ρ_ k').hom ≫ (λ_ k').inv))
  have k₂ := pfSquare_sqComp F (a := a ×ₘ k) (b₁ := u ×ₘ 𝟙 p) (b₁' := u' ×ₘ 𝟙 p') (a' := a' ×ₘ k)
    (Tu ×ₘ ((ρ_ k).hom ≫ (λ_ k).inv)) (b₂ := 𝟙 y ×ₘ w) (b₂' := 𝟙 y' ×ₘ w') (a₂ := a' ×ₘ k')
    (((ρ_ a').hom ≫ (λ_ a').inv) ×ₘ Tv)
  rw [sqComp_prod] at k₁ k₂
  have k₁' : sqComp (pfSquare F (a := a ×ₘ k) (b := 𝟙 x ×ₘ w) (b' := 𝟙 x' ×ₘ w') (a' := a ×ₘ k')
        (((ρ_ a).hom ≫ (λ_ a).inv) ×ₘ Tv))
      (pfSquare F (a := a ×ₘ k') (b := u ×ₘ 𝟙 q) (b' := u' ×ₘ 𝟙 q') (a' := a' ×ₘ k') (Tu ×ₘ ((ρ_ k').hom ≫ (λ_ k').inv))) =
      F.map (a ×ₘ k) ◁ (F.mapComp (𝟙 x' ×ₘ w') (u' ×ₘ 𝟙 q')).inv ≫
        pfSquare F (a := a ×ₘ k) (b := (𝟙 x ≫ u) ×ₘ (w ≫ 𝟙 q)) (b' := (𝟙 x' ≫ u') ×ₘ (w' ≫ 𝟙 q')) (a' := a' ×ₘ k')
          (sqComp ((ρ_ a).hom ≫ (λ_ a).inv) Tu ×ₘ sqComp Tv ((ρ_ k').hom ≫ (λ_ k').inv)) ≫
        (F.mapComp (𝟙 x ×ₘ w) (u ×ₘ 𝟙 q)).hom ▷ F.map (a' ×ₘ k') := by
    rw [← Category.assoc, k₁]; simp
  have k₂' : sqComp (pfSquare F (a := a ×ₘ k) (b := u ×ₘ 𝟙 p) (b' := u' ×ₘ 𝟙 p') (a' := a' ×ₘ k)
        (Tu ×ₘ ((ρ_ k).hom ≫ (λ_ k).inv)))
      (pfSquare F (a := a' ×ₘ k) (b := 𝟙 y ×ₘ w) (b' := 𝟙 y' ×ₘ w') (a' := a' ×ₘ k') (((ρ_ a').hom ≫ (λ_ a').inv) ×ₘ Tv)) =
      F.map (a ×ₘ k) ◁ (F.mapComp (u' ×ₘ 𝟙 p') (𝟙 y' ×ₘ w')).inv ≫
        pfSquare F (a := a ×ₘ k) (b := (u ≫ 𝟙 y) ×ₘ (𝟙 p ≫ w)) (b' := (u' ≫ 𝟙 y') ×ₘ (𝟙 p' ≫ w')) (a' := a' ×ₘ k')
          (sqComp Tu ((ρ_ a').hom ≫ (λ_ a').inv) ×ₘ sqComp ((ρ_ k).hom ≫ (λ_ k).inv) Tv) ≫
        (F.mapComp (u ×ₘ 𝟙 p) (𝟙 y ×ₘ w)).hom ▷ F.map (a' ×ₘ k') := by
    rw [← Category.assoc, k₂]; simp
  have k₃ : F.map (a ×ₘ k) ◁ F.map₂ (((ρ_ u').hom ×ₘ (λ_ w').hom) ≫ ((λ_ u').inv ×ₘ (ρ_ w').inv)) ≫
        pfSquare F (a := a ×ₘ k) (b := (𝟙 x ≫ u) ×ₘ (w ≫ 𝟙 q)) (b' := (𝟙 x' ≫ u') ×ₘ (w' ≫ 𝟙 q')) (a' := a' ×ₘ k')
          (sqComp ((ρ_ a).hom ≫ (λ_ a).inv) Tu ×ₘ sqComp Tv ((ρ_ k').hom ≫ (λ_ k').inv)) =
      pfSquare F (a := a ×ₘ k) (b := (u ≫ 𝟙 y) ×ₘ (𝟙 p ≫ w)) (b' := (u' ≫ 𝟙 y') ×ₘ (𝟙 p' ≫ w')) (a' := a' ×ₘ k')
          (sqComp Tu ((ρ_ a').hom ≫ (λ_ a').inv) ×ₘ sqComp ((ρ_ k).hom ≫ (λ_ k).inv) Tv) ≫
        F.map₂ (((ρ_ u).hom ×ₘ (λ_ w).hom) ≫ ((λ_ u).inv ×ₘ (ρ_ w).inv)) ▷ F.map (a' ×ₘ k') :=
    pfSquare_natural₂ F (sqComp_unitorPair_left Tu) (sqComp_unitorPair_right Tv)
  rw [k₁', k₂']
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, whiskerLeft_hom_inv_assoc,
    hom_inv_whiskerRight_assoc]
  rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, whiskerLeft_comp, comp_whiskerRight, Category.assoc] at k₃
  rw [reassoc_of% k₃]

end ProdComposite

/-! ### The pseudonaturality 2-cells of a strong transformation commute with the squares -/

section StrongTrans

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] {F G : C ⥤ᵖ D}
  (σ : Pseudofunctor.StrongTrans F G)

/-- `StrongTrans.naturality_comp` solved for the pasting of the two pseudonaturality 2-cells along the component in the
middle. -/
theorem naturality_paste_eq {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    (α_ (F.map f) (F.map g) (σ.app z)).hom ≫ F.map f ◁ (σ.naturality g).hom ≫ (α_ _ _ _).inv ≫
        (σ.naturality f).hom ▷ G.map g ≫ (α_ _ _ _).hom =
      (F.mapComp f g).inv ▷ σ.app z ≫ (σ.naturality (f ≫ g)).hom ≫ σ.app x ◁ (G.mapComp f g).hom := by
  rw [σ.naturality_comp_hom]
  simp

/-- `naturality_paste_eq` solved for the pseudonaturality 2-cell at the composite. -/
theorem naturality_comp_eq_paste {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    (σ.naturality (f ≫ g)).hom ≫ σ.app x ◁ (G.mapComp f g).hom =
      (F.mapComp f g).hom ▷ σ.app z ≫ (α_ (F.map f) (F.map g) (σ.app z)).hom ≫ F.map f ◁ (σ.naturality g).hom ≫
        (α_ _ _ _).inv ≫ (σ.naturality f).hom ▷ G.map g ≫ (α_ _ _ _).hom := by
  rw [naturality_paste_eq]
  simp

/-- **The square brick of a strong transformation**: for `σ : F ⟶ G` and a square `S : a ≫ b' ⟶ b ≫ a'` of the source
bicategory, the pseudonaturality 2-cells `σ_{b}`, `σ_{b'}` at the horizontal 1-cells commute with the pasting of the
pseudonaturality 2-cells at the vertical 1-cells `σ_{a}`, `σ_{a'}` and the images `pfSquare F S`, `pfSquare G S` of the
square: `F a ◁ σ_{b'} ; (σ_{a} ⊙ G S) = (F S ⊙ σ_{a'}) ; σ_{b} ▷ G a'`. Proof: `naturality_comp` at `a ≫ b'` and at
`b ≫ a'` (`naturality_paste_eq`) and `naturality_naturality` at `S`. The `assocNat*`, `assocInvNat*` and `braidNat*`
generators are this brick at `a`, `a•`, `b` with `S` the transport of the generator's word on the product bicategory. -/
theorem transSquare {x x' y y' : C} {a : x ⟶ x'} {b : x ⟶ y} {b' : x' ⟶ y'} {a' : y ⟶ y'} (S : a ≫ b' ⟶ b ≫ a') :
    F.map a ◁ (σ.naturality b').hom ≫ sqComp (σ.naturality a).hom (pfSquare G S) =
      sqComp (pfSquare F S) (σ.naturality a').hom ≫ (σ.naturality b).hom ▷ G.map a' := by
  have k₁ := naturality_paste_eq σ a b'
  have k₂ := naturality_comp_eq_paste σ b a'
  have k₃ := σ.naturality_naturality S
  rw [← cancel_epi (α_ (F.map a) (F.map b') (σ.app y')).hom]
  simp only [sqComp, pfSquare, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [reassoc_of% k₁]
  simp only [whiskerLeft_hom_inv_assoc]
  rw [← reassoc_of% k₃, reassoc_of% k₂]
  simp

end StrongTrans

end Cattrace.E3Natural
