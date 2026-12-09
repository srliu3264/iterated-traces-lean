import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells

/-!
# The braiding's pseudonaturality cell at a compound letter padded by a unit 1-cell (S2 bricks)

Toolkit of `lem_three_block_s2_cells` (design `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` v3.4 §3, the S2 bricks "(ii) the compound
coevaluation/evaluation pastings: `braidNat_comp` backwards with `tensorLeftComp` / `tensorIdLeft`"; registry `BRICKS.md`, section G4 (TB)). Over a
braided monoidal bicategory in the fully weak sense (`BraidedMonoidalBicategoryStructWeak`, `coord/changes/weak_classes.md`), the pseudonaturality
2-cell `b_{(f,g)} = braidNat f g : (f ⊗ g) ⊙ b_{X',Y'} ≅ b_{X,Y} ⊙ (g ⊗ f)` of the braiding at a COMPOSITE letter `g ⊙ h` in one slot and a SINGLE letter
`f` in the other is the pasting (`squarePaste`) of the cells at `(U, g)` and `(f, h)` — or at `(f, g)` and `(U, h)` — through the tensorator cells of
`Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells` (`tensorIdCompLeft`, `compTensorLeftId`, `tensorIdCompRight`, `compTensorRightId`) and of
`Struct` (`tensorLeftComp`, `tensorRightComp`), which are exactly the tensorators `χ` of `⊗` with the unit `λ_` / `ρ_` of `⊙` absorbing the padding
`f = U ⊙ f` or `f = f ⊙ U`. Each is `braidNat_comp` (`lem_slot_removal_steps`, the composition axiom `StrongTrans.naturality_comp` of `b`) at the padded
letter and `braidNat_natural` (`lem_braiding_naturality_2cell_natural`) at the unitor — the shape of `braidNat_id_unit_hom` of
`Weak.ThreeBlockOpenings.EvalLinkBraidGrouping`.

These are the cells the sorting of the swaps' transports meets (S2-S4 of `lem_three_block_swaps_transport_bot` / `_top`): the (s1)/(s2) cells of
`sigmaLower` at the compound letters `C'_X ⊙ (box ⊗ 1)` are decomposed along the opened box word, whose distribution by `omegaTopOpen` /
`omegaBotOpen` is written with these very tensorator cells.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section SquarePasteContext

/-! ### Conjugating one square of a pasting (generic bicategory)

`squarePaste σ τ` (`SlotRemovalSteps`) is the pasting `(a ⊙ b) ⊙ w'' ≅ w ⊙ (a' ⊙ b')` of `σ : a ⊙ w' ≅ w ⊙ a'` and `τ : b ⊙ w'' ≅ w' ⊙ b'`. A 2-cell
`β` applied to one letter of the target word is carried through the pasting to the corresponding letter of the source word when it is carried
through that letter's square: the bricks below are such square-level facts, and these three lemmas lift them to the pasting (one `whisker_exchange`
with the other square, the associators by `bicategory`), with the reassociation of a nested pasting. -/

variable {C : Type u} [Bicategory.{w, v} C]

/-- Conjugating the SECOND square: from `τ ; (w' ◁ β) = (α ▷ w'') ; τ₂` follows
`squarePaste σ τ ; (w ◁ (a' ◁ β)) = ((a ◁ α) ▷ w'') ; squarePaste σ τ₂`. -/
theorem squarePaste_conjSecond {X X' X'' Y Y' Y'' : C} {a : X ⟶ X'} {b b₂ : X' ⟶ X''} {a' : Y ⟶ Y'} {b' b₂' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') (τ₂ : b₂ ≫ w'' ≅ w' ≫ b₂')
    (α : b ⟶ b₂) (β : b' ⟶ b₂') (h : τ.hom ≫ w' ◁ β = α ▷ w'' ≫ τ₂.hom) :
    (squarePaste σ τ).hom ≫ w ◁ (a' ◁ β) = (a ◁ α) ▷ w'' ≫ (squarePaste σ τ₂).hom := by
  calc (squarePaste σ τ).hom ≫ w ◁ (a' ◁ β)
      = (α_ a b w'').hom ≫ a ◁ τ.hom ≫ (α_ a w' b').inv ≫ (σ.hom ▷ b' ≫ (w ≫ a') ◁ β) ≫ (α_ w a' b₂').hom := by
        simp only [squarePaste_hom]; bicategory
    _ = (α_ a b w'').hom ≫ a ◁ τ.hom ≫ (α_ a w' b').inv ≫ ((a ≫ w') ◁ β ≫ σ.hom ▷ b₂') ≫ (α_ w a' b₂').hom := by
        rw [← whisker_exchange]
    _ = (α_ a b w'').hom ≫ a ◁ (τ.hom ≫ w' ◁ β) ≫ (α_ a w' b₂').inv ≫ σ.hom ▷ b₂' ≫ (α_ w a' b₂').hom := by
        bicategory
    _ = (α_ a b w'').hom ≫ a ◁ (α ▷ w'' ≫ τ₂.hom) ≫ (α_ a w' b₂').inv ≫ σ.hom ▷ b₂' ≫ (α_ w a' b₂').hom := by
        rw [h]
    _ = (a ◁ α) ▷ w'' ≫ (squarePaste σ τ₂).hom := by
        simp only [squarePaste_hom]; bicategory

/-- Conjugating the FIRST square: from `σ ; (w ◁ β) = (α ▷ w') ; σ₂` follows
`squarePaste σ τ ; (w ◁ (β ▷ b')) = ((α ▷ b) ▷ w'') ; squarePaste σ₂ τ`. -/
theorem squarePaste_conjFirst {X X' X'' Y Y' Y'' : C} {a a₂ : X ⟶ X'} {b : X' ⟶ X''} {a' a₂' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (σ₂ : a₂ ≫ w' ≅ w ≫ a₂') (τ : b ≫ w'' ≅ w' ≫ b')
    (α : a ⟶ a₂) (β : a' ⟶ a₂') (h : σ.hom ≫ w ◁ β = α ▷ w' ≫ σ₂.hom) :
    (squarePaste σ τ).hom ≫ w ◁ (β ▷ b') = (α ▷ b) ▷ w'' ≫ (squarePaste σ₂ τ).hom := by
  calc (squarePaste σ τ).hom ≫ w ◁ (β ▷ b')
      = (α_ a b w'').hom ≫ a ◁ τ.hom ≫ (α_ a w' b').inv ≫ (σ.hom ≫ w ◁ β) ▷ b' ≫ (α_ w a₂' b').hom := by
        simp only [squarePaste_hom]; bicategory
    _ = (α_ a b w'').hom ≫ a ◁ τ.hom ≫ (α_ a w' b').inv ≫ (α ▷ w' ≫ σ₂.hom) ▷ b' ≫ (α_ w a₂' b').hom := by
        rw [h]
    _ = (α_ a b w'').hom ≫ (a ◁ τ.hom ≫ α ▷ (w' ≫ b')) ≫ (α_ a₂ w' b').inv ≫ σ₂.hom ▷ b' ≫ (α_ w a₂' b').hom := by
        bicategory
    _ = (α_ a b w'').hom ≫ (α ▷ (b ≫ w'') ≫ a₂ ◁ τ.hom) ≫ (α_ a₂ w' b').inv ≫ σ₂.hom ▷ b' ≫ (α_ w a₂' b').hom := by
        rw [whisker_exchange]
    _ = (α ▷ b) ▷ w'' ≫ (squarePaste σ₂ τ).hom := by
        simp only [squarePaste_hom]; bicategory

/-- Reassociating a nested pasting: `squarePaste σ (squarePaste τ υ)` is `squarePaste (squarePaste σ τ) υ` conjugated by the associators of the
source and target words. -/
theorem squarePaste_nest_hom {X X' X'' Xs Y Y' Y'' Ys : C} {a : X ⟶ X'} {b : X' ⟶ X''} {c : X'' ⟶ Xs}
    {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''} {c' : Y'' ⟶ Ys} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} {ws : Xs ⟶ Ys}
    (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') (υ : c ≫ ws ≅ w'' ≫ c') :
    (squarePaste σ (squarePaste τ υ)).hom ≫ w ◁ (α_ a' b' c').inv =
      (α_ a b c).inv ▷ ws ≫ (squarePaste (squarePaste σ τ) υ).hom := by
  simp only [squarePaste_hom]; bicategory

/-- `squarePaste_nest_hom` read the other way: the flat pasting followed by the associator of the target word is the associator of the source
word followed by the nested pasting. -/
theorem squarePaste_nest_hom' {X X' X'' Xs Y Y' Y'' Ys : C} {a : X ⟶ X'} {b : X' ⟶ X''} {c : X'' ⟶ Xs}
    {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''} {c' : Y'' ⟶ Ys} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} {ws : Xs ⟶ Ys}
    (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') (υ : c ≫ ws ≅ w'' ≫ c') :
    (squarePaste (squarePaste σ τ) υ).hom ≫ w ◁ (α_ a' b' c').hom =
      (α_ a b c).hom ▷ ws ≫ (squarePaste σ (squarePaste τ υ)).hom := by
  have h := squarePaste_nest_hom σ τ υ
  calc (squarePaste (squarePaste σ τ) υ).hom ≫ w ◁ (α_ a' b' c').hom
      = ((α_ a b c).hom ▷ ws ≫ (α_ a b c).inv ▷ ws) ≫ (squarePaste (squarePaste σ τ) υ).hom ≫ w ◁ (α_ a' b' c').hom := by
        rw [hom_inv_whiskerRight, Category.id_comp]
    _ = (α_ a b c).hom ▷ ws ≫ ((squarePaste σ (squarePaste τ υ)).hom ≫ w ◁ (α_ a' b' c').inv) ≫ w ◁ (α_ a' b' c').hom := by
        rw [h]; simp only [Category.assoc]
    _ = (α_ a b c).hom ▷ ws ≫ (squarePaste σ (squarePaste τ υ)).hom := by
        simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]

end SquarePasteContext

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

section SecondSlot

variable {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'')

/-- `b_{(f, g ⊙ h)}` through `(U_X ⊗ g) ⊙ (f ⊗ h) ≅ f ⊗ (g ⊙ h)` (`tensorIdCompLeft`): the pasting of `b_{(U_X, g)}` and `b_{(f, h)}`, with
`tensorIdCompLeft f g h`⁻¹ in front and `tensorIdCompRight f g h : (g ⊗ U_X) ⊙ (h ⊗ f) ≅ (g ⊙ h) ⊗ f` behind. `braidNat_comp (𝟙 X) f g h` and
`braidNat_natural (λ_ f) 𝟙`. -/
theorem braidNat_tensorIdCompLeft_hom :
    (braidNat f (g ≫ h)).hom =
      (tensorIdCompLeft f g h).inv ▷ braid X' Y'' ≫ (squarePaste (braidNat (𝟙 X) g) (braidNat f h)).hom ≫
        braid X Y ◁ (tensorIdCompRight f g h).hom := by
  have n := braidNat_natural (λ_ f).hom (𝟙 (g ≫ h))
  have e : (braidNat f (g ≫ h)).hom =
      (tensorFun B).map₂ ((λ_ f).inv ×ₘ 𝟙 (g ≫ h)) ▷ braid X' Y'' ≫ (braidNat (𝟙 X ≫ f) (g ≫ h)).hom ≫
        braid X Y ◁ (tensorFun B).map₂ (𝟙 (g ≫ h) ×ₘ (λ_ f).hom) := by
    rw [← n, ← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.inv_hom_id,
      Category.comp_id, ← prod_id, PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp]
  rw [e, braidNat_comp]
  simp only [tensorIdCompLeft, tensorIdCompRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]

/-- `b_{(f, g ⊙ h)}` through `(f ⊗ g) ⊙ (U_{X'} ⊗ h) ≅ f ⊗ (g ⊙ h)` (`compTensorLeftId`): the pasting of `b_{(f, g)}` and `b_{(U_{X'}, h)}`, with
`compTensorLeftId f g h`⁻¹ in front and `compTensorRightId f g h : (g ⊗ f) ⊙ (h ⊗ U_{X'}) ≅ (g ⊙ h) ⊗ f` behind. `braidNat_comp f (𝟙 X') g h` and
`braidNat_natural (ρ_ f) 𝟙`. -/
theorem braidNat_compTensorLeftId_hom :
    (braidNat f (g ≫ h)).hom =
      (compTensorLeftId f g h).inv ▷ braid X' Y'' ≫ (squarePaste (braidNat f g) (braidNat (𝟙 X') h)).hom ≫
        braid X Y ◁ (compTensorRightId f g h).hom := by
  have n := braidNat_natural (ρ_ f).hom (𝟙 (g ≫ h))
  have e : (braidNat f (g ≫ h)).hom =
      (tensorFun B).map₂ ((ρ_ f).inv ×ₘ 𝟙 (g ≫ h)) ▷ braid X' Y'' ≫ (braidNat (f ≫ 𝟙 X') (g ≫ h)).hom ≫
        braid X Y ◁ (tensorFun B).map₂ (𝟙 (g ≫ h) ×ₘ (ρ_ f).hom) := by
    rw [← n, ← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.inv_hom_id,
      Category.comp_id, ← prod_id, PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp]
  rw [e, braidNat_comp]
  simp only [compTensorLeftId, compTensorRightId, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]

/-- `b_{(U_X, g ⊙ h)}` through `(U_X ⊗ g) ⊙ (U_X ⊗ h) ≅ U_X ⊗ (g ⊙ h)` (`tensorLeftComp`): the pasting of `b_{(U_X, g)}` and `b_{(U_X, h)}`, with
`tensorLeftComp X g h`⁻¹ in front and `tensorRightComp g h X : (g ⊗ U_X) ⊙ (h ⊗ U_X) ≅ (g ⊙ h) ⊗ U_X` behind. `braidNat_comp (𝟙 X) (𝟙 X) g h` and
`braidNat_natural (λ_ (𝟙 X)) 𝟙`. -/
theorem braidNat_tensorLeftComp_hom :
    (braidNat (𝟙 X) (g ≫ h)).hom =
      (tensorLeftComp X g h).inv ▷ braid X Y'' ≫ (squarePaste (braidNat (𝟙 X) g) (braidNat (𝟙 X) h)).hom ≫
        braid X Y ◁ (tensorRightComp g h X).hom := by
  have n := braidNat_natural (λ_ (𝟙 X)).hom (𝟙 (g ≫ h))
  have e : (braidNat (𝟙 X) (g ≫ h)).hom =
      (tensorFun B).map₂ ((λ_ (𝟙 X)).inv ×ₘ 𝟙 (g ≫ h)) ▷ braid X Y'' ≫ (braidNat (𝟙 X ≫ 𝟙 X) (g ≫ h)).hom ≫
        braid X Y ◁ (tensorFun B).map₂ (𝟙 (g ≫ h) ×ₘ (λ_ (𝟙 X)).hom) := by
    rw [← n, ← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.inv_hom_id,
      Category.comp_id, ← prod_id, PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp]
  rw [e, braidNat_comp]
  simp only [tensorLeftComp, tensorRightComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]

end SecondSlot

section FirstSlot

variable {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'')

/-- Mirror of `braidNat_tensorIdCompLeft_hom`, the composite in the FIRST slot: `b_{(g ⊙ h, f)}` through `(g ⊗ U_X) ⊙ (h ⊗ f) ≅ (g ⊙ h) ⊗ f`
(`tensorIdCompRight`) is the pasting of `b_{(g, U_X)}` and `b_{(h, f)}`, with `tensorIdCompLeft f g h : (U_X ⊗ g) ⊙ (f ⊗ h) ≅ f ⊗ (g ⊙ h)` behind.
`braidNat_comp g h (𝟙 X) f` and `braidNat_natural 𝟙 (λ_ f)`. -/
theorem braidNat_tensorIdCompRight_hom :
    (braidNat (g ≫ h) f).hom =
      (tensorIdCompRight f g h).inv ▷ braid Y'' X' ≫ (squarePaste (braidNat g (𝟙 X)) (braidNat h f)).hom ≫
        braid Y X ◁ (tensorIdCompLeft f g h).hom := by
  have n := braidNat_natural (𝟙 (g ≫ h)) (λ_ f).hom
  have e : (braidNat (g ≫ h) f).hom =
      (tensorFun B).map₂ (𝟙 (g ≫ h) ×ₘ (λ_ f).inv) ▷ braid Y'' X' ≫ (braidNat (g ≫ h) (𝟙 X ≫ f)).hom ≫
        braid Y X ◁ (tensorFun B).map₂ ((λ_ f).hom ×ₘ 𝟙 (g ≫ h)) := by
    rw [← n, ← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.inv_hom_id,
      Category.comp_id, ← prod_id, PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp]
  rw [e, braidNat_comp]
  simp only [tensorIdCompLeft, tensorIdCompRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]

/-- Mirror of `braidNat_compTensorLeftId_hom`: `b_{(g ⊙ h, f)}` through `(g ⊗ f) ⊙ (h ⊗ U_{X'}) ≅ (g ⊙ h) ⊗ f` (`compTensorRightId`) is the pasting of
`b_{(g, f)}` and `b_{(h, U_{X'})}`, with `compTensorLeftId f g h : (f ⊗ g) ⊙ (U_{X'} ⊗ h) ≅ f ⊗ (g ⊙ h)` behind. `braidNat_comp g h f (𝟙 X')` and
`braidNat_natural 𝟙 (ρ_ f)`. -/
theorem braidNat_compTensorRightId_hom :
    (braidNat (g ≫ h) f).hom =
      (compTensorRightId f g h).inv ▷ braid Y'' X' ≫ (squarePaste (braidNat g f) (braidNat h (𝟙 X'))).hom ≫
        braid Y X ◁ (compTensorLeftId f g h).hom := by
  have n := braidNat_natural (𝟙 (g ≫ h)) (ρ_ f).hom
  have e : (braidNat (g ≫ h) f).hom =
      (tensorFun B).map₂ (𝟙 (g ≫ h) ×ₘ (ρ_ f).inv) ▷ braid Y'' X' ≫ (braidNat (g ≫ h) (f ≫ 𝟙 X')).hom ≫
        braid Y X ◁ (tensorFun B).map₂ ((ρ_ f).hom ×ₘ 𝟙 (g ≫ h)) := by
    rw [← n, ← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.inv_hom_id,
      Category.comp_id, ← prod_id, PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp]
  rw [e, braidNat_comp]
  simp only [compTensorLeftId, compTensorRightId, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]

/-- Mirror of `braidNat_tensorLeftComp_hom`: `b_{(g ⊙ h, U_X)}` through `(g ⊗ U_X) ⊙ (h ⊗ U_X) ≅ (g ⊙ h) ⊗ U_X` (`tensorRightComp`) is the pasting of
`b_{(g, U_X)}` and `b_{(h, U_X)}`, with `tensorLeftComp X g h` behind. `braidNat_comp g h (𝟙 X) (𝟙 X)` and `braidNat_natural 𝟙 (λ_ (𝟙 X))`. -/
theorem braidNat_tensorRightComp_hom :
    (braidNat (g ≫ h) (𝟙 X)).hom =
      (tensorRightComp g h X).inv ▷ braid Y'' X ≫ (squarePaste (braidNat g (𝟙 X)) (braidNat h (𝟙 X))).hom ≫
        braid Y X ◁ (tensorLeftComp X g h).hom := by
  have n := braidNat_natural (𝟙 (g ≫ h)) (λ_ (𝟙 X)).hom
  have e : (braidNat (g ≫ h) (𝟙 X)).hom =
      (tensorFun B).map₂ (𝟙 (g ≫ h) ×ₘ (λ_ (𝟙 X)).inv) ▷ braid Y'' X ≫ (braidNat (g ≫ h) (𝟙 X ≫ 𝟙 X)).hom ≫
        braid Y X ◁ (tensorFun B).map₂ ((λ_ (𝟙 X)).hom ×ₘ 𝟙 (g ≫ h)) := by
    rw [← n, ← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.inv_hom_id,
      Category.comp_id, ← prod_id, PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp]
  rw [e, braidNat_comp]
  simp only [tensorLeftComp, tensorRightComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]

end FirstSlot

section PassiveBlock

variable {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y')

/-- `b_{(f, g)}` through the merge `(U_X ⊗ g) ⊙ (f ⊗ U_{Y'}) ≅ f ⊗ g` (`unitBlockMerge`): the pasting of `b_{(U_X, g)}` and `b_{(f, U_{Y'})}`, with
`unitBlockMerge f g`⁻¹ in front and `blockUnitMerge g f : (g ⊗ U_X) ⊙ (U_{Y'} ⊗ f) ≅ g ⊗ f` behind — the braiding's cell at a letter whose two
blocks act one after the other. `braidNat_comp (𝟙 X) f g (𝟙 Y')` and `braidNat_natural (λ_ f) (ρ_ g)`. -/
theorem braidNat_unitBlockMerge_hom :
    (braidNat f g).hom =
      (unitBlockMerge f g).inv ▷ braid X' Y' ≫ (squarePaste (braidNat (𝟙 X) g) (braidNat f (𝟙 Y'))).hom ≫
        braid X Y ◁ (blockUnitMerge g f).hom := by
  have n := braidNat_natural (λ_ f).hom (ρ_ g).hom
  have e : (braidNat f g).hom =
      (tensorFun B).map₂ ((λ_ f).inv ×ₘ (ρ_ g).inv) ▷ braid X' Y' ≫ (braidNat (𝟙 X ≫ f) (g ≫ 𝟙 Y')).hom ≫
        braid X Y ◁ (tensorFun B).map₂ ((ρ_ g).hom ×ₘ (λ_ f).hom) := by
    rw [← n, ← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.inv_hom_id,
      Iso.inv_hom_id, ← prod_id, PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp]
  rw [e, braidNat_comp]
  simp only [unitBlockMerge, blockUnitMerge, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]

/-- `b_{(f, g)}` through the merge `(f ⊗ U_Y) ⊙ (U_{X'} ⊗ g) ≅ f ⊗ g` (`blockUnitMerge`): the pasting of `b_{(f, U_Y)}` and `b_{(U_{X'}, g)}`, with
`blockUnitMerge f g`⁻¹ in front and `unitBlockMerge g f : (U_Y ⊗ f) ⊙ (g ⊗ U_{X'}) ≅ g ⊗ f` behind. `braidNat_comp f (𝟙 X') (𝟙 Y) g` and
`braidNat_natural (ρ_ f) (λ_ g)`. -/
theorem braidNat_blockUnitMerge_hom :
    (braidNat f g).hom =
      (blockUnitMerge f g).inv ▷ braid X' Y' ≫ (squarePaste (braidNat f (𝟙 Y)) (braidNat (𝟙 X') g)).hom ≫
        braid X Y ◁ (unitBlockMerge g f).hom := by
  have n := braidNat_natural (ρ_ f).hom (λ_ g).hom
  have e : (braidNat f g).hom =
      (tensorFun B).map₂ ((ρ_ f).inv ×ₘ (λ_ g).inv) ▷ braid X' Y' ≫ (braidNat (f ≫ 𝟙 X') (𝟙 Y ≫ g)).hom ≫
        braid X Y ◁ (tensorFun B).map₂ ((λ_ g).hom ×ₘ (ρ_ f).hom) := by
    rw [← n, ← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.inv_hom_id,
      Iso.inv_hom_id, ← prod_id, PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp]
  rw [e, braidNat_comp]
  simp only [unitBlockMerge, blockUnitMerge, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]

/-- **The braiding and the interchanger.** The two orders of the blocks `f`, `g` acting on different tensor factors cross the braiding alike:
`blockInterchange f g ▷ b` followed by the pasting of `b_{(f, U_Y)}`, `b_{(U_{X'}, g)}` is the pasting of `b_{(U_X, g)}`, `b_{(f, U_{Y'})}` followed by
`b ◁ blockInterchange g f` (both are `b_{(f, g)}` conjugated by the merges: `braidNat_unitBlockMerge_hom`, `braidNat_blockUnitMerge_hom`; the cell
the passive block of an opening crosses when it is carried back past the opened letters). -/
theorem braidNat_blockInterchange_hom :
    (blockInterchange f g).hom ▷ braid X' Y' ≫ (squarePaste (braidNat f (𝟙 Y)) (braidNat (𝟙 X') g)).hom =
      (squarePaste (braidNat (𝟙 X) g) (braidNat f (𝟙 Y'))).hom ≫ braid X Y ◁ (blockInterchange g f).inv := by
  have p₁ : (squarePaste (braidNat f (𝟙 Y)) (braidNat (𝟙 X') g)).hom =
      (blockUnitMerge f g).hom ▷ braid X' Y' ≫ (braidNat f g).hom ≫ braid X Y ◁ (unitBlockMerge g f).inv := by
    rw [braidNat_blockUnitMerge_hom f g]
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Category.comp_id]
  have p₂ : (squarePaste (braidNat (𝟙 X) g) (braidNat f (𝟙 Y'))).hom =
      (unitBlockMerge f g).hom ▷ braid X' Y' ≫ (braidNat f g).hom ≫ braid X Y ◁ (blockUnitMerge g f).inv := by
    rw [braidNat_unitBlockMerge_hom f g]
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Category.comp_id]
  rw [p₁, p₂]
  simp only [blockInterchange, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc]

end PassiveBlock

section TwoLetterOpened

/-! ### The braiding at a two-letter word whose second letter is opened

The shape of the opening halves of the swaps' transports: a two-letter word `(f₁ ⊗ g) ⊙ (f₂ ⊗ k)` (a coevaluation and a box in each slot), the second
slot's letters `g ⊙ k` opened by `θ : g ⊙ k ≅ w₁ ⊙ w₂ ⊙ w₃ ⊙ w₄ ⊙ w₅` (the inner opening `innerOpen` of a block), and the opened word distributed
into five letters with the passive block `f₂` carried back to the third — the cells of `omegaTopOpen` (`topOpenGen`, the slot before the braiding)
and of `omegaBotOpen` (`botOpenGen`, the slot after the braiding) with the data free. -/

variable {X X' X'' Y Y' Y'' Y₁ Y₂ Y₃ Y₄ : B} (f₁ : X ⟶ X') (f₂ : X' ⟶ X'') (g : Y ⟶ Y') (k : Y' ⟶ Y'')
  (w₁ : Y ⟶ Y₁) (w₂ : Y₁ ⟶ Y₂) (w₃ : Y₂ ⟶ Y₃) (w₄ : Y₃ ⟶ Y₄) (w₅ : Y₄ ⟶ Y'')
  (θ : g ≫ k ≅ w₁ ≫ w₂ ≫ w₃ ≫ w₄ ≫ w₅)

/-- The ten cells of `omegaTopOpen` with the data free: `(f₁ ⊗ g) ⊙ (f₂ ⊗ k) ≅ (U_X ⊗ w₁) ⊙ (f₁ ⊗ w₂) ⊙ (f₂ ⊗ w₃) ⊙ (U_{X''} ⊗ w₄) ⊙ (U_{X''} ⊗ w₅)` —
`unitBlockMerge⁻¹` (the passive block `f₂` after the second letter), `compTensorLeftId` (the second letter isolated in the slot `f₁ ⊗ (−)`), `θ` in that
slot, `tensorIdCompLeft⁻¹`, `compTensorLeftId⁻¹`, `tensorLeftComp⁻¹` twice (the opened word distributed), `blockInterchange` twice and `unitBlockMerge`
(the passive block carried back to the third letter). -/
def topOpenGen :
    (f₁ ⊗ₘ g) ≫ (f₂ ⊗ₘ k) ≅
      (𝟙 X ⊗ₘ w₁) ≫ (f₁ ⊗ₘ w₂) ≫ (f₂ ⊗ₘ w₃) ≫ (𝟙 X'' ⊗ₘ w₄) ≫ (𝟙 X'' ⊗ₘ w₅) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (f₁ ⊗ₘ g) (unitBlockMerge f₂ k).symm ≪⊗≫
    whiskerRightIso (compTensorLeftId f₁ g k) (f₂ ⊗ₘ 𝟙 Y'') ≪⊗≫
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f₁) θ)) (f₂ ⊗ₘ 𝟙 Y'') ≪⊗≫
    whiskerRightIso (tensorIdCompLeft f₁ w₁ (w₂ ≫ w₃ ≫ w₄ ≫ w₅)).symm (f₂ ⊗ₘ 𝟙 Y'') ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ w₁)
      (whiskerRightIso (compTensorLeftId f₁ w₂ (w₃ ≫ w₄ ≫ w₅)).symm (f₂ ⊗ₘ 𝟙 Y'')) ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ w₁) (whiskerLeftIso (f₁ ⊗ₘ w₂)
      (whiskerRightIso (tensorLeftComp X' w₃ (w₄ ≫ w₅)).symm (f₂ ⊗ₘ 𝟙 Y''))) ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ w₁) (whiskerLeftIso (f₁ ⊗ₘ w₂) (whiskerLeftIso (𝟙 X' ⊗ₘ w₃)
      (whiskerRightIso (tensorLeftComp X' w₄ w₅).symm (f₂ ⊗ₘ 𝟙 Y'')))) ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ w₁) (whiskerLeftIso (f₁ ⊗ₘ w₂) (whiskerLeftIso (𝟙 X' ⊗ₘ w₃)
      (whiskerLeftIso (𝟙 X' ⊗ₘ w₄) (blockInterchange f₂ w₅)))) ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ w₁) (whiskerLeftIso (f₁ ⊗ₘ w₂) (whiskerLeftIso (𝟙 X' ⊗ₘ w₃)
      (whiskerRightIso (blockInterchange f₂ w₄) (𝟙 X'' ⊗ₘ w₅)))) ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ w₁) (whiskerLeftIso (f₁ ⊗ₘ w₂)
      (whiskerRightIso (unitBlockMerge f₂ w₃) ((𝟙 X'' ⊗ₘ w₄) ≫ (𝟙 X'' ⊗ₘ w₅)))) ≪⊗≫
    Iso.refl _

/-- The ten cells of `omegaBotOpen` with the data free, the slots exchanged (after the braiding):
`(g ⊗ f₁) ⊙ (k ⊗ f₂) ≅ (w₁ ⊗ U_X) ⊙ (w₂ ⊗ f₁) ⊙ (w₃ ⊗ f₂) ⊙ (w₄ ⊗ U_{X''}) ⊙ (w₅ ⊗ U_{X''})` — `blockUnitMerge⁻¹`, `compTensorRightId`, `θ` in the slot
`(−) ⊗ f₁`, `tensorIdCompRight⁻¹`, `compTensorRightId⁻¹`, `tensorRightComp⁻¹` twice, `blockInterchange⁻¹` twice, `blockUnitMerge`. -/
def botOpenGen :
    (g ⊗ₘ f₁) ≫ (k ⊗ₘ f₂) ≅
      (w₁ ⊗ₘ 𝟙 X) ≫ (w₂ ⊗ₘ f₁) ≫ (w₃ ⊗ₘ f₂) ≫ (w₄ ⊗ₘ 𝟙 X'') ≫ (w₅ ⊗ₘ 𝟙 X'') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (g ⊗ₘ f₁) (blockUnitMerge k f₂).symm ≪⊗≫
    whiskerRightIso (compTensorRightId f₁ g k) (𝟙 Y'' ⊗ₘ f₂) ≪⊗≫
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod θ (Iso.refl f₁))) (𝟙 Y'' ⊗ₘ f₂) ≪⊗≫
    whiskerRightIso (tensorIdCompRight f₁ w₁ (w₂ ≫ w₃ ≫ w₄ ≫ w₅)).symm (𝟙 Y'' ⊗ₘ f₂) ≪⊗≫
    whiskerLeftIso (w₁ ⊗ₘ 𝟙 X)
      (whiskerRightIso (compTensorRightId f₁ w₂ (w₃ ≫ w₄ ≫ w₅)).symm (𝟙 Y'' ⊗ₘ f₂)) ≪⊗≫
    whiskerLeftIso (w₁ ⊗ₘ 𝟙 X) (whiskerLeftIso (w₂ ⊗ₘ f₁)
      (whiskerRightIso (tensorRightComp w₃ (w₄ ≫ w₅) X').symm (𝟙 Y'' ⊗ₘ f₂))) ≪⊗≫
    whiskerLeftIso (w₁ ⊗ₘ 𝟙 X) (whiskerLeftIso (w₂ ⊗ₘ f₁) (whiskerLeftIso (w₃ ⊗ₘ 𝟙 X')
      (whiskerRightIso (tensorRightComp w₄ w₅ X').symm (𝟙 Y'' ⊗ₘ f₂)))) ≪⊗≫
    whiskerLeftIso (w₁ ⊗ₘ 𝟙 X) (whiskerLeftIso (w₂ ⊗ₘ f₁) (whiskerLeftIso (w₃ ⊗ₘ 𝟙 X')
      (whiskerLeftIso (w₄ ⊗ₘ 𝟙 X') (blockInterchange w₅ f₂).symm))) ≪⊗≫
    whiskerLeftIso (w₁ ⊗ₘ 𝟙 X) (whiskerLeftIso (w₂ ⊗ₘ f₁) (whiskerLeftIso (w₃ ⊗ₘ 𝟙 X')
      (whiskerRightIso (blockInterchange w₄ f₂).symm (w₅ ⊗ₘ 𝟙 X'')))) ≪⊗≫
    whiskerLeftIso (w₁ ⊗ₘ 𝟙 X) (whiskerLeftIso (w₂ ⊗ₘ f₁)
      (whiskerRightIso (blockUnitMerge w₃ f₂) ((w₄ ⊗ₘ 𝟙 X'') ≫ (w₅ ⊗ₘ 𝟙 X'')))) ≪⊗≫
    Iso.refl _

/-- The braiding's cells at the five letters of the opened word, pasted (`squarePaste`, right-nested). -/
def fiveLetterNat :
    ((𝟙 X ⊗ₘ w₁) ≫ (f₁ ⊗ₘ w₂) ≫ (f₂ ⊗ₘ w₃) ≫ (𝟙 X'' ⊗ₘ w₄) ≫ (𝟙 X'' ⊗ₘ w₅)) ≫ braid X'' Y'' ≅
      braid X Y ≫ ((w₁ ⊗ₘ 𝟙 X) ≫ (w₂ ⊗ₘ f₁) ≫ (w₃ ⊗ₘ f₂) ≫ (w₄ ⊗ₘ 𝟙 X'') ≫ (w₅ ⊗ₘ 𝟙 X'')) :=
  squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (braidNat f₂ w₃)
    (squarePaste (braidNat (𝟙 X'') w₄) (braidNat (𝟙 X'') w₅))))

end TwoLetterOpened

/-! ### The reoriented bricks: a target-side tensorator absorbed into the braiding cell -/

section Reoriented

variable {X X' Y Y' Y'' : B}

theorem braidNat_unitBlockMerge_split (f : X ⟶ X') (g : Y ⟶ Y') :
    (braidNat f g).hom ≫ braid X Y ◁ (blockUnitMerge g f).inv =
      (unitBlockMerge f g).inv ▷ braid X' Y' ≫ (squarePaste (braidNat (𝟙 X) g) (braidNat f (𝟙 Y'))).hom := by
  rw [braidNat_unitBlockMerge_hom]; simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

theorem braidNat_unitBlockMerge_merge (f : X ⟶ X') (g : Y ⟶ Y') :
    (squarePaste (braidNat (𝟙 X) g) (braidNat f (𝟙 Y'))).hom ≫ braid X Y ◁ (blockUnitMerge g f).hom =
      (unitBlockMerge f g).hom ▷ braid X' Y' ≫ (braidNat f g).hom := by
  rw [braidNat_unitBlockMerge_hom]; simp only [Category.assoc, hom_inv_whiskerRight_assoc]

theorem braidNat_compTensorLeftId_merge (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (squarePaste (braidNat f g) (braidNat (𝟙 X') h)).hom ≫ braid X Y ◁ (compTensorRightId f g h).hom =
      (compTensorLeftId f g h).hom ▷ braid X' Y'' ≫ (braidNat f (g ≫ h)).hom := by
  rw [braidNat_compTensorLeftId_hom]; simp only [Category.assoc, hom_inv_whiskerRight_assoc]

theorem braidNat_tensorIdCompLeft_split (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (braidNat f (g ≫ h)).hom ≫ braid X Y ◁ (tensorIdCompRight f g h).inv =
      (tensorIdCompLeft f g h).inv ▷ braid X' Y'' ≫ (squarePaste (braidNat (𝟙 X) g) (braidNat f h)).hom := by
  rw [braidNat_tensorIdCompLeft_hom]; simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

theorem braidNat_compTensorLeftId_split (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (braidNat f (g ≫ h)).hom ≫ braid X Y ◁ (compTensorRightId f g h).inv =
      (compTensorLeftId f g h).inv ▷ braid X' Y'' ≫ (squarePaste (braidNat f g) (braidNat (𝟙 X') h)).hom := by
  rw [braidNat_compTensorLeftId_hom]; simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

theorem braidNat_tensorLeftComp_split (X : B) (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (braidNat (𝟙 X) (g ≫ h)).hom ≫ braid X Y ◁ (tensorRightComp g h X).inv =
      (tensorLeftComp X g h).inv ▷ braid X Y'' ≫ (squarePaste (braidNat (𝟙 X) g) (braidNat (𝟙 X) h)).hom := by
  rw [braidNat_tensorLeftComp_hom]; simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

end Reoriented

section TwoLetterOpenedProof

variable {X X' X'' Y Y' Y'' Y₁ Y₂ Y₃ Y₄ : B} (f₁ : X ⟶ X') (f₂ : X' ⟶ X'') (g : Y ⟶ Y') (k : Y' ⟶ Y'')
  (w₁ : Y ⟶ Y₁) (w₂ : Y₁ ⟶ Y₂) (w₃ : Y₂ ⟶ Y₃) (w₄ : Y₃ ⟶ Y₄) (w₅ : Y₄ ⟶ Y'')
  (θ : g ≫ k ≅ w₁ ≫ w₂ ≫ w₃ ≫ w₄ ≫ w₅)

/-- `botOpenGen` as the plain chain of its eighteen cells (ten tensorator cells and eight associators of `⊙`). -/
theorem botOpenGen_hom :
    (botOpenGen f₁ f₂ g k w₁ w₂ w₃ w₄ w₅ θ).hom =
      (g ⊗ₘ f₁) ◁ (blockUnitMerge k f₂).inv ≫
        (α_ (g ⊗ₘ f₁) (k ⊗ₘ 𝟙 X') (𝟙 Y'' ⊗ₘ f₂)).inv ≫
        (compTensorRightId f₁ g k).hom ▷ (𝟙 Y'' ⊗ₘ f₂) ≫
        (tensorFun B).map₂ (θ.hom ×ₘ 𝟙 f₁) ▷ (𝟙 Y'' ⊗ₘ f₂) ≫
        (tensorIdCompRight f₁ w₁ (w₂ ≫ w₃ ≫ w₄ ≫ w₅)).inv ▷ (𝟙 Y'' ⊗ₘ f₂) ≫
        (α_ (w₁ ⊗ₘ 𝟙 X) ((w₂ ≫ w₃ ≫ w₄ ≫ w₅) ⊗ₘ f₁) (𝟙 Y'' ⊗ₘ f₂)).hom ≫
        (w₁ ⊗ₘ 𝟙 X) ◁ ((compTensorRightId f₁ w₂ (w₃ ≫ w₄ ≫ w₅)).inv ▷ (𝟙 Y'' ⊗ₘ f₂)) ≫
        (w₁ ⊗ₘ 𝟙 X) ◁ (α_ (w₂ ⊗ₘ f₁) ((w₃ ≫ w₄ ≫ w₅) ⊗ₘ 𝟙 X') (𝟙 Y'' ⊗ₘ f₂)).hom ≫
        (w₁ ⊗ₘ 𝟙 X) ◁ ((w₂ ⊗ₘ f₁) ◁ ((tensorRightComp w₃ (w₄ ≫ w₅) X').inv ▷ (𝟙 Y'' ⊗ₘ f₂))) ≫
        (w₁ ⊗ₘ 𝟙 X) ◁ ((w₂ ⊗ₘ f₁) ◁ (α_ (w₃ ⊗ₘ 𝟙 X') ((w₄ ≫ w₅) ⊗ₘ 𝟙 X') (𝟙 Y'' ⊗ₘ f₂)).hom) ≫
        (w₁ ⊗ₘ 𝟙 X) ◁ ((w₂ ⊗ₘ f₁) ◁ ((w₃ ⊗ₘ 𝟙 X') ◁ ((tensorRightComp w₄ w₅ X').inv ▷ (𝟙 Y'' ⊗ₘ f₂)))) ≫
        (w₁ ⊗ₘ 𝟙 X) ◁ ((w₂ ⊗ₘ f₁) ◁ ((w₃ ⊗ₘ 𝟙 X') ◁ (α_ (w₄ ⊗ₘ 𝟙 X') (w₅ ⊗ₘ 𝟙 X') (𝟙 Y'' ⊗ₘ f₂)).hom)) ≫
        (w₁ ⊗ₘ 𝟙 X) ◁ ((w₂ ⊗ₘ f₁) ◁ ((w₃ ⊗ₘ 𝟙 X') ◁ ((w₄ ⊗ₘ 𝟙 X') ◁ (blockInterchange w₅ f₂).inv))) ≫
        (w₁ ⊗ₘ 𝟙 X) ◁ ((w₂ ⊗ₘ f₁) ◁ ((w₃ ⊗ₘ 𝟙 X') ◁ (α_ (w₄ ⊗ₘ 𝟙 X') (𝟙 Y₄ ⊗ₘ f₂) (w₅ ⊗ₘ 𝟙 X'')).inv)) ≫
        (w₁ ⊗ₘ 𝟙 X) ◁ ((w₂ ⊗ₘ f₁) ◁ ((w₃ ⊗ₘ 𝟙 X') ◁ ((blockInterchange w₄ f₂).inv ▷ (w₅ ⊗ₘ 𝟙 X'')))) ≫
        (w₁ ⊗ₘ 𝟙 X) ◁ ((w₂ ⊗ₘ f₁) ◁ ((w₃ ⊗ₘ 𝟙 X') ◁ (α_ (𝟙 Y₃ ⊗ₘ f₂) (w₄ ⊗ₘ 𝟙 X'') (w₅ ⊗ₘ 𝟙 X'')).hom)) ≫
        (w₁ ⊗ₘ 𝟙 X) ◁ ((w₂ ⊗ₘ f₁) ◁ (α_ (w₃ ⊗ₘ 𝟙 X') (𝟙 Y₃ ⊗ₘ f₂) ((w₄ ⊗ₘ 𝟙 X'') ≫ (w₅ ⊗ₘ 𝟙 X''))).inv) ≫
        (w₁ ⊗ₘ 𝟙 X) ◁ ((w₂ ⊗ₘ f₁) ◁ ((blockUnitMerge w₃ f₂).hom ▷ ((w₄ ⊗ₘ 𝟙 X'') ≫ (w₅ ⊗ₘ 𝟙 X'')))) := by
  simp only [botOpenGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

private theorem stage1 :
    (squarePaste (braidNat f₁ g) (braidNat f₂ k)).hom ≫ braid X Y ◁ ((g ⊗ₘ f₁) ◁ (blockUnitMerge k f₂).inv) =
      ((f₁ ⊗ₘ g) ◁ (unitBlockMerge f₂ k).inv) ▷ braid X'' Y'' ≫ (squarePaste (braidNat f₁ g) (squarePaste (braidNat (𝟙 X') k) (braidNat f₂ (𝟙 Y'')))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (braidNat_unitBlockMerge_split f₂ k)

private theorem stage2 :
    (squarePaste (braidNat f₁ g) (squarePaste (braidNat (𝟙 X') k) (braidNat f₂ (𝟙 Y'')))).hom ≫ braid X Y ◁ ((α_ (g ⊗ₘ f₁) (k ⊗ₘ 𝟙 X') (𝟙 Y'' ⊗ₘ f₂)).inv) =
      ((α_ (f₁ ⊗ₘ g) (𝟙 X' ⊗ₘ k) (f₂ ⊗ₘ 𝟙 Y'')).inv) ▷ braid X'' Y'' ≫ (squarePaste (squarePaste (braidNat f₁ g) (braidNat (𝟙 X') k)) (braidNat f₂ (𝟙 Y''))).hom :=
  squarePaste_nest_hom _ _ _

private theorem stage3 :
    (squarePaste (squarePaste (braidNat f₁ g) (braidNat (𝟙 X') k)) (braidNat f₂ (𝟙 Y''))).hom ≫ braid X Y ◁ ((compTensorRightId f₁ g k).hom ▷ (𝟙 Y'' ⊗ₘ f₂)) =
      ((compTensorLeftId f₁ g k).hom ▷ (f₂ ⊗ₘ 𝟙 Y'')) ▷ braid X'' Y'' ≫ (squarePaste (braidNat f₁ (g ≫ k)) (braidNat f₂ (𝟙 Y''))).hom :=
  squarePaste_conjFirst _ _ _ _ _ (braidNat_compTensorLeftId_merge f₁ g k)

private theorem stage4 :
    (squarePaste (braidNat f₁ (g ≫ k)) (braidNat f₂ (𝟙 Y''))).hom ≫ braid X Y ◁ ((tensorFun B).map₂ (θ.hom ×ₘ 𝟙 f₁) ▷ (𝟙 Y'' ⊗ₘ f₂)) =
      ((tensorFun B).map₂ (𝟙 f₁ ×ₘ θ.hom) ▷ (f₂ ⊗ₘ 𝟙 Y'')) ▷ braid X'' Y'' ≫ (squarePaste (braidNat f₁ (w₁ ≫ w₂ ≫ w₃ ≫ w₄ ≫ w₅)) (braidNat f₂ (𝟙 Y''))).hom :=
  squarePaste_conjFirst _ _ _ _ _ (braidNat_natural (𝟙 f₁) θ.hom).symm

private theorem stage5 :
    (squarePaste (braidNat f₁ (w₁ ≫ w₂ ≫ w₃ ≫ w₄ ≫ w₅)) (braidNat f₂ (𝟙 Y''))).hom ≫ braid X Y ◁ ((tensorIdCompRight f₁ w₁ (w₂ ≫ w₃ ≫ w₄ ≫ w₅)).inv ▷ (𝟙 Y'' ⊗ₘ f₂)) =
      ((tensorIdCompLeft f₁ w₁ (w₂ ≫ w₃ ≫ w₄ ≫ w₅)).inv ▷ (f₂ ⊗ₘ 𝟙 Y'')) ▷ braid X'' Y'' ≫ (squarePaste (squarePaste (braidNat (𝟙 X) w₁) (braidNat f₁ (w₂ ≫ w₃ ≫ w₄ ≫ w₅))) (braidNat f₂ (𝟙 Y''))).hom :=
  squarePaste_conjFirst _ _ _ _ _ (braidNat_tensorIdCompLeft_split f₁ w₁ (w₂ ≫ w₃ ≫ w₄ ≫ w₅))

private theorem stage6 :
    (squarePaste (squarePaste (braidNat (𝟙 X) w₁) (braidNat f₁ (w₂ ≫ w₃ ≫ w₄ ≫ w₅))) (braidNat f₂ (𝟙 Y''))).hom ≫ braid X Y ◁ ((α_ (w₁ ⊗ₘ 𝟙 X) ((w₂ ≫ w₃ ≫ w₄ ≫ w₅) ⊗ₘ f₁) (𝟙 Y'' ⊗ₘ f₂)).hom) =
      ((α_ (𝟙 X ⊗ₘ w₁) (f₁ ⊗ₘ (w₂ ≫ w₃ ≫ w₄ ≫ w₅)) (f₂ ⊗ₘ 𝟙 Y'')).hom) ▷ braid X'' Y'' ≫ (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ (w₂ ≫ w₃ ≫ w₄ ≫ w₅)) (braidNat f₂ (𝟙 Y'')))).hom :=
  squarePaste_nest_hom' _ _ _

private theorem stage7 :
    (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ (w₂ ≫ w₃ ≫ w₄ ≫ w₅)) (braidNat f₂ (𝟙 Y'')))).hom ≫ braid X Y ◁ ((w₁ ⊗ₘ 𝟙 X) ◁ ((compTensorRightId f₁ w₂ (w₃ ≫ w₄ ≫ w₅)).inv ▷ (𝟙 Y'' ⊗ₘ f₂))) =
      ((𝟙 X ⊗ₘ w₁) ◁ ((compTensorLeftId f₁ w₂ (w₃ ≫ w₄ ≫ w₅)).inv ▷ (f₂ ⊗ₘ 𝟙 Y''))) ▷ braid X'' Y'' ≫ (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (squarePaste (braidNat f₁ w₂) (braidNat (𝟙 X') (w₃ ≫ w₄ ≫ w₅))) (braidNat f₂ (𝟙 Y'')))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjFirst _ _ _ _ _ (braidNat_compTensorLeftId_split f₁ w₂ (w₃ ≫ w₄ ≫ w₅)))

private theorem stage8 :
    (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (squarePaste (braidNat f₁ w₂) (braidNat (𝟙 X') (w₃ ≫ w₄ ≫ w₅))) (braidNat f₂ (𝟙 Y'')))).hom ≫ braid X Y ◁ ((w₁ ⊗ₘ 𝟙 X) ◁ (α_ (w₂ ⊗ₘ f₁) ((w₃ ≫ w₄ ≫ w₅) ⊗ₘ 𝟙 X') (𝟙 Y'' ⊗ₘ f₂)).hom) =
      ((𝟙 X ⊗ₘ w₁) ◁ (α_ (f₁ ⊗ₘ w₂) (𝟙 X' ⊗ₘ (w₃ ≫ w₄ ≫ w₅)) (f₂ ⊗ₘ 𝟙 Y'')).hom) ▷ braid X'' Y'' ≫ (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (braidNat (𝟙 X') (w₃ ≫ w₄ ≫ w₅)) (braidNat f₂ (𝟙 Y''))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_nest_hom' _ _ _)

private theorem stage9 :
    (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (braidNat (𝟙 X') (w₃ ≫ w₄ ≫ w₅)) (braidNat f₂ (𝟙 Y''))))).hom ≫ braid X Y ◁ ((w₁ ⊗ₘ 𝟙 X) ◁ ((w₂ ⊗ₘ f₁) ◁ ((tensorRightComp w₃ (w₄ ≫ w₅) X').inv ▷ (𝟙 Y'' ⊗ₘ f₂)))) =
      ((𝟙 X ⊗ₘ w₁) ◁ ((f₁ ⊗ₘ w₂) ◁ ((tensorLeftComp X' w₃ (w₄ ≫ w₅)).inv ▷ (f₂ ⊗ₘ 𝟙 Y'')))) ▷ braid X'' Y'' ≫ (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (squarePaste (braidNat (𝟙 X') w₃) (braidNat (𝟙 X') (w₄ ≫ w₅))) (braidNat f₂ (𝟙 Y''))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjFirst _ _ _ _ _ (braidNat_tensorLeftComp_split X' w₃ (w₄ ≫ w₅))))

private theorem stage10 :
    (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (squarePaste (braidNat (𝟙 X') w₃) (braidNat (𝟙 X') (w₄ ≫ w₅))) (braidNat f₂ (𝟙 Y''))))).hom ≫ braid X Y ◁ ((w₁ ⊗ₘ 𝟙 X) ◁ ((w₂ ⊗ₘ f₁) ◁ (α_ (w₃ ⊗ₘ 𝟙 X') ((w₄ ≫ w₅) ⊗ₘ 𝟙 X') (𝟙 Y'' ⊗ₘ f₂)).hom)) =
      ((𝟙 X ⊗ₘ w₁) ◁ ((f₁ ⊗ₘ w₂) ◁ (α_ (𝟙 X' ⊗ₘ w₃) (𝟙 X' ⊗ₘ (w₄ ≫ w₅)) (f₂ ⊗ₘ 𝟙 Y'')).hom)) ▷ braid X'' Y'' ≫ (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (braidNat (𝟙 X') w₃) (squarePaste (braidNat (𝟙 X') (w₄ ≫ w₅)) (braidNat f₂ (𝟙 Y'')))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_nest_hom' _ _ _))

private theorem stage11 :
    (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (braidNat (𝟙 X') w₃) (squarePaste (braidNat (𝟙 X') (w₄ ≫ w₅)) (braidNat f₂ (𝟙 Y'')))))).hom ≫ braid X Y ◁ ((w₁ ⊗ₘ 𝟙 X) ◁ ((w₂ ⊗ₘ f₁) ◁ ((w₃ ⊗ₘ 𝟙 X') ◁ ((tensorRightComp w₄ w₅ X').inv ▷ (𝟙 Y'' ⊗ₘ f₂))))) =
      ((𝟙 X ⊗ₘ w₁) ◁ ((f₁ ⊗ₘ w₂) ◁ ((𝟙 X' ⊗ₘ w₃) ◁ ((tensorLeftComp X' w₄ w₅).inv ▷ (f₂ ⊗ₘ 𝟙 Y''))))) ▷ braid X'' Y'' ≫ (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (braidNat (𝟙 X') w₃) (squarePaste (squarePaste (braidNat (𝟙 X') w₄) (braidNat (𝟙 X') w₅)) (braidNat f₂ (𝟙 Y'')))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjFirst _ _ _ _ _ (braidNat_tensorLeftComp_split X' w₄ w₅))))

private theorem stage12 :
    (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (braidNat (𝟙 X') w₃) (squarePaste (squarePaste (braidNat (𝟙 X') w₄) (braidNat (𝟙 X') w₅)) (braidNat f₂ (𝟙 Y'')))))).hom ≫ braid X Y ◁ ((w₁ ⊗ₘ 𝟙 X) ◁ ((w₂ ⊗ₘ f₁) ◁ ((w₃ ⊗ₘ 𝟙 X') ◁ (α_ (w₄ ⊗ₘ 𝟙 X') (w₅ ⊗ₘ 𝟙 X') (𝟙 Y'' ⊗ₘ f₂)).hom))) =
      ((𝟙 X ⊗ₘ w₁) ◁ ((f₁ ⊗ₘ w₂) ◁ ((𝟙 X' ⊗ₘ w₃) ◁ (α_ (𝟙 X' ⊗ₘ w₄) (𝟙 X' ⊗ₘ w₅) (f₂ ⊗ₘ 𝟙 Y'')).hom))) ▷ braid X'' Y'' ≫ (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (braidNat (𝟙 X') w₃) (squarePaste (braidNat (𝟙 X') w₄) (squarePaste (braidNat (𝟙 X') w₅) (braidNat f₂ (𝟙 Y''))))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_nest_hom' _ _ _)))

private theorem stage13 :
    (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (braidNat (𝟙 X') w₃) (squarePaste (braidNat (𝟙 X') w₄) (squarePaste (braidNat (𝟙 X') w₅) (braidNat f₂ (𝟙 Y''))))))).hom ≫ braid X Y ◁ ((w₁ ⊗ₘ 𝟙 X) ◁ ((w₂ ⊗ₘ f₁) ◁ ((w₃ ⊗ₘ 𝟙 X') ◁ ((w₄ ⊗ₘ 𝟙 X') ◁ (blockInterchange w₅ f₂).inv)))) =
      ((𝟙 X ⊗ₘ w₁) ◁ ((f₁ ⊗ₘ w₂) ◁ ((𝟙 X' ⊗ₘ w₃) ◁ ((𝟙 X' ⊗ₘ w₄) ◁ (blockInterchange f₂ w₅).hom)))) ▷ braid X'' Y'' ≫ (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (braidNat (𝟙 X') w₃) (squarePaste (braidNat (𝟙 X') w₄) (squarePaste (braidNat f₂ (𝟙 Y₄)) (braidNat (𝟙 X'') w₅)))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (braidNat_blockInterchange_hom f₂ w₅).symm)))

private theorem stage14 :
    (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (braidNat (𝟙 X') w₃) (squarePaste (braidNat (𝟙 X') w₄) (squarePaste (braidNat f₂ (𝟙 Y₄)) (braidNat (𝟙 X'') w₅)))))).hom ≫ braid X Y ◁ ((w₁ ⊗ₘ 𝟙 X) ◁ ((w₂ ⊗ₘ f₁) ◁ ((w₃ ⊗ₘ 𝟙 X') ◁ (α_ (w₄ ⊗ₘ 𝟙 X') (𝟙 Y₄ ⊗ₘ f₂) (w₅ ⊗ₘ 𝟙 X'')).inv))) =
      ((𝟙 X ⊗ₘ w₁) ◁ ((f₁ ⊗ₘ w₂) ◁ ((𝟙 X' ⊗ₘ w₃) ◁ (α_ (𝟙 X' ⊗ₘ w₄) (f₂ ⊗ₘ 𝟙 Y₄) (𝟙 X'' ⊗ₘ w₅)).inv))) ▷ braid X'' Y'' ≫ (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (braidNat (𝟙 X') w₃) (squarePaste (squarePaste (braidNat (𝟙 X') w₄) (braidNat f₂ (𝟙 Y₄))) (braidNat (𝟙 X'') w₅))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_nest_hom _ _ _)))

private theorem stage15 :
    (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (braidNat (𝟙 X') w₃) (squarePaste (squarePaste (braidNat (𝟙 X') w₄) (braidNat f₂ (𝟙 Y₄))) (braidNat (𝟙 X'') w₅))))).hom ≫ braid X Y ◁ ((w₁ ⊗ₘ 𝟙 X) ◁ ((w₂ ⊗ₘ f₁) ◁ ((w₃ ⊗ₘ 𝟙 X') ◁ ((blockInterchange w₄ f₂).inv ▷ (w₅ ⊗ₘ 𝟙 X''))))) =
      ((𝟙 X ⊗ₘ w₁) ◁ ((f₁ ⊗ₘ w₂) ◁ ((𝟙 X' ⊗ₘ w₃) ◁ ((blockInterchange f₂ w₄).hom ▷ (𝟙 X'' ⊗ₘ w₅))))) ▷ braid X'' Y'' ≫ (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (braidNat (𝟙 X') w₃) (squarePaste (squarePaste (braidNat f₂ (𝟙 Y₃)) (braidNat (𝟙 X'') w₄)) (braidNat (𝟙 X'') w₅))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjFirst _ _ _ _ _ (braidNat_blockInterchange_hom f₂ w₄).symm)))

private theorem stage16 :
    (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (braidNat (𝟙 X') w₃) (squarePaste (squarePaste (braidNat f₂ (𝟙 Y₃)) (braidNat (𝟙 X'') w₄)) (braidNat (𝟙 X'') w₅))))).hom ≫ braid X Y ◁ ((w₁ ⊗ₘ 𝟙 X) ◁ ((w₂ ⊗ₘ f₁) ◁ ((w₃ ⊗ₘ 𝟙 X') ◁ (α_ (𝟙 Y₃ ⊗ₘ f₂) (w₄ ⊗ₘ 𝟙 X'') (w₅ ⊗ₘ 𝟙 X'')).hom))) =
      ((𝟙 X ⊗ₘ w₁) ◁ ((f₁ ⊗ₘ w₂) ◁ ((𝟙 X' ⊗ₘ w₃) ◁ (α_ (f₂ ⊗ₘ 𝟙 Y₃) (𝟙 X'' ⊗ₘ w₄) (𝟙 X'' ⊗ₘ w₅)).hom))) ▷ braid X'' Y'' ≫ (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (braidNat (𝟙 X') w₃) (squarePaste (braidNat f₂ (𝟙 Y₃)) (squarePaste (braidNat (𝟙 X'') w₄) (braidNat (𝟙 X'') w₅)))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_nest_hom' _ _ _)))

private theorem stage17 :
    (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (braidNat (𝟙 X') w₃) (squarePaste (braidNat f₂ (𝟙 Y₃)) (squarePaste (braidNat (𝟙 X'') w₄) (braidNat (𝟙 X'') w₅)))))).hom ≫ braid X Y ◁ ((w₁ ⊗ₘ 𝟙 X) ◁ ((w₂ ⊗ₘ f₁) ◁ (α_ (w₃ ⊗ₘ 𝟙 X') (𝟙 Y₃ ⊗ₘ f₂) ((w₄ ⊗ₘ 𝟙 X'') ≫ (w₅ ⊗ₘ 𝟙 X''))).inv)) =
      ((𝟙 X ⊗ₘ w₁) ◁ ((f₁ ⊗ₘ w₂) ◁ (α_ (𝟙 X' ⊗ₘ w₃) (f₂ ⊗ₘ 𝟙 Y₃) ((𝟙 X'' ⊗ₘ w₄) ≫ (𝟙 X'' ⊗ₘ w₅))).inv)) ▷ braid X'' Y'' ≫ (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (squarePaste (braidNat (𝟙 X') w₃) (braidNat f₂ (𝟙 Y₃))) (squarePaste (braidNat (𝟙 X'') w₄) (braidNat (𝟙 X'') w₅))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_nest_hom _ _ _))

private theorem stage18 :
    (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (squarePaste (braidNat (𝟙 X') w₃) (braidNat f₂ (𝟙 Y₃))) (squarePaste (braidNat (𝟙 X'') w₄) (braidNat (𝟙 X'') w₅))))).hom ≫ braid X Y ◁ ((w₁ ⊗ₘ 𝟙 X) ◁ ((w₂ ⊗ₘ f₁) ◁ ((blockUnitMerge w₃ f₂).hom ▷ ((w₄ ⊗ₘ 𝟙 X'') ≫ (w₅ ⊗ₘ 𝟙 X''))))) =
      ((𝟙 X ⊗ₘ w₁) ◁ ((f₁ ⊗ₘ w₂) ◁ ((unitBlockMerge f₂ w₃).hom ▷ ((𝟙 X'' ⊗ₘ w₄) ≫ (𝟙 X'' ⊗ₘ w₅))))) ▷ braid X'' Y'' ≫ (squarePaste (braidNat (𝟙 X) w₁) (squarePaste (braidNat f₁ w₂) (squarePaste (braidNat f₂ w₃) (squarePaste (braidNat (𝟙 X'') w₄) (braidNat (𝟙 X'') w₅))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjFirst _ _ _ _ _ (braidNat_unitBlockMerge_merge f₂ w₃)))

/-- **The braiding at a two-letter word whose second letter is opened.** The pasting of `b_{(f₁, g)}`, `b_{(f₂, k)}` followed by the distribution of
the opened word after the braiding (`botOpenGen`) equals the distribution before the braiding (`topOpenGen`) followed by the pasting of the five
letter cells: `θ` crosses the braiding by `braidNat_natural`, and each tensorator cell of the two distributions is the one that a brick of this
module writes the compound cell through (`braidNat_unitBlockMerge_hom` at `(f₂, k)`, `braidNat_compTensorLeftId_hom` at `(f₁, g ⊙ k)`,
`braidNat_tensorIdCompLeft_hom` at `(f₁, w₁ ⊙ …)`, `braidNat_compTensorLeftId_hom` at `(f₁, w₂ ⊙ …)`, `braidNat_tensorLeftComp_hom` twice,
`braidNat_blockInterchange_hom` twice for the passive block, `braidNat_unitBlockMerge_hom` at `(f₂, w₃)`). The content of the opening half of
the swaps' transports (`stbs_transportA_open_weak`, with `(f₁, f₂, g, k) = (C'_R, M ⊗ 1_R', C'_S, G ⊗ 1_S')` and `θ = innerOpen dS dP N Q`). -/
theorem braidNat_two_open_five :
    (squarePaste (braidNat f₁ g) (braidNat f₂ k)).hom ≫ braid X Y ◁ (botOpenGen f₁ f₂ g k w₁ w₂ w₃ w₄ w₅ θ).hom =
      (topOpenGen f₁ f₂ g k w₁ w₂ w₃ w₄ w₅ θ).hom ▷ braid X'' Y'' ≫ (fiveLetterNat f₁ f₂ w₁ w₂ w₃ w₄ w₅).hom := by
  rw [botOpenGen_hom]
  simp only [whiskerLeft_comp]
  rw [reassoc_of% stage1 f₁ f₂ g k, reassoc_of% stage2 f₁ f₂ g k, reassoc_of% stage3 f₁ f₂ g k, reassoc_of% stage4 f₁ f₂ g k w₁ w₂ w₃ w₄ w₅ θ, reassoc_of% stage5 f₁ f₂ w₁ w₂ w₃ w₄ w₅, reassoc_of% stage6 f₁ f₂ w₁ w₂ w₃ w₄ w₅, reassoc_of% stage7 f₁ f₂ w₁ w₂ w₃ w₄ w₅, reassoc_of% stage8 f₁ f₂ w₁ w₂ w₃ w₄ w₅, reassoc_of% stage9 f₁ f₂ w₁ w₂ w₃ w₄ w₅, reassoc_of% stage10 f₁ f₂ w₁ w₂ w₃ w₄ w₅, reassoc_of% stage11 f₁ f₂ w₁ w₂ w₃ w₄ w₅, reassoc_of% stage12 f₁ f₂ w₁ w₂ w₃ w₄ w₅, reassoc_of% stage13 f₁ f₂ w₁ w₂ w₃ w₄ w₅, reassoc_of% stage14 f₁ f₂ w₁ w₂ w₃ w₄ w₅, reassoc_of% stage15 f₁ f₂ w₁ w₂ w₃ w₄ w₅, reassoc_of% stage16 f₁ f₂ w₁ w₂ w₃ w₄ w₅, reassoc_of% stage17 f₁ f₂ w₁ w₂ w₃ w₄ w₅, stage18 f₁ f₂ w₁ w₂ w₃ w₄ w₅]
  simp only [topOpenGen, fiveLetterNat, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, comp_whiskerRight, Category.assoc]
  bicategory

/-- `braidNat_two_open_five` solved for the inverse of the two-letter pasting: the (s1)/(s2) direction of the swaps — the two compound
cells inverted, then the distribution before the braiding, equals the distribution after the braiding followed by the five inverted letter
cells. -/
theorem braidNat_two_open_five_inv :
    (squarePaste (braidNat f₁ g) (braidNat f₂ k)).inv ≫ (topOpenGen f₁ f₂ g k w₁ w₂ w₃ w₄ w₅ θ).hom ▷ braid X'' Y'' =
      braid X Y ◁ (botOpenGen f₁ f₂ g k w₁ w₂ w₃ w₄ w₅ θ).hom ≫ (fiveLetterNat f₁ f₂ w₁ w₂ w₃ w₄ w₅).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, braidNat_two_open_five, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end TwoLetterOpenedProof

section ReorientedMerge

variable {X X' Y Y' Y'' : B}

theorem braidNat_tensorIdCompLeft_merge (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (squarePaste (braidNat (𝟙 X) g) (braidNat f h)).hom ≫ braid X Y ◁ (tensorIdCompRight f g h).hom =
      (tensorIdCompLeft f g h).hom ▷ braid X' Y'' ≫ (braidNat f (g ≫ h)).hom := by
  rw [braidNat_tensorIdCompLeft_hom]; simp only [Category.assoc, hom_inv_whiskerRight_assoc]

theorem braidNat_tensorLeftComp_merge (X : B) (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (squarePaste (braidNat (𝟙 X) g) (braidNat (𝟙 X) h)).hom ≫ braid X Y ◁ (tensorRightComp g h X).hom =
      (tensorLeftComp X g h).hom ▷ braid X Y'' ≫ (braidNat (𝟙 X) (g ≫ h)).hom := by
  rw [braidNat_tensorLeftComp_hom]; simp only [Category.assoc, hom_inv_whiskerRight_assoc]

end ReorientedMerge

section TwoLetterClosed

/-! ### The braiding at a two-letter word whose second letter is closed

The mirror of the opened case at the evaluations: a two-letter word `(U_X ⊗ g) ⊙ (f ⊗ k)` (the carried closing word `g` and the evaluations
`f`, `k` of the two blocks), the second slot's letters `g ⊙ k` closed by `θ : g ⊙ k ≅ v₁ ⊙ v₂ ⊙ v₃ ⊙ v₄ ⊙ v₅` (`closeOpen`: three associators,
the pair of evaluations, `L_I`), and the closed word distributed into three letters, the three associators merged (`tensorLeftComp₃`) — the
cells of `omegaTopTail` after `strandShiftSecond` (`topCloseGen`, the slot before the braiding) and of `omegaBotTail` after `strandShiftFirst`
up to `evalTail` (`botCloseGen`, the slot after the braiding), with the data free. -/

variable {X X' Y Y' Y'' Y₁ Y₂ Y₃ Y₄ : B} (f : X ⟶ X') (g : Y ⟶ Y') (k : Y' ⟶ Y'')
  (v₁ : Y ⟶ Y₁) (v₂ : Y₁ ⟶ Y₂) (v₃ : Y₂ ⟶ Y₃) (v₄ : Y₃ ⟶ Y₄) (v₅ : Y₄ ⟶ Y'')
  (θ : g ≫ k ≅ v₁ ≫ v₂ ≫ v₃ ≫ v₄ ≫ v₅)

/-- The seven cells of `omegaTopTail` after `strandShiftSecond`, with the data free: `(U_X ⊗ g) ⊙ (f ⊗ k) ≅ (U_X ⊗ (v₁ ⊙ v₂ ⊙ v₃)) ⊙ (f ⊗ v₄) ⊙
(U_{X'} ⊗ v₅)` — `tensorIdCompLeft` (the second letter isolated in the slot `f ⊗ (−)`), `θ` in that slot, `tensorIdCompLeft⁻¹` three times and
`compTensorLeftId⁻¹` (the closed word distributed), `tensorLeftComp₃` (the three associators merged). -/
def topCloseGen :
    (𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ k) ≅ (𝟙 X ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ≫ (f ⊗ₘ v₄) ≫ (𝟙 X' ⊗ₘ v₅) :=
  tensorIdCompLeft f g k ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) θ) ≪≫
    (tensorIdCompLeft f v₁ (v₂ ≫ v₃ ≫ v₄ ≫ v₅)).symm ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ v₁) (tensorIdCompLeft f v₂ (v₃ ≫ v₄ ≫ v₅)).symm ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ v₁) (whiskerLeftIso (𝟙 X ⊗ₘ v₂) (tensorIdCompLeft f v₃ (v₄ ≫ v₅)).symm) ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ v₁) (whiskerLeftIso (𝟙 X ⊗ₘ v₂) (whiskerLeftIso (𝟙 X ⊗ₘ v₃)
      (compTensorLeftId f v₄ v₅).symm)) ≪⊗≫
    whiskerRightIso (tensorLeftComp₃ X v₁ v₂ v₃) ((f ⊗ₘ v₄) ≫ (𝟙 X' ⊗ₘ v₅)) ≪⊗≫
    Iso.refl _

/-- The seven cells of `omegaBotTail` after `strandShiftFirst` and before `evalTail`, with the data free, the slots exchanged:
`(g ⊗ U_X) ⊙ (k ⊗ f) ≅ ((v₁ ⊙ v₂ ⊙ v₃) ⊗ U_X) ⊙ (v₄ ⊗ f) ⊙ (v₅ ⊗ U_{X'})` — `tensorIdCompRight`, `θ` in the slot `(−) ⊗ f`, `tensorIdCompRight⁻¹`
three times and `compTensorRightId⁻¹`, `tensorRightComp₃`. -/
def botCloseGen :
    (g ⊗ₘ 𝟙 X) ≫ (k ⊗ₘ f) ≅ ((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 X) ≫ (v₄ ⊗ₘ f) ≫ (v₅ ⊗ₘ 𝟙 X') :=
  tensorIdCompRight f g k ≪≫
    (tensorFun B).map₂Iso (Iso.prod θ (Iso.refl f)) ≪≫
    (tensorIdCompRight f v₁ (v₂ ≫ v₃ ≫ v₄ ≫ v₅)).symm ≪⊗≫
    whiskerLeftIso (v₁ ⊗ₘ 𝟙 X) (tensorIdCompRight f v₂ (v₃ ≫ v₄ ≫ v₅)).symm ≪⊗≫
    whiskerLeftIso (v₁ ⊗ₘ 𝟙 X) (whiskerLeftIso (v₂ ⊗ₘ 𝟙 X) (tensorIdCompRight f v₃ (v₄ ≫ v₅)).symm) ≪⊗≫
    whiskerLeftIso (v₁ ⊗ₘ 𝟙 X) (whiskerLeftIso (v₂ ⊗ₘ 𝟙 X) (whiskerLeftIso (v₃ ⊗ₘ 𝟙 X)
      (compTensorRightId f v₄ v₅).symm)) ≪⊗≫
    whiskerRightIso (tensorRightComp₃ v₁ v₂ v₃ X) ((v₄ ⊗ₘ f) ≫ (v₅ ⊗ₘ 𝟙 X')) ≪⊗≫
    Iso.refl _

/-- The braiding's cells at the three letters of the closed word, pasted. -/
def threeLetterNat :
    ((𝟙 X ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ≫ (f ⊗ₘ v₄) ≫ (𝟙 X' ⊗ₘ v₅)) ≫ braid X' Y'' ≅
      braid X Y ≫ (((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 X) ≫ (v₄ ⊗ₘ f) ≫ (v₅ ⊗ₘ 𝟙 X')) :=
  squarePaste (braidNat (𝟙 X) (v₁ ≫ v₂ ≫ v₃)) (squarePaste (braidNat f v₄) (braidNat (𝟙 X') v₅))

/-- `botCloseGen` as the plain chain of its ten cells (seven tensorator cells, two associators of `⊙`; `tensorRightComp₃` as its two merges). -/
theorem botCloseGen_hom :
    (botCloseGen f g k v₁ v₂ v₃ v₄ v₅ θ).hom =
      (tensorIdCompRight f g k).hom ≫
        (tensorFun B).map₂ (θ.hom ×ₘ 𝟙 f) ≫
        (tensorIdCompRight f v₁ (v₂ ≫ v₃ ≫ v₄ ≫ v₅)).inv ≫
        (v₁ ⊗ₘ 𝟙 X) ◁ (tensorIdCompRight f v₂ (v₃ ≫ v₄ ≫ v₅)).inv ≫
        (v₁ ⊗ₘ 𝟙 X) ◁ ((v₂ ⊗ₘ 𝟙 X) ◁ (tensorIdCompRight f v₃ (v₄ ≫ v₅)).inv) ≫
        (v₁ ⊗ₘ 𝟙 X) ◁ ((v₂ ⊗ₘ 𝟙 X) ◁ ((v₃ ⊗ₘ 𝟙 X) ◁ (compTensorRightId f v₄ v₅).inv)) ≫
        (v₁ ⊗ₘ 𝟙 X) ◁ (α_ (v₂ ⊗ₘ 𝟙 X) (v₃ ⊗ₘ 𝟙 X) ((v₄ ⊗ₘ f) ≫ (v₅ ⊗ₘ 𝟙 X'))).inv ≫
        (v₁ ⊗ₘ 𝟙 X) ◁ ((tensorRightComp v₂ v₃ X).hom ▷ ((v₄ ⊗ₘ f) ≫ (v₅ ⊗ₘ 𝟙 X'))) ≫
        (α_ (v₁ ⊗ₘ 𝟙 X) ((v₂ ≫ v₃) ⊗ₘ 𝟙 X) ((v₄ ⊗ₘ f) ≫ (v₅ ⊗ₘ 𝟙 X'))).inv ≫
        (tensorRightComp v₁ (v₂ ≫ v₃) X).hom ▷ ((v₄ ⊗ₘ f) ≫ (v₅ ⊗ₘ 𝟙 X')) := by
  simp only [botCloseGen, tensorRightComp₃, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

private theorem cstage1 :
    (squarePaste (braidNat (𝟙 X) g) (braidNat f k)).hom ≫ braid X Y ◁ ((tensorIdCompRight f g k).hom) =
      ((tensorIdCompLeft f g k).hom) ▷ braid X' Y'' ≫ (braidNat f (g ≫ k)).hom :=
  braidNat_tensorIdCompLeft_merge f g k

private theorem cstage2 :
    (braidNat f (g ≫ k)).hom ≫ braid X Y ◁ ((tensorFun B).map₂ (θ.hom ×ₘ 𝟙 f)) =
      ((tensorFun B).map₂ (𝟙 f ×ₘ θ.hom)) ▷ braid X' Y'' ≫ (braidNat f (v₁ ≫ v₂ ≫ v₃ ≫ v₄ ≫ v₅)).hom :=
  (braidNat_natural (𝟙 f) θ.hom).symm

private theorem cstage3 :
    (braidNat f (v₁ ≫ v₂ ≫ v₃ ≫ v₄ ≫ v₅)).hom ≫ braid X Y ◁ ((tensorIdCompRight f v₁ (v₂ ≫ v₃ ≫ v₄ ≫ v₅)).inv) =
      ((tensorIdCompLeft f v₁ (v₂ ≫ v₃ ≫ v₄ ≫ v₅)).inv) ▷ braid X' Y'' ≫ (squarePaste (braidNat (𝟙 X) v₁) (braidNat f (v₂ ≫ v₃ ≫ v₄ ≫ v₅))).hom :=
  braidNat_tensorIdCompLeft_split f v₁ (v₂ ≫ v₃ ≫ v₄ ≫ v₅)

private theorem cstage4 :
    (squarePaste (braidNat (𝟙 X) v₁) (braidNat f (v₂ ≫ v₃ ≫ v₄ ≫ v₅))).hom ≫ braid X Y ◁ ((v₁ ⊗ₘ 𝟙 X) ◁ (tensorIdCompRight f v₂ (v₃ ≫ v₄ ≫ v₅)).inv) =
      ((𝟙 X ⊗ₘ v₁) ◁ (tensorIdCompLeft f v₂ (v₃ ≫ v₄ ≫ v₅)).inv) ▷ braid X' Y'' ≫ (squarePaste (braidNat (𝟙 X) v₁) (squarePaste (braidNat (𝟙 X) v₂) (braidNat f (v₃ ≫ v₄ ≫ v₅)))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (braidNat_tensorIdCompLeft_split f v₂ (v₃ ≫ v₄ ≫ v₅))

private theorem cstage5 :
    (squarePaste (braidNat (𝟙 X) v₁) (squarePaste (braidNat (𝟙 X) v₂) (braidNat f (v₃ ≫ v₄ ≫ v₅)))).hom ≫ braid X Y ◁ ((v₁ ⊗ₘ 𝟙 X) ◁ ((v₂ ⊗ₘ 𝟙 X) ◁ (tensorIdCompRight f v₃ (v₄ ≫ v₅)).inv)) =
      ((𝟙 X ⊗ₘ v₁) ◁ ((𝟙 X ⊗ₘ v₂) ◁ (tensorIdCompLeft f v₃ (v₄ ≫ v₅)).inv)) ▷ braid X' Y'' ≫ (squarePaste (braidNat (𝟙 X) v₁) (squarePaste (braidNat (𝟙 X) v₂) (squarePaste (braidNat (𝟙 X) v₃) (braidNat f (v₄ ≫ v₅))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (braidNat_tensorIdCompLeft_split f v₃ (v₄ ≫ v₅)))

private theorem cstage6 :
    (squarePaste (braidNat (𝟙 X) v₁) (squarePaste (braidNat (𝟙 X) v₂) (squarePaste (braidNat (𝟙 X) v₃) (braidNat f (v₄ ≫ v₅))))).hom ≫ braid X Y ◁ ((v₁ ⊗ₘ 𝟙 X) ◁ ((v₂ ⊗ₘ 𝟙 X) ◁ ((v₃ ⊗ₘ 𝟙 X) ◁ (compTensorRightId f v₄ v₅).inv))) =
      ((𝟙 X ⊗ₘ v₁) ◁ ((𝟙 X ⊗ₘ v₂) ◁ ((𝟙 X ⊗ₘ v₃) ◁ (compTensorLeftId f v₄ v₅).inv))) ▷ braid X' Y'' ≫ (squarePaste (braidNat (𝟙 X) v₁) (squarePaste (braidNat (𝟙 X) v₂) (squarePaste (braidNat (𝟙 X) v₃) (squarePaste (braidNat f v₄) (braidNat (𝟙 X') v₅))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (braidNat_compTensorLeftId_split f v₄ v₅)))

private theorem cstage7 :
    (squarePaste (braidNat (𝟙 X) v₁) (squarePaste (braidNat (𝟙 X) v₂) (squarePaste (braidNat (𝟙 X) v₃) (squarePaste (braidNat f v₄) (braidNat (𝟙 X') v₅))))).hom ≫ braid X Y ◁ ((v₁ ⊗ₘ 𝟙 X) ◁ (α_ (v₂ ⊗ₘ 𝟙 X) (v₃ ⊗ₘ 𝟙 X) ((v₄ ⊗ₘ f) ≫ (v₅ ⊗ₘ 𝟙 X'))).inv) =
      ((𝟙 X ⊗ₘ v₁) ◁ (α_ (𝟙 X ⊗ₘ v₂) (𝟙 X ⊗ₘ v₃) ((f ⊗ₘ v₄) ≫ (𝟙 X' ⊗ₘ v₅))).inv) ▷ braid X' Y'' ≫ (squarePaste (braidNat (𝟙 X) v₁) (squarePaste (squarePaste (braidNat (𝟙 X) v₂) (braidNat (𝟙 X) v₃)) (squarePaste (braidNat f v₄) (braidNat (𝟙 X') v₅)))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_nest_hom _ _ _)

private theorem cstage8 :
    (squarePaste (braidNat (𝟙 X) v₁) (squarePaste (squarePaste (braidNat (𝟙 X) v₂) (braidNat (𝟙 X) v₃)) (squarePaste (braidNat f v₄) (braidNat (𝟙 X') v₅)))).hom ≫ braid X Y ◁ ((v₁ ⊗ₘ 𝟙 X) ◁ ((tensorRightComp v₂ v₃ X).hom ▷ ((v₄ ⊗ₘ f) ≫ (v₅ ⊗ₘ 𝟙 X')))) =
      ((𝟙 X ⊗ₘ v₁) ◁ ((tensorLeftComp X v₂ v₃).hom ▷ ((f ⊗ₘ v₄) ≫ (𝟙 X' ⊗ₘ v₅)))) ▷ braid X' Y'' ≫ (squarePaste (braidNat (𝟙 X) v₁) (squarePaste (braidNat (𝟙 X) (v₂ ≫ v₃)) (squarePaste (braidNat f v₄) (braidNat (𝟙 X') v₅)))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjFirst _ _ _ _ _ (braidNat_tensorLeftComp_merge X v₂ v₃))

private theorem cstage9 :
    (squarePaste (braidNat (𝟙 X) v₁) (squarePaste (braidNat (𝟙 X) (v₂ ≫ v₃)) (squarePaste (braidNat f v₄) (braidNat (𝟙 X') v₅)))).hom ≫ braid X Y ◁ ((α_ (v₁ ⊗ₘ 𝟙 X) ((v₂ ≫ v₃) ⊗ₘ 𝟙 X) ((v₄ ⊗ₘ f) ≫ (v₅ ⊗ₘ 𝟙 X'))).inv) =
      ((α_ (𝟙 X ⊗ₘ v₁) (𝟙 X ⊗ₘ (v₂ ≫ v₃)) ((f ⊗ₘ v₄) ≫ (𝟙 X' ⊗ₘ v₅))).inv) ▷ braid X' Y'' ≫ (squarePaste (squarePaste (braidNat (𝟙 X) v₁) (braidNat (𝟙 X) (v₂ ≫ v₃))) (squarePaste (braidNat f v₄) (braidNat (𝟙 X') v₅))).hom :=
  squarePaste_nest_hom _ _ _

private theorem cstage10 :
    (squarePaste (squarePaste (braidNat (𝟙 X) v₁) (braidNat (𝟙 X) (v₂ ≫ v₃))) (squarePaste (braidNat f v₄) (braidNat (𝟙 X') v₅))).hom ≫ braid X Y ◁ ((tensorRightComp v₁ (v₂ ≫ v₃) X).hom ▷ ((v₄ ⊗ₘ f) ≫ (v₅ ⊗ₘ 𝟙 X'))) =
      ((tensorLeftComp X v₁ (v₂ ≫ v₃)).hom ▷ ((f ⊗ₘ v₄) ≫ (𝟙 X' ⊗ₘ v₅))) ▷ braid X' Y'' ≫ (squarePaste (braidNat (𝟙 X) (v₁ ≫ v₂ ≫ v₃)) (squarePaste (braidNat f v₄) (braidNat (𝟙 X') v₅))).hom :=
  squarePaste_conjFirst _ _ _ _ _ (braidNat_tensorLeftComp_merge X v₁ (v₂ ≫ v₃))

/-- **The braiding at a two-letter word whose second letter is closed.** The pasting of `b_{(U_X, g)}`, `b_{(f, k)}` followed by the distribution
of the closed word after the braiding (`botCloseGen`) equals the distribution before the braiding (`topCloseGen`) followed by the pasting of the
three letter cells — the mirror of `braidNat_two_open_five` at the evaluations: `θ` crosses the braiding by `braidNat_natural`, and each tensorator
cell of the two distributions is one brick (`braidNat_tensorIdCompLeft_merge/_split`, `braidNat_compTensorLeftId_split`,
`braidNat_tensorLeftComp_merge` twice for `tensorLeftComp₃`). The content of the E-level of the swaps' transports (`stbs_transportA_close_weak`
step (2), with `(f, g, k) = (E'_S, U_{R'} ⊗ φ_P, E'_R)`, `θ = closeOpen dR dP`, the letters `(U, ψ)`, `(E'_S, E'_R ⊗ E'_P)`, `(U, L_I)` those of
`swapBotBlock`, `stbs_botNat E'_R E'_P E'_S` and `unitSwapBotSuf`). -/
theorem braidNat_two_close_three :
    (squarePaste (braidNat (𝟙 X) g) (braidNat f k)).hom ≫ braid X Y ◁ (botCloseGen f g k v₁ v₂ v₃ v₄ v₅ θ).hom =
      (topCloseGen f g k v₁ v₂ v₃ v₄ v₅ θ).hom ▷ braid X' Y'' ≫ (threeLetterNat f v₁ v₂ v₃ v₄ v₅).hom := by
  rw [botCloseGen_hom]
  simp only [whiskerLeft_comp]
  rw [reassoc_of% cstage1 f g k, reassoc_of% cstage2 f g k v₁ v₂ v₃ v₄ v₅ θ, reassoc_of% cstage3 f v₁ v₂ v₃ v₄ v₅, reassoc_of% cstage4 f v₁ v₂ v₃ v₄ v₅, reassoc_of% cstage5 f v₁ v₂ v₃ v₄ v₅, reassoc_of% cstage6 f v₁ v₂ v₃ v₄ v₅, reassoc_of% cstage7 f v₁ v₂ v₃ v₄ v₅, reassoc_of% cstage8 f v₁ v₂ v₃ v₄ v₅, reassoc_of% cstage9 f v₁ v₂ v₃ v₄ v₅, cstage10 f v₁ v₂ v₃ v₄ v₅]
  simp only [topCloseGen, threeLetterNat, tensorLeftComp₃, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, comp_whiskerRight, Category.assoc]
  bicategory

/-- `braidNat_two_close_three` solved for the inverse of the two-letter pasting (the direction of (s4) and of the intrinsic swap's E-level cells). -/
theorem braidNat_two_close_three_inv :
    (squarePaste (braidNat (𝟙 X) g) (braidNat f k)).inv ≫ (topCloseGen f g k v₁ v₂ v₃ v₄ v₅ θ).hom ▷ braid X' Y'' =
      braid X Y ◁ (botCloseGen f g k v₁ v₂ v₃ v₄ v₅ θ).hom ≫ (threeLetterNat f v₁ v₂ v₃ v₄ v₅).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, braidNat_two_close_three, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end TwoLetterClosed

end Cattrace.BraidedMonoidalBicategory
