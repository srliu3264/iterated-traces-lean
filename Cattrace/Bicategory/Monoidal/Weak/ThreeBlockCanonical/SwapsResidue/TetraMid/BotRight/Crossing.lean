import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotCompFirst
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.DPassLetters

/-!
# The residue (Σ), middle tetrahedron T3, region BOT-BR: 2-cells crossing a braiding (generic)

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT-BR, part `TetraMid/BotRight/Crossing`: G2 hand sg, 2026-12-02; plan
`lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §13, §14. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111); the braiding is a pseudonatural transformation (Stay,
`literature/stay-compact-closed-bicategories/src/ccb.tex`, Definition of a braided monoidal bicategory).

For a 1-cell `f : P ⟶ Q` and an object `W` write `cr(f) = (braidNat f (𝟙 W)).inv : b_{P,W} ⊙ (U_W ⊗ f) ⟶ (f ⊗ U_W) ⊙ b_{Q,W}` (the cell that
carries `f` back across the braiding of `W`). Three statements on free letters, the prisms of region BR:

* `braidNat_inv_comp_split` — `cr(g ⊙ h)` between the tensorators is `cr(g)` then `cr(h)` (the composition axiom of `b`: landed
  `braidNat_tensorRightComp_split`, inverted);
* `braidNat_inv_whiskered_unit` — a whiskered unit `U_W ⊗ η` (`whiskerLeftEquivUnit`) carried across the braiding is the whiskered unit
  `η ⊗ U_W` (`whiskerRightEquivUnit`): `braidNat_natural` at `η`, the composition axiom and the unit axiom `braidNat_id_id_inv` of `b`;
* `braidNat_inv_iso₃₂` — a 2-cell `e : s₁ ⊙ s₂ ⊙ s₃ ≅ t₁ ⊙ t₂` carried across the braiding: `U_W ⊗ e` (`tensorLeftIso₃₂`) behind it is
  `e ⊗ U_W` (`tensorRightIso₃₂`) in front of it: `braidNat_natural` at `e`, `braidNat_comp₃_unit_eq_pass` and the composition axiom.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The composition axiom of `b`, for the cells that carry 1-cells back across the braiding of `W`: between the tensorators, the cell at
`g ⊙ h` is the cell at `g` followed by the cell at `h`. Proof: the landed `braidNat_tensorRightComp_split W g h`, inverted. -/
theorem braidNat_inv_comp_split (W : B) {Y Y' Y'' : B} (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    𝟙 (braid Y W ≫ (𝟙 W ⊗ₘ g) ≫ (𝟙 W ⊗ₘ h)) ⊗≫ braid Y W ◁ (tensorLeftComp W g h).hom ⊗≫ (braidNat (g ≫ h) (𝟙 W)).inv ⊗≫
        (tensorRightComp g h W).inv ▷ braid Y'' W ⊗≫ 𝟙 ((g ⊗ₘ 𝟙 W) ≫ (h ⊗ₘ 𝟙 W) ≫ braid Y'' W) =
      𝟙 (braid Y W ≫ (𝟙 W ⊗ₘ g) ≫ (𝟙 W ⊗ₘ h)) ⊗≫ (braidNat g (𝟙 W)).inv ▷ (𝟙 W ⊗ₘ h) ⊗≫ (g ⊗ₘ 𝟙 W) ◁ (braidNat h (𝟙 W)).inv ⊗≫
        𝟙 ((g ⊗ₘ 𝟙 W) ≫ (h ⊗ₘ 𝟙 W) ≫ braid Y'' W) := by
  have h0 := braidNat_tensorRightComp_split W g h
  have key : braid Y W ◁ (tensorLeftComp W g h).hom ≫ (braidNat (g ≫ h) (𝟙 W)).inv ≫ (tensorRightComp g h W).inv ▷ braid Y'' W =
      (squarePaste (braidNat g (𝟙 W)) (braidNat h (𝟙 W))).inv := by
    calc braid Y W ◁ (tensorLeftComp W g h).hom ≫ (braidNat (g ≫ h) (𝟙 W)).inv ≫ (tensorRightComp g h W).inv ▷ braid Y'' W
        = braid Y W ◁ (tensorLeftComp W g h).hom ≫ (braidNat (g ≫ h) (𝟙 W)).inv ≫
            ((tensorRightComp g h W).inv ▷ braid Y'' W ≫ (squarePaste (braidNat g (𝟙 W)) (braidNat h (𝟙 W))).hom) ≫
            (squarePaste (braidNat g (𝟙 W)) (braidNat h (𝟙 W))).inv := by simp
      _ = braid Y W ◁ (tensorLeftComp W g h).hom ≫ (braidNat (g ≫ h) (𝟙 W)).inv ≫
            ((braidNat (g ≫ h) (𝟙 W)).hom ≫ braid Y W ◁ (tensorLeftComp W g h).inv) ≫
            (squarePaste (braidNat g (𝟙 W)) (braidNat h (𝟙 W))).inv := by rw [h0]
      _ = _ := by simp
  refine Eq.trans ?_ (Eq.trans (congrArg (fun (t : braid Y W ≫ (𝟙 W ⊗ₘ g) ≫ (𝟙 W ⊗ₘ h) ⟶ ((g ⊗ₘ 𝟙 W) ≫ (h ⊗ₘ 𝟙 W)) ≫ braid Y'' W) =>
    𝟙 (braid Y W ≫ (𝟙 W ⊗ₘ g) ≫ (𝟙 W ⊗ₘ h)) ⊗≫ t ⊗≫ 𝟙 ((g ⊗ₘ 𝟙 W) ≫ (h ⊗ₘ 𝟙 W) ≫ braid Y'' W)) key) ?_)
  · bicategory
  · simp only [squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
    bicategory

/-- A whiskered unit carried across the braiding of `W`: for `η : 𝟙 P ≅ e' ⊙ e`, opening `(U_W ⊗ e') ⊙ (U_W ⊗ e)` behind `b_{P,W}`
(`whiskerLeftEquivUnit W η`), carrying `e'` and `e` back across the braiding and closing `(e' ⊗ U_W) ⊙ (e ⊗ U_W)` in front of it
(`whiskerRightEquivUnit η W`, inverted) is the identity of `b_{P,W}`. Proof: the two carrying cells are the cell at `e' ⊙ e` between the
tensorators (`braidNat_tensorRightComp_split`); `braidNat_natural` at `(η, 𝟙)` turns it into the cell at `(U_P, U_W)`, which is the two unit
constraints of `⊗` (`braidNat_id_id_inv`); the tensorators and the unit constraints cancel those of the two whiskered units. -/
theorem braidNat_inv_whiskered_unit (W : B) {P Q : B} {e' : P ⟶ Q} {e : Q ⟶ P} (η : 𝟙 P ≅ e' ≫ e) :
    𝟙 (braid P W) ⊗≫ braid P W ◁ (whiskerLeftEquivUnit W η).hom ⊗≫ (braidNat e' (𝟙 W)).inv ▷ (𝟙 W ⊗ₘ e) ⊗≫
        (e' ⊗ₘ 𝟙 W) ◁ (braidNat e (𝟙 W)).inv ⊗≫ (whiskerRightEquivUnit η W).inv ▷ braid P W ⊗≫ 𝟙 (braid P W) =
      𝟙 (braid P W) := by
  have hs := braidNat_inv_comp_split W e' e
  have hn := braidNat_natural η.hom (𝟙 (𝟙 W))
  have hi := braidNat_id_id_inv P W
  have hn' : braid P W ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η.hom) ≫ (braidNat (e' ≫ e) (𝟙 W)).inv =
      (braidNat (𝟙 P) (𝟙 W)).inv ≫ (tensorFun B).map₂ (η.hom ×ₘ 𝟙 (𝟙 W)) ▷ braid P W := by
    rw [Iso.comp_inv_eq, Category.assoc, hn, Iso.inv_hom_id_assoc]
  have key : braid P W ◁ ((whiskerLeftEquivUnit W η).hom ≫ (tensorLeftComp W e' e).hom) ≫ (braidNat (e' ≫ e) (𝟙 W)).inv ≫
      ((tensorRightComp e' e W).inv ≫ (whiskerRightEquivUnit η W).inv) ▷ braid P W = (ρ_ (braid P W)).hom ≫ (λ_ (braid P W)).inv := by
    simp only [whiskerLeftEquivUnit, whiskerRightEquivUnit, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
      Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeft_comp, comp_whiskerRight]
    rw [reassoc_of% hn', hi]
    simp only [Category.assoc, ← comp_whiskerRight, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp,
      ← PrelaxFunctor.map₂_comp_assoc]
    have hid : (η.hom ×ₘ 𝟙 (𝟙 W)) ≫ (η.inv ×ₘ 𝟙 (𝟙 W)) = 𝟙 (𝟙 P, 𝟙 W) := by
      ext <;> simp
    rw [hid, PrelaxFunctor.map₂_id, Category.id_comp, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]
  refine Eq.trans ?_ (Eq.trans (congrArg (fun (t : braid P W ≫ 𝟙 (W ⊗ P) ⟶ 𝟙 (P ⊗ W) ≫ braid P W) =>
    𝟙 (braid P W) ⊗≫ t ⊗≫ 𝟙 (braid P W)) key) ?_)
  · refine Eq.trans ?_ (congrArg (fun (t : braid P W ≫ (𝟙 W ⊗ₘ e') ≫ (𝟙 W ⊗ₘ e) ⟶ (e' ⊗ₘ 𝟙 W) ≫ (e ⊗ₘ 𝟙 W) ≫ braid P W) =>
      𝟙 (braid P W) ⊗≫ braid P W ◁ (whiskerLeftEquivUnit W η).hom ⊗≫ t ⊗≫ (whiskerRightEquivUnit η W).inv ▷ braid P W ⊗≫
        𝟙 (braid P W)) hs.symm) |>.trans ?_
    · bicategory
    · bicategory
  · bicategory

/-- A 2-cell between composites carried across the braiding of `W`: for `e : s₁ ⊙ s₂ ⊙ s₃ ≅ t₁ ⊙ t₂`, replacing `(U_W ⊗ t₁) ⊙ (U_W ⊗ t₂)` by
the three whiskered `s` behind `b` (`tensorLeftIso₃₂ W e`, inverted), carrying the three back across the braiding and applying `e ⊗ U_W` in front
of it (`tensorRightIso₃₂ e W`) is carrying `t₁` and `t₂` back across the braiding. Proof: the three carrying cells are the cell at
`s₁ ⊙ s₂ ⊙ s₃` between the tensorators (landed `braidNat_comp₃_unit_eq_pass`), the two on the right the cell at `t₁ ⊙ t₂`
(`braidNat_inv_comp_split`); `braidNat_natural` at `(e, 𝟙)`; `tensorLeftIso₃₂`, `tensorRightIso₃₂` are `U_W ⊗ e`, `e ⊗ U_W` between the same
tensorators. -/
theorem braidNat_inv_iso₃₂ (W : B) {Y₀ Y₁ Y₂ Y₃ U : B} {s₁ : Y₀ ⟶ Y₁} {s₂ : Y₁ ⟶ Y₂} {s₃ : Y₂ ⟶ Y₃} {t₁ : Y₀ ⟶ U} {t₂ : U ⟶ Y₃}
    (e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂) :
    𝟙 (braid Y₀ W ≫ (𝟙 W ⊗ₘ t₁) ≫ (𝟙 W ⊗ₘ t₂)) ⊗≫ braid Y₀ W ◁ (tensorLeftIso₃₂ W e).inv ⊗≫
        (braidNat s₁ (𝟙 W)).inv ▷ ((𝟙 W ⊗ₘ s₂) ≫ (𝟙 W ⊗ₘ s₃)) ⊗≫ (s₁ ⊗ₘ 𝟙 W) ◁ ((braidNat s₂ (𝟙 W)).inv ▷ (𝟙 W ⊗ₘ s₃)) ⊗≫
        ((s₁ ⊗ₘ 𝟙 W) ≫ (s₂ ⊗ₘ 𝟙 W)) ◁ (braidNat s₃ (𝟙 W)).inv ⊗≫ (tensorRightIso₃₂ e W).hom ▷ braid Y₃ W ⊗≫
        𝟙 ((t₁ ⊗ₘ 𝟙 W) ≫ (t₂ ⊗ₘ 𝟙 W) ≫ braid Y₃ W) =
      𝟙 (braid Y₀ W ≫ (𝟙 W ⊗ₘ t₁) ≫ (𝟙 W ⊗ₘ t₂)) ⊗≫ (braidNat t₁ (𝟙 W)).inv ▷ (𝟙 W ⊗ₘ t₂) ⊗≫ (t₁ ⊗ₘ 𝟙 W) ◁ (braidNat t₂ (𝟙 W)).inv ⊗≫
        𝟙 ((t₁ ⊗ₘ 𝟙 W) ≫ (t₂ ⊗ₘ 𝟙 W) ≫ braid Y₃ W) := by
  have hs := braidNat_inv_comp_split W t₁ t₂
  have hn := braidNat_natural e.hom (𝟙 (𝟙 W))
  have hn' : braid Y₀ W ◁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) e)).inv ≫ (braidNat (s₁ ≫ s₂ ≫ s₃) (𝟙 W)).inv ≫
      ((tensorFun B).map₂Iso (Iso.prod e (Iso.refl (𝟙 W)))).hom ▷ braid Y₃ W = (braidNat (t₁ ≫ t₂) (𝟙 W)).inv := by
    have hn2 : ((tensorFun B).map₂Iso (Iso.prod e (Iso.refl (𝟙 W)))).hom ▷ braid Y₃ W ≫ (braidNat (t₁ ≫ t₂) (𝟙 W)).hom =
        (braidNat (s₁ ≫ s₂ ≫ s₃) (𝟙 W)).hom ≫ braid Y₀ W ◁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) e)).hom := hn
    rw [← cancel_mono (braidNat (t₁ ≫ t₂) (𝟙 W)).hom, Category.assoc, Category.assoc, hn2, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      whiskerLeft_inv_hom]
  have hp : (braidNat (s₁ ≫ s₂ ≫ s₃) (𝟙 W)).inv =
      𝟙 (braid Y₀ W ≫ (𝟙 W ⊗ₘ (s₁ ≫ s₂ ≫ s₃))) ⊗≫ braid Y₀ W ◁ (tensorLeftComp₃ W s₁ s₂ s₃).inv ⊗≫
        (braidNat s₁ (𝟙 W)).inv ▷ ((𝟙 W ⊗ₘ s₂) ≫ (𝟙 W ⊗ₘ s₃)) ⊗≫ (s₁ ⊗ₘ 𝟙 W) ◁ ((braidNat s₂ (𝟙 W)).inv ▷ (𝟙 W ⊗ₘ s₃)) ⊗≫
        ((s₁ ⊗ₘ 𝟙 W) ≫ (s₂ ⊗ₘ 𝟙 W)) ◁ (braidNat s₃ (𝟙 W)).inv ⊗≫ (tensorRightComp₃ s₁ s₂ s₃ W).hom ▷ braid Y₃ W ⊗≫
        𝟙 (((s₁ ≫ s₂ ≫ s₃) ⊗ₘ 𝟙 W) ≫ braid Y₃ W) := by
    rw [braidNat_comp₃_unit_eq_pass W s₁ s₂ s₃]
    simp only [bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
    bicategory
  calc _ = 𝟙 (braid Y₀ W ≫ (𝟙 W ⊗ₘ t₁) ≫ (𝟙 W ⊗ₘ t₂)) ⊗≫ braid Y₀ W ◁ (tensorLeftComp W t₁ t₂).hom ⊗≫
          (braid Y₀ W ◁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) e)).inv ≫
            (𝟙 (braid Y₀ W ≫ (𝟙 W ⊗ₘ (s₁ ≫ s₂ ≫ s₃))) ⊗≫ braid Y₀ W ◁ (tensorLeftComp₃ W s₁ s₂ s₃).inv ⊗≫
              (braidNat s₁ (𝟙 W)).inv ▷ ((𝟙 W ⊗ₘ s₂) ≫ (𝟙 W ⊗ₘ s₃)) ⊗≫ (s₁ ⊗ₘ 𝟙 W) ◁ ((braidNat s₂ (𝟙 W)).inv ▷ (𝟙 W ⊗ₘ s₃)) ⊗≫
              ((s₁ ⊗ₘ 𝟙 W) ≫ (s₂ ⊗ₘ 𝟙 W)) ◁ (braidNat s₃ (𝟙 W)).inv ⊗≫ (tensorRightComp₃ s₁ s₂ s₃ W).hom ▷ braid Y₃ W ⊗≫
              𝟙 (((s₁ ≫ s₂ ≫ s₃) ⊗ₘ 𝟙 W) ≫ braid Y₃ W)) ≫
            ((tensorFun B).map₂Iso (Iso.prod e (Iso.refl (𝟙 W)))).hom ▷ braid Y₃ W) ⊗≫
          (tensorRightComp t₁ t₂ W).inv ▷ braid Y₃ W ⊗≫ 𝟙 ((t₁ ⊗ₘ 𝟙 W) ≫ (t₂ ⊗ₘ 𝟙 W) ≫ braid Y₃ W) := by
        simp only [tensorLeftIso₃₂, tensorRightIso₃₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
        bicategory
    _ = 𝟙 (braid Y₀ W ≫ (𝟙 W ⊗ₘ t₁) ≫ (𝟙 W ⊗ₘ t₂)) ⊗≫ braid Y₀ W ◁ (tensorLeftComp W t₁ t₂).hom ⊗≫
          (braidNat (t₁ ≫ t₂) (𝟙 W)).inv ⊗≫
          (tensorRightComp t₁ t₂ W).inv ▷ braid Y₃ W ⊗≫ 𝟙 ((t₁ ⊗ₘ 𝟙 W) ≫ (t₂ ⊗ₘ 𝟙 W) ≫ braid Y₃ W) := by
        rw [← hp, hn']
    _ = _ := hs

end Cattrace.BraidedMonoidalBicategory
