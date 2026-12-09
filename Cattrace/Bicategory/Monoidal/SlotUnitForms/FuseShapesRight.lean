import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseLift

/-!
# The slot bricks at the closed slot, part `FuseShapesRight`: the fuse shapes of the right identity's side-B stage squares

The right identity's side-B bridges (`gen_gamma1_slotRB_eq_bridges.py`, snapshot `outRB/`) open the conjugated slot region
`c1 ⊙ Zs ⊙ c2` by `slotConj` as a *fuse* of three events into one (`tlComp₃₁`, hom direction), where the left identity's side B
opened the fused sink by an *unfuse* (`tlComp₃₁ … ⁻¹`). Their grouped-step cores `g1eRBStg9A`, `g1eRBStg12A`, `g1eRBStg16A` are the
fuse laws of `FuseLift` read with the fuse cells in the hom direction. This part proves

* `tlComp₃₁_inv`: `(tlComp₃₁ X h)⁻¹` read backwards (the one-level twin of `tlComp₃₁_nested_inv`);
* `blockInterchange_fuse₃`: the interchange of a box with a fused event (the three-factor `blockInterchange_split`, the box twin
  of `sinkBottomPast_fuse₃`);
* the shape lemmas `fuse₃_stage_rest` (carries in the hom direction, the events passing the box forward) and
  `fuse₃_stage_rest_inv` (carries in the inverse direction, the events passing the sink backward): the generated form
  `three swaps ≫ Op_N = Op_{N-1} ≫ step` with `Op = fuse`, whiskered by the rest of the word, from the split identity `H` of
  `tlComp_lift_split₃` / `sinkBottomPast_fuse₃` / `blockInterchange_fuse₃`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section Fuse

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The merge `tlComp₃₁ X h`, `h : a ⊙ b ⊙ c ≅ d`, read backwards: the split `⊗(𝟙, h⁻¹)` of the merged event followed by the two
tensorators of `tensorLeftComp₃` (the one-level twin of `tlComp₃₁_nested_inv`). -/
theorem tlComp₃₁_inv (X : B) {Y Z₁ Z₂ W : B} {a : Y ⟶ Z₁} {b : Z₁ ⟶ Z₂} {c : Z₂ ⟶ W} {d : Y ⟶ W} (h : a ≫ b ≫ c ≅ d) :
    (tlComp₃₁ X h).inv =
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ h.inv) ≫ (tensorLeftComp X a (b ≫ c)).inv ≫
        (𝟙 X ⊗ₘ a) ◁ (tensorLeftComp X b c).inv := by
  simp only [tlComp₃₁, tensorLeftComp₃, tlWhisk, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    whiskerLeftIso_inv]

/-- **The interchange of a box with a fused event** (the three-factor `blockInterchange_split`, the box twin of
`sinkBottomPast_fuse₃`): for `h : g₁ ⊙ g₂ ⊙ g₃ ≅ g`, the unfuse `(tlComp₃₁ X h)⁻¹` of the entering event followed by the pasting
of the three interchanges is the interchange of `f` with `g` followed by the unfuse of the exiting event
(`blockInterchange_natural_right`, `blockInterchange_comp_right` twice). -/
theorem blockInterchange_fuse₃ {X X' Y Y₁ Y₂ Y₃ : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y₂} {g₃ : Y₂ ⟶ Y₃}
    {g : Y ⟶ Y₃} (h : g₁ ≫ g₂ ≫ g₃ ≅ g) :
    (tlComp₃₁ X h).inv ▷ (f ⊗ₘ 𝟙 Y₃) ≫
        (squarePaste (blockInterchange f g₁) (squarePaste (blockInterchange f g₂) (blockInterchange f g₃))).hom =
      (blockInterchange f g).hom ≫ (f ⊗ₘ 𝟙 Y) ◁ (tlComp₃₁ X' h).inv := by
  rw [tlComp₃₁_inv, tlComp₃₁_inv]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← blockInterchange_natural_right_assoc f h.inv, blockInterchange_comp_right f g₁ (g₂ ≫ g₃),
    blockInterchange_comp_right f g₂ g₃]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, squarePaste_hom, Category.assoc,
    whiskerLeft_comp, whiskerLeft_hom_inv_assoc]
  rw [associator_naturality_middle_assoc, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc]
  simp only [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]

end Fuse

section Shapes

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The fuse stage shape, carries forward** (the right identity's `g1eRBStg12A`, `16A` after the `≫`-normalization
`simp only [Category.assoc, whiskerLeft_comp]`): from the split identity `H` of the fuse `g` of the entering events, the carry
`C` of the fused event past `S`, the carries `C₁ C₂ C₃` of the factors and the fuse `dd` of the exiting events, the three
swaps (the last factor first) followed by the fuse after `S` equal the fuse before `S` followed by the fused carry, all
whiskered by the rest of the word. -/
theorem fuse₃_stage_rest {X R₁ R₂ R₃ P Q Q₁ Q₂ T : C} {F : X ⟶ R₃} {F₁ : X ⟶ R₁} {F₂ : R₁ ⟶ R₂} {F₃ : R₂ ⟶ R₃}
    {S₃ : R₃ ⟶ Q} {S₂ : R₂ ⟶ Q₂} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A : P ⟶ Q} {A₁ : P ⟶ Q₁} {A₂ : Q₁ ⟶ Q₂} {A₃ : Q₂ ⟶ Q}
    {g : F₁ ≫ F₂ ≫ F₃ ≅ F} {C : F ≫ S₃ ≅ S ≫ A} {C₃ : F₃ ≫ S₃ ≅ S₂ ≫ A₃} {C₂ : F₂ ≫ S₂ ≅ S₁ ≫ A₂}
    {C₁ : F₁ ≫ S₁ ≅ S ≫ A₁} {dd : A₁ ≫ A₂ ≫ A₃ ≅ A}
    (H : g.inv ▷ S₃ ≫ (squarePaste C₁ (squarePaste C₂ C₃)).hom = C.hom ≫ S ◁ dd.inv) (rest : Q ⟶ T) :
    F₁ ◁ F₂ ◁ (α_ F₃ S₃ rest).inv ≫ F₁ ◁ F₂ ◁ (C₃.hom ▷ rest) ≫ F₁ ◁ F₂ ◁ (α_ S₂ A₃ rest).hom ≫
        F₁ ◁ (α_ F₂ S₂ (A₃ ≫ rest)).inv ≫ F₁ ◁ (C₂.hom ▷ (A₃ ≫ rest)) ≫ F₁ ◁ (α_ S₁ A₂ (A₃ ≫ rest)).hom ≫
        (α_ F₁ S₁ (A₂ ≫ A₃ ≫ rest)).inv ≫ C₁.hom ▷ (A₂ ≫ A₃ ≫ rest) ≫ (α_ S A₁ (A₂ ≫ A₃ ≫ rest)).hom ≫
        S ◁ A₁ ◁ (α_ A₂ A₃ rest).inv ≫ S ◁ (α_ A₁ (A₂ ≫ A₃) rest).inv ≫ S ◁ (dd.hom ▷ rest) =
      F₁ ◁ (α_ F₂ F₃ (S₃ ≫ rest)).inv ≫ (α_ F₁ (F₂ ≫ F₃) (S₃ ≫ rest)).inv ≫ g.hom ▷ (S₃ ≫ rest) ≫
        (α_ F S₃ rest).inv ≫ C.hom ▷ rest ≫ (α_ S A rest).hom := by
  have H' : (squarePaste C₁ (squarePaste C₂ C₃)).hom ≫ S ◁ dd.hom = g.hom ▷ S₃ ≫ C.hom := by
    rw [← cancel_epi (g.inv ▷ S₃), ← Category.assoc, H, Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id,
      whiskerLeft_id, Category.comp_id, ← Category.assoc, inv_hom_whiskerRight, Category.id_comp]
  refine Eq.trans (b := F₁ ◁ (α_ F₂ F₃ (S₃ ≫ rest)).inv ≫ (α_ F₁ (F₂ ≫ F₃) (S₃ ≫ rest)).inv ≫
      (α_ (F₁ ≫ F₂ ≫ F₃) S₃ rest).inv ≫ (g.hom ▷ S₃ ≫ C.hom) ▷ rest ≫ (α_ S A rest).hom) ?_ ?_
  · rw [← H']
    simp only [squarePaste_hom, comp_whiskerRight, Category.assoc]
    bicategory
  · bicategory

/-- **The fuse stage shape, carries backward** (the right identity's `g1eRBStg9A`, the events passing the sink from after
it to before it, after the `≫`-normalization `simp only [Category.assoc, whiskerLeft_comp]`): from the same split identity
`H`, the three inverse swaps (the first factor first) followed by the fuse before `S` equal the fuse after `S` followed by the
inverse fused carry, whiskered by the rest of the word. -/
theorem fuse₃_stage_rest_inv {X R₁ R₂ R₃ P Q Q₁ Q₂ T : C} {F : X ⟶ R₃} {F₁ : X ⟶ R₁} {F₂ : R₁ ⟶ R₂} {F₃ : R₂ ⟶ R₃}
    {S₃ : R₃ ⟶ Q} {S₂ : R₂ ⟶ Q₂} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A : P ⟶ Q} {A₁ : P ⟶ Q₁} {A₂ : Q₁ ⟶ Q₂} {A₃ : Q₂ ⟶ Q}
    {g : F₁ ≫ F₂ ≫ F₃ ≅ F} {C : F ≫ S₃ ≅ S ≫ A} {C₃ : F₃ ≫ S₃ ≅ S₂ ≫ A₃} {C₂ : F₂ ≫ S₂ ≅ S₁ ≫ A₂}
    {C₁ : F₁ ≫ S₁ ≅ S ≫ A₁} {dd : A₁ ≫ A₂ ≫ A₃ ≅ A}
    (H : g.inv ▷ S₃ ≫ (squarePaste C₁ (squarePaste C₂ C₃)).hom = C.hom ≫ S ◁ dd.inv) (rest : Q ⟶ T) :
    (α_ S A₁ (A₂ ≫ A₃ ≫ rest)).inv ≫ C₁.inv ▷ (A₂ ≫ A₃ ≫ rest) ≫ (α_ F₁ S₁ (A₂ ≫ A₃ ≫ rest)).hom ≫
        F₁ ◁ (α_ S₁ A₂ (A₃ ≫ rest)).inv ≫ F₁ ◁ (C₂.inv ▷ (A₃ ≫ rest)) ≫ F₁ ◁ (α_ F₂ S₂ (A₃ ≫ rest)).hom ≫
        F₁ ◁ F₂ ◁ (α_ S₂ A₃ rest).inv ≫ F₁ ◁ F₂ ◁ (C₃.inv ▷ rest) ≫ F₁ ◁ F₂ ◁ (α_ F₃ S₃ rest).hom ≫
        F₁ ◁ (α_ F₂ F₃ (S₃ ≫ rest)).inv ≫ (α_ F₁ (F₂ ≫ F₃) (S₃ ≫ rest)).inv ≫ g.hom ▷ (S₃ ≫ rest) =
      S ◁ A₁ ◁ (α_ A₂ A₃ rest).inv ≫ S ◁ (α_ A₁ (A₂ ≫ A₃) rest).inv ≫ S ◁ (dd.hom ▷ rest) ≫
        (α_ S A rest).inv ≫ C.inv ▷ rest ≫ (α_ F S₃ rest).hom := by
  have H' : S ◁ dd.hom ≫ C.inv = (squarePaste C₁ (squarePaste C₂ C₃)).inv ≫ g.hom ▷ S₃ := by
    rw [← cancel_epi (C.hom ≫ S ◁ dd.inv)]
    simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id]
    rw [← reassoc_of% H]
    simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight]
  refine Eq.trans (b := S ◁ A₁ ◁ (α_ A₂ A₃ rest).inv ≫ S ◁ (α_ A₁ (A₂ ≫ A₃) rest).inv ≫
      (α_ S (A₁ ≫ A₂ ≫ A₃) rest).inv ≫ (S ◁ dd.hom ≫ C.inv) ▷ rest ≫ (α_ F S₃ rest).hom) ?_ ?_
  · rw [H']
    simp only [squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, comp_whiskerRight,
      Category.assoc]
    bicategory
  · bicategory

end Shapes

end MonoidalBicategory

end Cattrace
