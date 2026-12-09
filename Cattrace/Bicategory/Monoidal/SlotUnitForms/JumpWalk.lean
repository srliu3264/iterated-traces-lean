import Cattrace.Bicategory.Monoidal.SlotUnitForms.WalkNormal
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiAssembly
import Cattrace.Bicategory.Monoidal.SlotUnitForms.OpenBlock
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseCore

/-!
# The walk lemmas of a three-jump rewrite

The right identity's walk (`gamma1SlotR_eq_of_bridges`, side A, slot step 21) rewrites the insertion `srcIns (u ⊗ (v ⊗ w)) S`
by three jumps over the strands `u`, `v`, `w` and a merge of the two inner crossings (G4's block `g1eRASq21Blk537`), while
a mover passes it. This module has the generic lemmas that carry a modification axiom of that rewrite through the walk's
distributed normal form (`whiskerLeft_comp`, `Category.assoc`), as `WalkNormal.swap_rest_of` does for a single swap:

* `jumpRewrite c' d' e' f'`: the rewrite `F ≅ F₃ ≫ (Y ≫ X₁)` as one iso (split `c'`, `d'`, `e'`; merge `f'`).
* `jump3_pass_rest_of`: a mover `x` passes `F` and then `F` is rewritten, equals the rewrite under `x` and the three passes
  `C₁ C₂ C₃` of the pieces (from `IsModif n (compNat C₁ (compNat C₂ C₃)) (jumpRewrite …).hom (jumpRewrite …).hom`).
* `jump3_merge_pass_rest_of`, `_w1`: a mover `x` passes `F` and then `F` is rewritten (three jumps and the merge `f'`),
  equals `F`'s image split under `x` (`θ`), the two passes `C₁ C₂` and the undone second merge `g'` (from
  `IsModif n (compNat C₁ C₂) θ.hom (jumpRewrite … ≪≫ whiskerLeftIso F₃ g').hom`); `IsModif.unmerge` removes the merge.
* `tlComp_jump3_isModif`: one layer of `U_X ⊗ −` on the three-jump modification axiom (the lifted cells are
  `tlComp₁₂ X c'`, `tlComp₁₂ X d'`, `tlComp₁₂ X e'`, `tlComp₂₁ X f'`, the squares `tlComp₂₂ X −`).
* `tlComp₁₂_jump_assoc`, `tlComp₁₂_trans_whiskerLeft`, `tlComp₁₂_jumpRewrite_merge`: `U_W ⊗ −` distributed over the
  rewrite's shapes (from `tlComp₁₂_nested`, `map₂_id_prod_*`); `tlComp₂₁_symm`: the lifted inverse merge.
* `front_cell_comm_w0_r5`: the far commutation of a cell with a run of five deeper factors (WalkNormal's family).

**Sorries.** None.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Generic
variable {B : Type u} [Bicategory.{w, v} B]

/-- The three-jump rewrite of a letter `F`: split by `c'`, its first piece by `d'`, that one by `e'`, the two middle
pieces merged by `f'`, the result associated as `F₃ ≫ (Y ≫ X₁)`. -/
def jumpRewrite {Q Q₁ Q₂ Q₃ R₀ : B} {F : Q ⟶ R₀} {F₁ : Q ⟶ Q₁} {X₁ : Q₁ ⟶ R₀} {F₂ : Q ⟶ Q₂} {X₂ : Q₂ ⟶ Q₁}
    {F₃ : Q ⟶ Q₃} {X₃ : Q₃ ⟶ Q₂} {Y : Q₃ ⟶ Q₁} (c' : F ≅ F₁ ≫ X₁) (d' : F₁ ≅ F₂ ≫ X₂) (e' : F₂ ≅ F₃ ≫ X₃)
    (f' : X₃ ≫ X₂ ≅ Y) : F ≅ F₃ ≫ (Y ≫ X₁) :=
  c' ≪≫ whiskerRightIso (d' ≪≫ whiskerRightIso e' X₂ ≪≫ α_ F₃ X₃ X₂ ≪≫ whiskerLeftIso F₃ f') X₁ ≪≫ α_ F₃ Y X₁

/-- **A mover passes a letter rewritten into three** (the three-jump shape, in the walk's distributed form): the mover
`x` passes the letter `F` (`n`), then `F` is split by `c'`, its first piece by `d'`, that one by `e'`, and the two middle
pieces merge by `f'`; equals the same rewrite under `x` followed by the three passes `C₁`, `C₂`, `C₃`. `H` is the
modification axiom of the rewrite. -/
theorem jump3_pass_rest_of {Q Q₁ Q₂ Q₃ R₀ T : B} {F : Q ⟶ R₀} {F₁ : Q ⟶ Q₁} {X₁ : Q₁ ⟶ R₀} {F₂ : Q ⟶ Q₂} {X₂ : Q₂ ⟶ Q₁}
    {F₃ : Q ⟶ Q₃} {X₃ : Q₃ ⟶ Q₂} {Y : Q₃ ⟶ Q₁} {x : Q ⟶ Q} {y : R₀ ⟶ R₀} {x₁ : Q₃ ⟶ Q₃} {x₂ : Q₁ ⟶ Q₁}
    {c' : F ≅ F₁ ≫ X₁} {d' : F₁ ≅ F₂ ≫ X₂} {e' : F₂ ≅ F₃ ≫ X₃} {f' : X₃ ≫ X₂ ≅ Y}
    {n : x ≫ F ≅ F ≫ y} {C₁ : x ≫ F₃ ≅ F₃ ≫ x₁} {C₂ : x₁ ≫ Y ≅ Y ≫ x₂} {C₃ : x₂ ≫ X₁ ≅ X₁ ≫ y}
    (H : IsModif n (compNat C₁ (compNat C₂ C₃)) (jumpRewrite c' d' e' f').hom (jumpRewrite c' d' e' f').hom)
    (rest : R₀ ⟶ T) {v : Q ⟶ T} (h : F₃ ≫ Y ≫ X₁ ≫ y ≫ rest ⟶ v) :
    (α_ x F rest).inv ≫ n.hom ▷ rest ≫ (α_ F y rest).hom ≫
        c'.hom ▷ (y ≫ rest) ≫ (α_ F₁ X₁ (y ≫ rest)).hom ≫ d'.hom ▷ (X₁ ≫ y ≫ rest) ≫
        (α_ F₂ X₂ (X₁ ≫ y ≫ rest)).hom ≫ e'.hom ▷ (X₂ ≫ X₁ ≫ y ≫ rest) ≫ (α_ F₃ X₃ (X₂ ≫ X₁ ≫ y ≫ rest)).hom ≫
        F₃ ◁ (α_ X₃ X₂ (X₁ ≫ y ≫ rest)).inv ≫ F₃ ◁ (f'.hom ▷ (X₁ ≫ y ≫ rest)) ≫ h =
      x ◁ (c'.hom ▷ rest) ≫ x ◁ (α_ F₁ X₁ rest).hom ≫ x ◁ (d'.hom ▷ (X₁ ≫ rest)) ≫
        x ◁ (α_ F₂ X₂ (X₁ ≫ rest)).hom ≫ x ◁ (e'.hom ▷ (X₂ ≫ X₁ ≫ rest)) ≫ x ◁ (α_ F₃ X₃ (X₂ ≫ X₁ ≫ rest)).hom ≫
        x ◁ (F₃ ◁ (α_ X₃ X₂ (X₁ ≫ rest)).inv) ≫ x ◁ (F₃ ◁ (f'.hom ▷ (X₁ ≫ rest))) ≫
        (α_ x F₃ (Y ≫ X₁ ≫ rest)).inv ≫ C₁.hom ▷ (Y ≫ X₁ ≫ rest) ≫ (α_ F₃ x₁ (Y ≫ X₁ ≫ rest)).hom ≫
        F₃ ◁ (α_ x₁ Y (X₁ ≫ rest)).inv ≫ F₃ ◁ (C₂.hom ▷ (X₁ ≫ rest)) ≫ F₃ ◁ (α_ Y x₂ (X₁ ≫ rest)).hom ≫
        F₃ ◁ (Y ◁ (α_ x₂ X₁ rest).inv) ≫ F₃ ◁ (Y ◁ (C₃.hom ▷ rest)) ≫ F₃ ◁ (Y ◁ (α_ X₁ y rest).hom) ≫ h := by
  have H' := H
  unfold IsModif jumpRewrite at H'
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, compNat_hom, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc] at H'
  refine Eq.trans (b := (α_ x F rest).inv ≫
      (n.hom ≫ c'.hom ▷ y ≫ (d'.hom ▷ X₁) ▷ y ≫ ((e'.hom ▷ X₂) ▷ X₁) ▷ y ≫ ((α_ F₃ X₃ X₂).hom ▷ X₁) ▷ y ≫
        ((F₃ ◁ f'.hom) ▷ X₁) ▷ y ≫ (α_ F₃ Y X₁).hom ▷ y) ▷ rest ≫
      (α_ _ _ _).hom ≫ (α_ _ _ _).hom ≫ F₃ ◁ (α_ _ _ _).hom ≫ h) ?_ ?_
  · bicategory
  · rw [← H']
    bicategory

/-- Removing a trailing merge from a modification axiom: if the rewrite of `t` ends with the merge `φ`, the axiom
holds for the rewrite without it, with the square `n'` followed by `φ⁻¹ ▷ y`. -/
theorem IsModif.unmerge {P Q R S : B} {x : P ⟶ Q} {s s' : Q ⟶ R} {t t' t'' : P ⟶ S} {y : S ⟶ R}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ₀ : t ⟶ t''} {φ : t'' ≅ t'}
    (h : IsModif n n' θ (θ₀ ≫ φ.hom)) : IsModif n (n' ≪≫ whiskerRightIso φ.symm y) θ θ₀ := by
  unfold IsModif at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [← Category.assoc, h, Category.assoc, ← comp_whiskerRight, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **A mover passes a letter that the three jumps and a merge rewrite** (the sink's walk in the block, distributed
form): on the left the mover `x` passes the letter `s` (`n`) and `t` is rewritten by the three jumps `c' d' e'` and the
merge `f'`; on the right `s` is split by `θ` under `x`, and `x` passes the two pieces (`C₁`, `C₂`), after which the
second merge `g'` is undone. `H` is the modification axiom of `θ` against the rewrite with both merges. -/
theorem jump3_merge_pass_rest_of {Q Q' Q'₁ Q₁ Q₂ Q₃ R₀ R₁ T : B} {x : Q ⟶ Q'} {s : Q' ⟶ R₀} {t : Q ⟶ R₁} {y : R₁ ⟶ R₀}
    {s₁ : Q' ⟶ Q'₁} {s₂ : Q'₁ ⟶ R₀} {F₁ : Q ⟶ Q₁} {X₁ : Q₁ ⟶ R₁} {F₂ : Q ⟶ Q₂} {X₂ : Q₂ ⟶ Q₁}
    {F₃ : Q ⟶ Q₃} {X₃ : Q₃ ⟶ Q₂} {Y : Q₃ ⟶ Q₁} {t₂ : Q₃ ⟶ R₁} {x₁ : Q₃ ⟶ Q'₁}
    {n : x ≫ s ≅ t ≫ y} {θ : s ≅ s₁ ≫ s₂}
    {c' : t ≅ F₁ ≫ X₁} {d' : F₁ ≅ F₂ ≫ X₂} {e' : F₂ ≅ F₃ ≫ X₃} {f' : X₃ ≫ X₂ ≅ Y} {g' : Y ≫ X₁ ≅ t₂}
    {C₁ : x ≫ s₁ ≅ F₃ ≫ x₁} {C₂ : x₁ ≫ s₂ ≅ t₂ ≫ y}
    (H : IsModif n (compNat C₁ C₂) θ.hom (jumpRewrite c' d' e' f' ≪≫ whiskerLeftIso F₃ g').hom)
    (rest : R₀ ⟶ T) {v : Q ⟶ T} (h : F₃ ≫ Y ≫ X₁ ≫ y ≫ rest ⟶ v) :
    (α_ x s rest).inv ≫ n.hom ▷ rest ≫ (α_ t y rest).hom ≫ c'.hom ▷ (y ≫ rest) ≫ (α_ F₁ X₁ (y ≫ rest)).hom ≫
        d'.hom ▷ (X₁ ≫ y ≫ rest) ≫ (α_ F₂ X₂ (X₁ ≫ y ≫ rest)).hom ≫ e'.hom ▷ (X₂ ≫ X₁ ≫ y ≫ rest) ≫
        (α_ F₃ X₃ (X₂ ≫ X₁ ≫ y ≫ rest)).hom ≫ F₃ ◁ (α_ X₃ X₂ (X₁ ≫ y ≫ rest)).inv ≫
        F₃ ◁ (f'.hom ▷ (X₁ ≫ y ≫ rest)) ≫ h =
      x ◁ (θ.hom ▷ rest) ≫ x ◁ (α_ s₁ s₂ rest).hom ≫ (α_ x s₁ (s₂ ≫ rest)).inv ≫ C₁.hom ▷ (s₂ ≫ rest) ≫
        (α_ F₃ x₁ (s₂ ≫ rest)).hom ≫ F₃ ◁ (α_ x₁ s₂ rest).inv ≫ F₃ ◁ (C₂.hom ▷ rest) ≫ F₃ ◁ (α_ t₂ y rest).hom ≫
        F₃ ◁ (g'.inv ▷ (y ≫ rest)) ≫ F₃ ◁ (α_ Y X₁ (y ≫ rest)).hom ≫ h := by
  have H' := IsModif.unmerge (θ₀ := (jumpRewrite c' d' e' f').hom) (φ := whiskerLeftIso F₃ g')
    (by simpa only [Iso.trans_hom] using H)
  unfold IsModif jumpRewrite at H'
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerLeftIso_inv, compNat_hom,
    comp_whiskerRight, Category.assoc] at H'
  refine Eq.trans (b := (α_ x s rest).inv ≫ (n.hom ≫ c'.hom ▷ y ≫ (d'.hom ▷ X₁) ▷ y ≫ ((e'.hom ▷ X₂) ▷ X₁) ▷ y ≫
      ((α_ F₃ X₃ X₂).hom ▷ X₁) ▷ y ≫ ((F₃ ◁ f'.hom) ▷ X₁) ▷ y ≫ (α_ F₃ Y X₁).hom ▷ y) ▷ rest ≫
      (α_ _ _ _).hom ≫ (α_ _ _ _).hom ≫ F₃ ◁ (α_ _ _ _).hom ≫ h) ?_ ?_
  · bicategory
  · rw [← H']
    bicategory

/-- `jump3_merge_pass_rest_of` under one whisker. -/
theorem jump3_merge_pass_rest_of_w1 {Z₀ Q Q' Q'₁ Q₁ Q₂ Q₃ R₀ R₁ T : B} (f₁ : Z₀ ⟶ Q) {x : Q ⟶ Q'} {s : Q' ⟶ R₀}
    {t : Q ⟶ R₁} {y : R₁ ⟶ R₀} {s₁ : Q' ⟶ Q'₁} {s₂ : Q'₁ ⟶ R₀} {F₁ : Q ⟶ Q₁} {X₁ : Q₁ ⟶ R₁} {F₂ : Q ⟶ Q₂}
    {X₂ : Q₂ ⟶ Q₁} {F₃ : Q ⟶ Q₃} {X₃ : Q₃ ⟶ Q₂} {Y : Q₃ ⟶ Q₁} {t₂ : Q₃ ⟶ R₁} {x₁ : Q₃ ⟶ Q'₁}
    {n : x ≫ s ≅ t ≫ y} {θ : s ≅ s₁ ≫ s₂}
    {c' : t ≅ F₁ ≫ X₁} {d' : F₁ ≅ F₂ ≫ X₂} {e' : F₂ ≅ F₃ ≫ X₃} {f' : X₃ ≫ X₂ ≅ Y} {g' : Y ≫ X₁ ≅ t₂}
    {C₁ : x ≫ s₁ ≅ F₃ ≫ x₁} {C₂ : x₁ ≫ s₂ ≅ t₂ ≫ y}
    (H : IsModif n (compNat C₁ C₂) θ.hom (jumpRewrite c' d' e' f' ≪≫ whiskerLeftIso F₃ g').hom)
    (rest : R₀ ⟶ T) {v : Z₀ ⟶ T} (h : f₁ ≫ F₃ ≫ Y ≫ X₁ ≫ y ≫ rest ⟶ v) :
    f₁ ◁ (α_ x s rest).inv ≫ f₁ ◁ (n.hom ▷ rest) ≫ f₁ ◁ (α_ t y rest).hom ≫ f₁ ◁ (c'.hom ▷ (y ≫ rest)) ≫
        f₁ ◁ (α_ F₁ X₁ (y ≫ rest)).hom ≫ f₁ ◁ (d'.hom ▷ (X₁ ≫ y ≫ rest)) ≫ f₁ ◁ (α_ F₂ X₂ (X₁ ≫ y ≫ rest)).hom ≫
        f₁ ◁ (e'.hom ▷ (X₂ ≫ X₁ ≫ y ≫ rest)) ≫ f₁ ◁ (α_ F₃ X₃ (X₂ ≫ X₁ ≫ y ≫ rest)).hom ≫
        f₁ ◁ (F₃ ◁ (α_ X₃ X₂ (X₁ ≫ y ≫ rest)).inv) ≫ f₁ ◁ (F₃ ◁ (f'.hom ▷ (X₁ ≫ y ≫ rest))) ≫ h =
      f₁ ◁ (x ◁ (θ.hom ▷ rest)) ≫ f₁ ◁ (x ◁ (α_ s₁ s₂ rest).hom) ≫ f₁ ◁ (α_ x s₁ (s₂ ≫ rest)).inv ≫
        f₁ ◁ (C₁.hom ▷ (s₂ ≫ rest)) ≫ f₁ ◁ (α_ F₃ x₁ (s₂ ≫ rest)).hom ≫ f₁ ◁ (F₃ ◁ (α_ x₁ s₂ rest).inv) ≫
        f₁ ◁ (F₃ ◁ (C₂.hom ▷ rest)) ≫ f₁ ◁ (F₃ ◁ (α_ t₂ y rest).hom) ≫ f₁ ◁ (F₃ ◁ (g'.inv ▷ (y ≫ rest))) ≫
        f₁ ◁ (F₃ ◁ (α_ Y X₁ (y ≫ rest)).hom) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc, Bicategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id] using congrArg (fun z => f₁ ◁ z ≫ h) (jump3_merge_pass_rest_of H rest (𝟙 _))

/-- The far commutation of a cell with a run of `5` deeper factors under `0` whiskers, the run first on the right. -/
theorem front_cell_comm_w0_r5 {P Q R S U : B} {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄)
    (θ₅ : t₄ ⟶ t₅) {v : P ⟶ U} (h : a' ≫ b' ≫ t₅ ⟶ v) :
    (α_ a b t₀).inv ≫ γ ▷ t₀ ≫ (α_ a' b' t₀).hom ≫ a' ◁ (b' ◁ θ₁) ≫ a' ◁ (b' ◁ θ₂) ≫ a' ◁ (b' ◁ θ₃) ≫
        a' ◁ (b' ◁ θ₄) ≫ a' ◁ (b' ◁ θ₅) ≫ h =
      a ◁ (b ◁ θ₁) ≫ a ◁ (b ◁ θ₂) ≫ a ◁ (b ◁ θ₃) ≫ a ◁ (b ◁ θ₄) ≫ a ◁ (b ◁ θ₅) ≫ (α_ a b t₅).inv ≫ γ ▷ t₅ ≫
        (α_ a' b' t₅).hom ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => z ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅))

end Generic

section Mono
variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B]

/-- `U_W ⊗ −` on `η ; (θ ▷ h) ; a`: the split of the first piece, with the two last letters merged by the tensorator. -/
theorem tlComp₁₂_jump_assoc (W : B) {Y Z₁ Z₂ V : B} {f : Y ⟶ V} {g : Y ⟶ Z₁} {h : Z₁ ⟶ V} {s : Y ⟶ Z₂}
    {m : Z₂ ⟶ Z₁} (η : f ≅ g ≫ h) (θ : g ≅ s ≫ m) :
    tlComp₁₂ W (η ≪≫ whiskerRightIso θ h ≪≫ α_ s m h) =
      tlComp₁₂ W η ≪≫ whiskerRightIso (tlComp₁₂ W θ) (𝟙 W ⊗ₘ h) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 W ⊗ₘ s) (tensorLeftComp W m h) := by
  ext
  simp only [tlComp₁₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  repeat rw [BraidedMonoidalBicategory.map₂_id_prod_comp]
  rw [BraidedMonoidalBicategory.map₂_id_prod_whiskerRight, BraidedMonoidalBicategory.map₂_id_prod_associator_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  bicategory

/-- **One layer of `U_X ⊗ −` on the three-jump modification**: from the axiom for the cells `c' d' e' f'`, `n`, `C₁ C₂ C₃`
to the axiom for the cells `tlComp₁₂ X c'`, `tlComp₁₂ X d'`, `tlComp₁₂ X e'`, `tlComp₂₁ X f'`, `tlComp₂₂ X n`,
`tlComp₂₂ X Cᵢ` (the forms G4's walk writes under the common strands). `IsModif.tlComp₁₂` (OpenBlock) lifts the rewrite
as a split in two, the tensorator `tensorLeftComp X Y X₁` splits the last two letters (`tensorLeftComp_inv_isModif`),
and `tlComp₁₂_jump_assoc`, `tlComp₁₂_nested` distribute the lifted rewrite over the four cells. -/
theorem tlComp_jump3_isModif (X : B) {Q Q₁ Q₂ Q₃ R₀ : B} {F : Q ⟶ R₀} {F₁ : Q ⟶ Q₁} {X₁ : Q₁ ⟶ R₀} {F₂ : Q ⟶ Q₂}
    {X₂ : Q₂ ⟶ Q₁} {F₃ : Q ⟶ Q₃} {X₃ : Q₃ ⟶ Q₂} {Y : Q₃ ⟶ Q₁} {x : Q ⟶ Q} {y : R₀ ⟶ R₀} {x₁ : Q₃ ⟶ Q₃} {x₂ : Q₁ ⟶ Q₁}
    {c' : F ≅ F₁ ≫ X₁} {d' : F₁ ≅ F₂ ≫ X₂} {e' : F₂ ≅ F₃ ≫ X₃} {f' : X₃ ≫ X₂ ≅ Y}
    {n : x ≫ F ≅ F ≫ y} {C₁ : x ≫ F₃ ≅ F₃ ≫ x₁} {C₂ : x₁ ≫ Y ≅ Y ≫ x₂} {C₃ : x₂ ≫ X₁ ≅ X₁ ≫ y}
    (H : IsModif n (compNat C₁ (compNat C₂ C₃)) (jumpRewrite c' d' e' f').hom (jumpRewrite c' d' e' f').hom) :
    IsModif (tlComp₂₂ X n) (compNat (tlComp₂₂ X C₁) (compNat (tlComp₂₂ X C₂) (tlComp₂₂ X C₃)))
      (jumpRewrite (tlComp₁₂ X c') (tlComp₁₂ X d') (tlComp₁₂ X e') (tlComp₂₁ X f')).hom
      (jumpRewrite (tlComp₁₂ X c') (tlComp₁₂ X d') (tlComp₁₂ X e') (tlComp₂₁ X f')).hom := by
  have h₁ := IsModif.tlComp₁₂ X H
  have h₂ : IsModif (tlComp₂₂ X (compNat C₂ C₃)) (compNat (tlComp₂₂ X C₂) (tlComp₂₂ X C₃))
      (tensorLeftComp X Y X₁).inv (tensorLeftComp X Y X₁).inv := by
    have e := tensorLeftComp_inv_isModif X C₂ C₃
    rw [← tlComp₂₂_eq_whiskerNatLeft, ← tlComp₂₂_eq_whiskerNatLeft, ← tlComp₂₂_eq_whiskerNatLeft] at e
    exact e
  have h₃ := IsModif.trans' h₁ (IsModif.compNat_right (tlComp₂₂ X C₁) h₂)
  refine IsModif.congr_cell h₃ ?_ ?_ <;>
  · rw [jumpRewrite, jumpRewrite, tlComp₁₂_jump_assoc, BraidedMonoidalBicategory.tlComp₁₂_nested]
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, ← whiskerLeft_comp,
      Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]

/-- `U_W ⊗ −` on `η ; (g ◁ μ)`: the whiskered cell under the tensorator's first letter. -/
theorem tlComp₁₂_trans_whiskerLeft (W : B) {Y Z V : B} {f : Y ⟶ V} {g : Y ⟶ Z} {m m' : Z ⟶ V} (η : f ≅ g ≫ m)
    (μ : m ≅ m') :
    tlComp₁₂ W (η ≪≫ whiskerLeftIso g μ) = tlComp₁₂ W η ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ g) (tlWhisk W μ) := by
  ext
  simp only [tlComp₁₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    whiskerLeftIso_hom, Category.assoc]
  rw [BraidedMonoidalBicategory.map₂_id_prod_comp, BraidedMonoidalBicategory.map₂_id_prod_whiskerLeft]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- `U_W ⊗ −` on the three-jump rewrite followed by a merge: the lifted rewrite followed by the lifted merge. -/
theorem tlComp₁₂_jumpRewrite_merge (W : B) {Q Q₁ Q₂ Q₃ R₀ : B} {F : Q ⟶ R₀} {F₁ : Q ⟶ Q₁} {X₁ : Q₁ ⟶ R₀}
    {F₂ : Q ⟶ Q₂} {X₂ : Q₂ ⟶ Q₁} {F₃ : Q ⟶ Q₃} {X₃ : Q₃ ⟶ Q₂} {Y : Q₃ ⟶ Q₁} {t₂ : Q₃ ⟶ R₀}
    (c' : F ≅ F₁ ≫ X₁) (d' : F₁ ≅ F₂ ≫ X₂) (e' : F₂ ≅ F₃ ≫ X₃) (f' : X₃ ≫ X₂ ≅ Y) (g' : Y ≫ X₁ ≅ t₂) :
    tlComp₁₂ W (jumpRewrite c' d' e' f' ≪≫ whiskerLeftIso F₃ g') =
      jumpRewrite (tlComp₁₂ W c') (tlComp₁₂ W d') (tlComp₁₂ W e') (tlComp₂₁ W f') ≪≫
        whiskerLeftIso (𝟙 W ⊗ₘ F₃) (tlComp₂₁ W g') := by
  rw [tlComp₁₂_trans_whiskerLeft]
  simp only [jumpRewrite]
  rw [tlComp₁₂_jump_assoc, BraidedMonoidalBicategory.tlComp₁₂_nested]
  ext
  simp only [tlComp₂₁, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc]

/-- The lifted 2→1 cell of an inverse is the inverse of the lifted 1→2 cell. -/
theorem tlComp₂₁_symm (W : B) {Y Z V : B} {a : Y ⟶ V} {b : Y ⟶ Z} {c : Z ⟶ V} (h : a ≅ b ≫ c) :
    tlComp₂₁ W h.symm = (tlComp₁₂ W h).symm := by
  ext
  simp [tlComp₁₂, tlComp₂₁, tlWhisk]

end Mono

end Cattrace.MonoidalBicategory
