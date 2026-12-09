import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpOverNested
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiAssembly
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiStretch
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpWalk

/-!
# The three-strand pieces of the sink brick of `g1eRASq21Blk537`

G3 (a450e). The two generic lemmas that assemble the walk's three jumps and merge into the one-shot jump over the block
(`g1eRASq21Blk537_jumpBlock`, Blk537Helpers), on top of `JumpOverNested` (the two-strand law `nestedJumpOverTopW_eq`):

* `srcTopBlock₃ y₁ y₂ w S` (a547f's regroup of the strand-wise creation under a block of three strands, frozen in
  `Blk21Brick_stmt.lean`) and **`srcTopBlock₃_eq_twice`**: it is the two-strand regroup `srcTopBlock₂` applied twice
  (`srcTopBlock₂ y₂ w S` under `U_{y₁} ⊗ −` merged by `tlComp₂₁`, then `srcTopBlock₂ y₁ (y₂ ⊗ w) S`); the unit
  constraint of the block's identity moves across `assocInvNat` by `assocInvNat_conj₂`, the tensorator pieces by
  `map₂_id_prod_*`, and the two inner regroup letters commute with the outer ones by `whisker_exchange`.
* **`mergeOverTop₃_eq_mergeOverTop₂`**: G4's `unmergeT` core inverted (`mergeOverTop₃`, two `rebr`s and
  `hexSVar₁ u (t ⊗ r) Z`) is the tensorator split of the inner block crossing followed by `mergeOverTop₂T z₁ z₂ u t r`
  after the idle letter `U_u ⊗ a•_{t,r,Z}`: `rebr_trans`, `rebr_compL`, `rebr_eq_cell` with three formal `Cell`s
  (`whiskerLComp`, `compAssoc`), then `bicategory`.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

section Regroup
variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

/-- **The strand-wise creation of the pair under the block `y₁ ⊗ (y₂ ⊗ w)`, regrouped, is the creation under the block as
one strand**: `U_{y₁} ⊗ U_{y₂} ⊗ (R•_w ⊙ (U_w ⊗ S))` followed by `U_{y₁} ⊗ a•_{y₂,w,Z} ⊙ a•_{y₁,y₂⊗w,Z}` is
`R•_{y₁⊗(y₂⊗w)} ⊙ (U ⊗ S)`: the tensorator (`tlComp₁₂`), the naturality of `a•` at `(U, U, S)` twice (`assocInvNat`), the
unitor `R•` of a tensor (`runitInvOfTensor` twice) and the unit constraint of the block's identity (`tensorIdLeft`,
`tlWhisk … mapId`). -/
noncomputable def srcTopBlock₃ (y₁ y₂ w : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (runitInv w ≫ (𝟙 w ⊗ₘ S)))) ≫
        ((𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂)) ≫ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂)) ≅
      runitInv (y₁ ⊗ (y₂ ⊗ w)) ≫ (𝟙 (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ S) :=
  whiskerRightIso (tlComp₁₂ y₁ (tlComp₁₂ y₂ (Iso.refl (runitInv w ≫ (𝟙 w ⊗ₘ S)))))
      ((𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂)) ≫ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂)) ≪⊗≫
    whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv w))
      (whiskerRightIso (tlComp₂₂ y₁ (assocInvNat (𝟙 y₂) (𝟙 w) S)) (assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂))) ≪⊗≫
    whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runitInv w))
      (whiskerLeftIso (𝟙 y₁ ⊗ₘ assocInv y₂ w (unitObj B)) (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 w) S)) ≪⊗≫
    whiskerRightIso
      ((whiskerRightIso (tlComp₁₂ y₁ (runitInvOfTensor y₂ w)) (assocInv y₁ (y₂ ⊗ w) (unitObj B))).symm ≪≫
        (runitInvOfTensor y₁ (y₂ ⊗ w)).symm)
      ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 w)) ⊗ₘ S) ≪⊗≫
    whiskerLeftIso (runitInv (y₁ ⊗ (y₂ ⊗ w)))
      ((tensorFun B).map₂Iso (Iso.prod (tlWhisk y₁ ((tensorFun B).mapId (y₂, w))) (Iso.refl S) :
          ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 w)) ×ₘ S) ≅ ((𝟙 y₁ ⊗ₘ 𝟙 (y₂ ⊗ w)) ×ₘ S)) ≪≫
        tensorIdLeft y₁ (y₂ ⊗ w) S) ≪⊗≫
    Iso.refl _

end Regroup

section BrickHelpers
variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

/-- **(a) The three-strand merge through the two-strand merge at the bundle**: the inner block crossing `a• ⊙ cT` under
`U_u` is split by the tensorator, then `mergeOverTop₂ z₁ z₂ u (t ⊗ r)` acts after the idle first letter `U_u ⊗ a•_{t,r,Z}`,
with the reassociations (mirror of `mergeTop₃_eq_mergeTop₂`, JumpXiAssembly). -/
theorem mergeOverTop₃_eq_mergeOverTop₂ (z₁ z₂ u t r : B) :
    mergeOverTop₃ z₁ z₂ u t r =
      whiskerRightIso (tlComp₁₂ u (Iso.refl (assocInv t r (z₁ ⊗ z₂) ≫ crossTopOver z₁ z₂ (t ⊗ r))))
          (crossOver z₁ z₂ u (t ⊗ r)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 u ⊗ₘ assocInv t r (z₁ ⊗ z₂)) (mergeOverTop₂T z₁ z₂ u t r) ≪≫
        (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm := by
  have h₁ : rebr (Word.comp (Word.whiskerL (.atom u) (wBlockOver₂ (.atom z₁) (.atom z₂) (.atom t) (.atom r) (.braid ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂))))) (wCrossOver (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor (.atom r)))) (Word.comp (Word.comp (Word.whiskerL (.atom u) (Word.assocInv (.atom t) (.atom r) ((Obj.atom z₁).tensor (.atom z₂)))) (Word.assocInv (.atom u) ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂)))) (Word.comp (wHexSVar₁ (.atom u) ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂))) (Word.assoc (.atom z₁) (.atom z₂) (Obj.tensor (.atom u) ((Obj.atom t).tensor (.atom r)))))) =
      (Cell.eval (Cell.trans (Cell.compR (Cell.symm (Cell.whiskerLComp (.atom u) (Word.assocInv (.atom t) (.atom r) ((Obj.atom z₁).tensor (.atom z₂))) (wCrossTopOver (.atom z₁) (.atom z₂) ((Obj.atom t).tensor (.atom r))))) (wCrossOver (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor (.atom r)))) (Cell.compAssoc (Word.whiskerL (.atom u) (Word.assocInv (.atom t) (.atom r) ((Obj.atom z₁).tensor (.atom z₂)))) (Word.whiskerL (.atom u) (wCrossTopOver (.atom z₁) (.atom z₂) ((Obj.atom t).tensor (.atom r)))) (wCrossOver (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor (.atom r)))))) ≪≫ whiskerLeftIso (𝟙 u ⊗ₘ assocInv t r (z₁ ⊗ z₂)) (rebr (Word.comp (Word.whiskerL (.atom u) (wCrossTopOver (.atom z₁) (.atom z₂) ((Obj.atom t).tensor (.atom r)))) (wCrossOver (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor (.atom r)))) (wBlockOver₂ (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor (.atom r)) (wHexSVar₁ (.atom u) ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂))))) ≪≫ (Cell.eval (Cell.symm (Cell.compAssoc (Word.whiskerL (.atom u) (Word.assocInv (.atom t) (.atom r) ((Obj.atom z₁).tensor (.atom z₂)))) (Word.assocInv (.atom u) ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂))) (Word.comp (wHexSVar₁ (.atom u) ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂))) (Word.assoc (.atom z₁) (.atom z₂) (Obj.tensor (.atom u) ((Obj.atom t).tensor (.atom r)))))))) := by
    rw [← rebr_trans (Word.comp (Word.whiskerL (.atom u) (wBlockOver₂ (.atom z₁) (.atom z₂) (.atom t) (.atom r) (.braid ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂))))) (wCrossOver (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor (.atom r)))) (Word.comp (Word.whiskerL (.atom u) (Word.assocInv (.atom t) (.atom r) ((Obj.atom z₁).tensor (.atom z₂)))) (wBlockOver₂ (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor (.atom r)) (wHexSVar₁ (.atom u) ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂))))) (Word.comp (Word.comp (Word.whiskerL (.atom u) (Word.assocInv (.atom t) (.atom r) ((Obj.atom z₁).tensor (.atom z₂)))) (Word.assocInv (.atom u) ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂)))) (Word.comp (wHexSVar₁ (.atom u) ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂))) (Word.assoc (.atom z₁) (.atom z₂) (Obj.tensor (.atom u) ((Obj.atom t).tensor (.atom r)))))) rfl rfl, ← rebr_trans (Word.comp (Word.whiskerL (.atom u) (wBlockOver₂ (.atom z₁) (.atom z₂) (.atom t) (.atom r) (.braid ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂))))) (wCrossOver (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor (.atom r)))) (Word.comp (Word.whiskerL (.atom u) (Word.assocInv (.atom t) (.atom r) ((Obj.atom z₁).tensor (.atom z₂)))) (Word.comp (Word.whiskerL (.atom u) (wCrossTopOver (.atom z₁) (.atom z₂) ((Obj.atom t).tensor (.atom r)))) (wCrossOver (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor (.atom r))))) (Word.comp (Word.whiskerL (.atom u) (Word.assocInv (.atom t) (.atom r) ((Obj.atom z₁).tensor (.atom z₂)))) (wBlockOver₂ (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor (.atom r)) (wHexSVar₁ (.atom u) ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂))))) rfl rfl, Iso.trans_assoc,
      rebr_compL (Word.whiskerL (.atom u) (Word.assocInv (.atom t) (.atom r) ((Obj.atom z₁).tensor (.atom z₂)))) (Word.comp (Word.whiskerL (.atom u) (wCrossTopOver (.atom z₁) (.atom z₂) ((Obj.atom t).tensor (.atom r)))) (wCrossOver (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor (.atom r)))) (wBlockOver₂ (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor (.atom r)) (wHexSVar₁ (.atom u) ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂)))) rfl rfl, rebr_eq_cell (Cell.trans (Cell.compR (Cell.symm (Cell.whiskerLComp (.atom u) (Word.assocInv (.atom t) (.atom r) ((Obj.atom z₁).tensor (.atom z₂))) (wCrossTopOver (.atom z₁) (.atom z₂) ((Obj.atom t).tensor (.atom r))))) (wCrossOver (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor (.atom r)))) (Cell.compAssoc (Word.whiskerL (.atom u) (Word.assocInv (.atom t) (.atom r) ((Obj.atom z₁).tensor (.atom z₂)))) (Word.whiskerL (.atom u) (wCrossTopOver (.atom z₁) (.atom z₂) ((Obj.atom t).tensor (.atom r)))) (wCrossOver (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor (.atom r))))) rfl, rebr_eq_cell (Cell.symm (Cell.compAssoc (Word.whiskerL (.atom u) (Word.assocInv (.atom t) (.atom r) ((Obj.atom z₁).tensor (.atom z₂)))) (Word.assocInv (.atom u) ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂))) (Word.comp (wHexSVar₁ (.atom u) ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂))) (Word.assoc (.atom z₁) (.atom z₂) (Obj.tensor (.atom u) ((Obj.atom t).tensor (.atom r))))))) rfl]
    rfl
  have h₄ : rebr (Word.comp (Word.comp (Word.comp (Word.whiskerL (.atom u) (Word.assocInv (.atom t) (.atom r) ((Obj.atom z₁).tensor (.atom z₂)))) (Word.assocInv (.atom u) ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂)))) (.braid (Obj.tensor (.atom u) ((Obj.atom t).tensor (.atom r))) ((Obj.atom z₁).tensor (.atom z₂)))) (Word.assoc (.atom z₁) (.atom z₂) (Obj.tensor (.atom u) ((Obj.atom t).tensor (.atom r))))) (Word.comp (Word.comp (Word.whiskerL (.atom u) (Word.assocInv (.atom t) (.atom r) ((Obj.atom z₁).tensor (.atom z₂)))) (Word.assocInv (.atom u) ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂)))) (Word.comp (.braid (Obj.tensor (.atom u) ((Obj.atom t).tensor (.atom r))) ((Obj.atom z₁).tensor (.atom z₂))) (Word.assoc (.atom z₁) (.atom z₂) (Obj.tensor (.atom u) ((Obj.atom t).tensor (.atom r)))))) = Cell.eval (Cell.compAssoc (Word.comp (Word.whiskerL (.atom u) (Word.assocInv (.atom t) (.atom r) ((Obj.atom z₁).tensor (.atom z₂)))) (Word.assocInv (.atom u) ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂)))) (.braid (Obj.tensor (.atom u) ((Obj.atom t).tensor (.atom r))) ((Obj.atom z₁).tensor (.atom z₂))) (Word.assoc (.atom z₁) (.atom z₂) (Obj.tensor (.atom u) ((Obj.atom t).tensor (.atom r))))) := rebr_eq_cell (Cell.compAssoc (Word.comp (Word.whiskerL (.atom u) (Word.assocInv (.atom t) (.atom r) ((Obj.atom z₁).tensor (.atom z₂)))) (Word.assocInv (.atom u) ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂)))) (.braid (Obj.tensor (.atom u) ((Obj.atom t).tensor (.atom r))) ((Obj.atom z₁).tensor (.atom z₂))) (Word.assoc (.atom z₁) (.atom z₂) (Obj.tensor (.atom u) ((Obj.atom t).tensor (.atom r))))) rfl
  have hT : tlComp₁₂ u (Iso.refl (assocInv t r (z₁ ⊗ z₂) ≫ crossTopOver z₁ z₂ (t ⊗ r))) =
      (tensorLeftComp u (assocInv t r (z₁ ⊗ z₂)) (crossTopOver z₁ z₂ (t ⊗ r))).symm := by
    rw [tlComp₁₂, tlWhisk_refl, Iso.refl_trans]
  rw [mergeOverTop₃, h₁, h₄, mergeOverTop₂T, mergeOverTop₂W, hT]
  ext
  dsimp only [Cell.eval, Word.eval, Obj.eval, whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.symm, Iso.refl]
  bicategory

set_option maxHeartbeats 2000000 in
/-- **(b) The block regroup is the strand regroup applied twice**: `srcTopBlock₃ y₁ y₂ w S` is `srcTopBlock₂ y₂ w S` under
`U_{y₁} ⊗ −` (merged by the tensorator, `tlComp₂₁`) followed by `srcTopBlock₂ y₁ (y₂ ⊗ w) S`. -/
theorem srcTopBlock₃_eq_twice (y₁ y₂ w : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    srcTopBlock₃ y₁ y₂ w S =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₁ y₁ (srcTopBlock₂ y₂ w S)) (assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂)) ≪≫
        srcTopBlock₂ y₁ (y₂ ⊗ w) S := by
  have hA : assocInvNat (𝟙 y₁) (𝟙 (y₂ ⊗ w)) S =
      whiskerRightIso (tlWhisk y₁ (tensorIdLeft y₂ w S)).symm (assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂)) ≪≫
        assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 w) S ≪≫
        whiskerLeftIso (assocInv y₁ (y₂ ⊗ w) (unitObj B))
          ((tensorFun B).map₂Iso (Iso.prod (tlWhisk y₁ ((tensorFun B).mapId (y₂, w))) (Iso.refl S))) := by
    have h₀ : whiskerRightIso (tlWhisk y₁ (tensorIdLeft y₂ w S)) (assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂)) ≪≫
          assocInvNat (𝟙 y₁) (𝟙 (y₂ ⊗ w)) S =
        assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 w) S ≪≫ whiskerLeftIso (assocInv y₁ (y₂ ⊗ w) (unitObj B))
          ((tensorFun B).map₂Iso (Iso.prod (tlWhisk y₁ ((tensorFun B).mapId (y₂, w))) (Iso.refl S))) :=
      assocInvNat_conj₂ (𝟙 y₁) ((tensorFun B).mapId (y₂, w)) S
    rw [← h₀, ← Iso.trans_assoc, ← whiskerRightIso_trans', Iso.symm_self_id, whiskerRightIso_refl', Iso.refl_trans]
  rw [srcTopBlock₃, srcTopBlock₂, srcTopBlock₂, hA]
  ext
  dsimp only [tlComp₂₁, tlComp₁₂, tlComp₂₂, tlWhisk, tensorIdLeft, PrelaxFunctor.map₂Iso, Functor.mapIso,
    PrelaxFunctor.mapFunctor, Iso.prod, whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.symm, Iso.refl,
    bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso]
  repeat rw [map₂_id_prod_comp]
  repeat (first | rw [map₂_id_prod_whiskerLeft] | rw [map₂_id_prod_whiskerRight] | rw [map₂_id_prod_associator_hom] |
    rw [map₂_id_prod_associator_inv])
  repeat rw [map₂_mkHom_id_id]
  simp only [Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight, whiskerLeft_comp,
    comp_whiskerRight, Iso.hom_inv_id_assoc,
    hom_inv_whiskerRight_assoc, Iso.inv_hom_id]
  have hAA : ((tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((tensorFun B).map₂ (((tensorFun B).mapId (y₂, w)).hom ×ₘ 𝟙 S) : (𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S ⟶ 𝟙 (y₂ ⊗ w) ⊗ₘ S)) : 𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S) ⟶ 𝟙 y₁ ⊗ₘ (𝟙 (y₂ ⊗ w) ⊗ₘ S)) ≫ ((tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((tensorFun B).map₂ (((tensorFun B).mapId (y₂, w)).inv ×ₘ 𝟙 S) : 𝟙 (y₂ ⊗ w) ⊗ₘ S ⟶ (𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S)) : 𝟙 y₁ ⊗ₘ (𝟙 (y₂ ⊗ w) ⊗ₘ S) ⟶ 𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S)) = 𝟙 _ := by
    rw [map₂_id_mkHom_comp, map₂_mkHom_comp_id, Iso.hom_inv_id, map₂_mkHom_id_id, map₂_mkHom_id_id]
  symm
  calc _ = (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ srcTop w S) (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂)) (assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂))).inv ⊗≫
        (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (tensorLeftComp y₂ (runitInv w) (𝟙 w ⊗ₘ S)).inv) ▷ (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂)) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ runitInv w) (𝟙 y₂ ⊗ₘ 𝟙 w ⊗ₘ S)).inv ▷ (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂)) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ 𝟙 w ⊗ₘ S) (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂))).hom ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ◁ (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ 𝟙 w ⊗ₘ S) (assocInv y₂ w (z₁ ⊗ z₂))).hom) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ◁ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (assocInvNat (𝟙 y₂) (𝟙 w) S).hom)) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ◁ (tensorLeftComp y₁ (assocInv y₂ w (unitObj B)) ((𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S)).inv) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) (𝟙 y₁ ⊗ₘ assocInv y₂ w (unitObj B)) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S)).inv ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ runitInv w) (assocInv y₂ w (unitObj B))).hom ▷ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (runitInvOfTensor y₂ w).inv) ▷ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        ((𝟙 y₁ ⊗ₘ runitInv (y₂ ⊗ w)) ◁ (((tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((tensorFun B).map₂ (((tensorFun B).mapId (y₂, w)).hom ×ₘ 𝟙 S) : (𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S ⟶ 𝟙 (y₂ ⊗ w) ⊗ₘ S)) : 𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S) ⟶ 𝟙 y₁ ⊗ₘ (𝟙 (y₂ ⊗ w) ⊗ₘ S)) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂)) ≫ (𝟙 y₁ ⊗ₘ runitInv (y₂ ⊗ w)) ◁ (((tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((tensorFun B).map₂ (((tensorFun B).mapId (y₂, w)).inv ×ₘ 𝟙 S) : 𝟙 (y₂ ⊗ w) ⊗ₘ S ⟶ (𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S)) : 𝟙 y₁ ⊗ₘ (𝟙 (y₂ ⊗ w) ⊗ₘ S) ⟶ 𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S)) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂))) ⊗≫
        (𝟙 y₁ ⊗ₘ runitInv (y₂ ⊗ w)) ◁ (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 w) S).hom ⊗≫
        (𝟙 y₁ ⊗ₘ runitInv (y₂ ⊗ w)) ◁ assocInv y₁ (y₂ ⊗ w) (unitObj B) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((tensorFun B).mapId (y₂, w)).hom) ×ₘ 𝟙 S) ⊗≫
        (α_ (𝟙 y₁ ⊗ₘ runitInv (y₂ ⊗ w)) (assocInv y₁ (y₂ ⊗ w) (unitObj B)) ((𝟙 y₁ ⊗ₘ 𝟙 (y₂ ⊗ w)) ⊗ₘ S)).inv ⊗≫
        (runitInvOfTensor y₁ (y₂ ⊗ w)).inv ▷ ((𝟙 y₁ ⊗ₘ 𝟙 (y₂ ⊗ w)) ⊗ₘ S) ⊗≫
        runitInv (y₁ ⊗ y₂ ⊗ w) ◁ (tensorFun B).map₂ (((tensorFun B).mapId (y₁, y₂ ⊗ w)).hom ×ₘ 𝟙 S) := by
        bicategory
    _ = (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ srcTop w S) (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂)) (assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂))).inv ⊗≫
        (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (tensorLeftComp y₂ (runitInv w) (𝟙 w ⊗ₘ S)).inv) ▷ (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂)) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ runitInv w) (𝟙 y₂ ⊗ₘ 𝟙 w ⊗ₘ S)).inv ▷ (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂)) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ 𝟙 w ⊗ₘ S) (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂))).hom ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ◁ (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ 𝟙 w ⊗ₘ S) (assocInv y₂ w (z₁ ⊗ z₂))).hom) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ◁ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (assocInvNat (𝟙 y₂) (𝟙 w) S).hom)) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ◁ (tensorLeftComp y₁ (assocInv y₂ w (unitObj B)) ((𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S)).inv) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) (𝟙 y₁ ⊗ₘ assocInv y₂ w (unitObj B)) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S)).inv ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ runitInv w) (assocInv y₂ w (unitObj B))).hom ▷ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (runitInvOfTensor y₂ w).inv) ▷ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (𝟙 y₁ ⊗ₘ runitInv (y₂ ⊗ w)) ◁ (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 w) S).hom ⊗≫
        (𝟙 y₁ ⊗ₘ runitInv (y₂ ⊗ w)) ◁ assocInv y₁ (y₂ ⊗ w) (unitObj B) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((tensorFun B).mapId (y₂, w)).hom) ×ₘ 𝟙 S) ⊗≫
        (α_ (𝟙 y₁ ⊗ₘ runitInv (y₂ ⊗ w)) (assocInv y₁ (y₂ ⊗ w) (unitObj B)) ((𝟙 y₁ ⊗ₘ 𝟙 (y₂ ⊗ w)) ⊗ₘ S)).inv ⊗≫
        (runitInvOfTensor y₁ (y₂ ⊗ w)).inv ▷ ((𝟙 y₁ ⊗ₘ 𝟙 (y₂ ⊗ w)) ⊗ₘ S) ⊗≫
        runitInv (y₁ ⊗ y₂ ⊗ w) ◁ (tensorFun B).map₂ (((tensorFun B).mapId (y₁, y₂ ⊗ w)).hom ×ₘ 𝟙 S) := by
        rw [← whiskerLeft_comp, ← comp_whiskerRight, hAA, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ srcTop w S) (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂)) (assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂))).inv ⊗≫
        (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (tensorLeftComp y₂ (runitInv w) (𝟙 w ⊗ₘ S)).inv) ▷ (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂)) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ runitInv w) (𝟙 y₂ ⊗ₘ 𝟙 w ⊗ₘ S)).inv ▷ (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂)) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ 𝟙 w ⊗ₘ S) (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂))).hom ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ◁ (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ 𝟙 w ⊗ₘ S) (assocInv y₂ w (z₁ ⊗ z₂))).hom) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ◁ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (assocInvNat (𝟙 y₂) (𝟙 w) S).hom)) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ◁ (tensorLeftComp y₁ (assocInv y₂ w (unitObj B)) ((𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S)).inv) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) (𝟙 y₁ ⊗ₘ assocInv y₂ w (unitObj B)) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S)).inv ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ runitInv w) (assocInv y₂ w (unitObj B))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (runitInvOfTensor y₂ w).inv)) ▷ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S) ≫ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂)) ≫ (𝟙 y₁ ⊗ₘ runitInv (y₂ ⊗ w)) ◁ (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 w) S).hom) ⊗≫
        (𝟙 y₁ ⊗ₘ runitInv (y₂ ⊗ w)) ◁ assocInv y₁ (y₂ ⊗ w) (unitObj B) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((tensorFun B).mapId (y₂, w)).hom) ×ₘ 𝟙 S) ⊗≫ (α_ (𝟙 y₁ ⊗ₘ runitInv (y₂ ⊗ w)) (assocInv y₁ (y₂ ⊗ w) (unitObj B)) ((𝟙 y₁ ⊗ₘ 𝟙 (y₂ ⊗ w)) ⊗ₘ S)).inv ⊗≫ (runitInvOfTensor y₁ (y₂ ⊗ w)).inv ▷ ((𝟙 y₁ ⊗ₘ 𝟙 (y₂ ⊗ w)) ⊗ₘ S) ⊗≫ runitInv (y₁ ⊗ y₂ ⊗ w) ◁ (tensorFun B).map₂ (((tensorFun B).mapId (y₁, y₂ ⊗ w)).hom ×ₘ 𝟙 S) := by
        bicategory
    _ = (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ srcTop w S) (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂)) (assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂))).inv ⊗≫
        (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (tensorLeftComp y₂ (runitInv w) (𝟙 w ⊗ₘ S)).inv) ▷ (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂)) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ runitInv w) (𝟙 y₂ ⊗ₘ 𝟙 w ⊗ₘ S)).inv ▷ (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂)) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ 𝟙 w ⊗ₘ S) (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂))).hom ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ◁ (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ 𝟙 w ⊗ₘ S) (assocInv y₂ w (z₁ ⊗ z₂))).hom) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ◁ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (assocInvNat (𝟙 y₂) (𝟙 w) S).hom)) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ◁ (tensorLeftComp y₁ (assocInv y₂ w (unitObj B)) ((𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S)).inv) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) (𝟙 y₁ ⊗ₘ assocInv y₂ w (unitObj B)) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S)).inv ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ w (unitObj B))) ◁ (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 w) S).hom ≫ ((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ runitInv w) (assocInv y₂ w (unitObj B))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (runitInvOfTensor y₂ w).inv)) ▷ (assocInv y₁ (y₂ ⊗ w) (unitObj B) ≫ ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S))) ⊗≫
        (𝟙 y₁ ⊗ₘ runitInv (y₂ ⊗ w)) ◁ assocInv y₁ (y₂ ⊗ w) (unitObj B) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((tensorFun B).mapId (y₂, w)).hom) ×ₘ 𝟙 S) ⊗≫ (α_ (𝟙 y₁ ⊗ₘ runitInv (y₂ ⊗ w)) (assocInv y₁ (y₂ ⊗ w) (unitObj B)) ((𝟙 y₁ ⊗ₘ 𝟙 (y₂ ⊗ w)) ⊗ₘ S)).inv ⊗≫ (runitInvOfTensor y₁ (y₂ ⊗ w)).inv ▷ ((𝟙 y₁ ⊗ₘ 𝟙 (y₂ ⊗ w)) ⊗ₘ S) ⊗≫ runitInv (y₁ ⊗ y₂ ⊗ w) ◁ (tensorFun B).map₂ (((tensorFun B).mapId (y₁, y₂ ⊗ w)).hom ×ₘ 𝟙 S) := by
        rw [← whisker_exchange]
    _ = (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ srcTop w S) (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂)) (assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂))).inv ⊗≫
        (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (tensorLeftComp y₂ (runitInv w) (𝟙 w ⊗ₘ S)).inv) ▷ (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂)) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ runitInv w) (𝟙 y₂ ⊗ₘ 𝟙 w ⊗ₘ S)).inv ▷ (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂)) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ 𝟙 w ⊗ₘ S) (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂))).hom ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ◁ (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ 𝟙 w ⊗ₘ S) (assocInv y₂ w (z₁ ⊗ z₂))).hom) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ◁ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (assocInvNat (𝟙 y₂) (𝟙 w) S).hom)) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ◁ (tensorLeftComp y₁ (assocInv y₂ w (unitObj B)) ((𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S)).inv) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) (𝟙 y₁ ⊗ₘ assocInv y₂ w (unitObj B)) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S)).inv ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ w (unitObj B))) ◁ (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 w) S).hom ≫ ((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ runitInv w) (assocInv y₂ w (unitObj B))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (runitInvOfTensor y₂ w).inv)) ▷ (assocInv y₁ (y₂ ⊗ w) (unitObj B) ≫ ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S))) ⊗≫
        (((𝟙 y₁ ⊗ₘ runitInv (y₂ ⊗ w)) ≫ assocInv y₁ (y₂ ⊗ w) (unitObj B)) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((tensorFun B).mapId (y₂, w)).hom) ×ₘ 𝟙 S) : ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S) ⟶ ((𝟙 y₁ ⊗ₘ 𝟙 (y₂ ⊗ w)) ⊗ₘ S)) ≫ (runitInvOfTensor y₁ (y₂ ⊗ w)).inv ▷ ((𝟙 y₁ ⊗ₘ 𝟙 (y₂ ⊗ w)) ⊗ₘ S)) ⊗≫ runitInv (y₁ ⊗ y₂ ⊗ w) ◁ (tensorFun B).map₂ (((tensorFun B).mapId (y₁, y₂ ⊗ w)).hom ×ₘ 𝟙 S) := by
        bicategory
    _ = (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ srcTop w S) (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂)) (assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂))).inv ⊗≫
        (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (tensorLeftComp y₂ (runitInv w) (𝟙 w ⊗ₘ S)).inv) ▷ (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂)) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ runitInv w) (𝟙 y₂ ⊗ₘ 𝟙 w ⊗ₘ S)).inv ▷ (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂)) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ 𝟙 w ⊗ₘ S) (𝟙 y₁ ⊗ₘ assocInv y₂ w (z₁ ⊗ z₂))).hom ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ◁ (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ 𝟙 w ⊗ₘ S) (assocInv y₂ w (z₁ ⊗ z₂))).hom) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ◁ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (assocInvNat (𝟙 y₂) (𝟙 w) S).hom)) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ◁ (tensorLeftComp y₁ (assocInv y₂ w (unitObj B)) ((𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S)).inv) ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) (𝟙 y₁ ⊗ₘ assocInv y₂ w (unitObj B)) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S)).inv ▷ assocInv y₁ (y₂ ⊗ w) (z₁ ⊗ z₂) ⊗≫
        (((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ runitInv w) ≫ (𝟙 y₁ ⊗ₘ assocInv y₂ w (unitObj B))) ◁ (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 w) S).hom ≫ ((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ runitInv w) (assocInv y₂ w (unitObj B))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (runitInvOfTensor y₂ w).inv)) ▷ (assocInv y₁ (y₂ ⊗ w) (unitObj B) ≫ ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S))) ⊗≫
        ((runitInvOfTensor y₁ (y₂ ⊗ w)).inv ▷ ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S) ≫ runitInv (y₁ ⊗ y₂ ⊗ w) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((tensorFun B).mapId (y₂, w)).hom) ×ₘ 𝟙 S) : ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S) ⟶ ((𝟙 y₁ ⊗ₘ 𝟙 (y₂ ⊗ w)) ⊗ₘ S))) ⊗≫ runitInv (y₁ ⊗ y₂ ⊗ w) ◁ (tensorFun B).map₂ (((tensorFun B).mapId (y₁, y₂ ⊗ w)).hom ×ₘ 𝟙 S) := by
        rw [whisker_exchange (runitInvOfTensor y₁ (y₂ ⊗ w)).inv ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((tensorFun B).mapId (y₂, w)).hom) ×ₘ 𝟙 S) : ((𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ 𝟙 w) ⊗ₘ S) ⟶ ((𝟙 y₁ ⊗ₘ 𝟙 (y₂ ⊗ w)) ⊗ₘ S))]
    _ = _ := by
        bicategory

end BrickHelpers

end Cattrace.BraidedMonoidalBicategory
