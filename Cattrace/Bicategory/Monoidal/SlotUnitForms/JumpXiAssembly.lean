import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpNaturality

/-!
# The bookkeeping of the Ξ-stretch core L1''₁: nested shapes under `U_W ⊗ −`, the merge of three, the naturality of the top jump

G2's second generic part for L1''₁ (`jumpsUnderSource_eq_srcAcross₁`, G3's `SlotUnitForms.JumpXiCore`) and its stacked
form L1''₁(T); everything here is free of the one-strand source `E` (the `E`-dependent half, `srcSide_*` and the assembly
`xiCore₁_assembly`, stays in the proof file).

* `tlComp₁₂_nested`, `tlComp₁₂_trans_whiskerRight`: `U_W ⊗ −` on a nested shape `X ≪≫ Y ▷ c ≪≫ α ≪≫ s ◁ M`.
* `mergedJumpTop_eq_jumpUnderTop`: the merged jump is the un-nesting followed by the top jump of the bundle.
* `mergeTop₃Cell`, `mergeTop₃_rebr_eq`, `mergeTop₃_eq_mergeTop₂`: the merge of three strands through the merge of two
  (`U_u ⊗ −` on the associator of the inner block, then `mergeTop₂ z₁ z₂ u (t ⊗ r)`).
* `rhsNested_hom_eq`: the right side of L1''₁ (jumps under `w₄`, `v`, `w₁`, merges at `(v,w₄)` and `(w₁; v⊗w₄)`) is the
  two un-nestings followed by the top jump of `w₁ ⊗ (v ⊗ w₄)`.
* `assocCounit_carry`: the counit of the associator carried across `assocNat`/`assocInvNat` (the general form of
  `counitCarry_eq`).
* `unitIns_modif_eq`, `jumpUnderTop_modif_eq`: the inserted unit of `a_{z₁,z₂,W}` and the top jump `jumpUnderTop W S` are
  natural along `G : W ⟶ W'` (from `assocUnit_isModif`, `jumpUnderCell_isModif`).

**Sorries.** None here. Inherited `sorryAx`: `mergeTop₃_rebr_eq`, `mergeTop₃_eq_mergeTop₂`, `rhsNested_hom_eq` through
`rebr_eq_cell` (`Cell.eval_unique`) and the merges' `rebr` (`threeFoldBraid_quasistrictBookkeeping`, both
`ThreeFoldBraidCompat.Words`, node `lem_3_fold_braid_compat_assoc_bookkeeping`); `mergedJumpTop_eq_jumpUnderTop`,
`rhsNested_hom_eq` in addition through `nestedJumpTop_eq` (`jumpUnderCell_tensor`, `braidUnitInvZeta_tensor`, node
`lem_braiding_unit_inv_zeta_tensor`). Every other declaration: `propext`, `Classical.choice`, `Quot.sound`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

noncomputable section

/-! ### Bookkeeping for the assembly of L1''₁: the merged jump through `jumpUnderTop`, `U_W ⊗ −` on a nested shape -/

section Assembly

variable {B : Type u} [Bicategory.{w, v} B]

section TlCompShapes

variable [SyllepticMonoidalBicategoryStruct B] (W : B)

/-- `U_W ⊗ −` on the shape `X ; (Y ▷ c) ; α ; (s ◁ M)` of a nested jump is the shape of the whiskered cells. -/
theorem tlComp₁₂_nested {Y Z₁ Z₂ V : B} {f : Y ⟶ V} {g : Y ⟶ Z₁} {c : Z₁ ⟶ V} {s : Y ⟶ Z₂} {m : Z₂ ⟶ Z₁}
    {n : Z₂ ⟶ V} (X : f ≅ g ≫ c) (Yi : g ≅ s ≫ m) (M : m ≫ c ≅ n) :
    tlComp₁₂ W (X ≪≫ whiskerRightIso Yi c ≪≫ α_ s m c ≪≫ whiskerLeftIso s M) =
      tlComp₁₂ W X ≪≫ whiskerRightIso (tlComp₁₂ W Yi) (𝟙 W ⊗ₘ c) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 W ⊗ₘ s) (tlComp₂₁ W M) := by
  ext
  simp only [tlComp₁₂, tlComp₂₁, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  repeat rw [map₂_id_prod_comp]
  rw [map₂_id_prod_whiskerRight, map₂_id_prod_whiskerLeft, map₂_id_prod_associator_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  bicategory

/-- `U_W ⊗ −` on `η ; (θ ▷ h)`: the tensorator of the last letter stays. -/
theorem tlComp₁₂_trans_whiskerRight {Y Z₁ Z₂ V : B} {f : Y ⟶ V} {g : Y ⟶ Z₁} {h : Z₁ ⟶ V} {g₁ : Y ⟶ Z₂}
    {g₂ : Z₂ ⟶ Z₁} (η : f ≅ g ≫ h) (θ : g ≅ g₁ ≫ g₂) :
    tlComp₁₂ W (η ≪≫ whiskerRightIso θ h) = tlComp₁₂ W η ≪≫ whiskerRightIso (tlWhisk W θ) (𝟙 W ⊗ₘ h) := by
  ext
  simp only [tlComp₁₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    whiskerRightIso_hom, Category.assoc]
  rw [map₂_id_prod_comp, map₂_id_prod_whiskerRight]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end TlCompShapes

variable [SyllepticMonoidalBicategory B]

/-- The merged nested jump is the un-nesting book followed by the top jump of the bundle `u ⊗ t`, whiskered by
`a_{u,t,Z}`, with the final rebracketing. -/
theorem mergedJumpTop_eq_jumpUnderTop (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    mergedJumpTop u t S =
      (topInsertUnnest' u t S ≪≫ (α_ _ _ _).symm) ≪≫
        whiskerRightIso (jumpUnderTop (u ⊗ t) S) (assoc u t (z₁ ⊗ z₂)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (srcIns (u ⊗ t) S) (α_ _ _ _) := by
  rw [jumpUnderTop_eq]
  ext
  simp only [mergedJumpTop, assocUnitBraid, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.comp_id, whiskerLeft_comp,
    comp_whiskerRight]
  bicategory

section MergeThree

/-- The formal bookkeeping cell of `mergeTop₃`'s `rebr`: the crossing block `a• ⊙ (b ⊙ a)` of the two strands above `u`
rebracketed and split by the tensorator into `(U_u ⊗ (a• ⊙ b)) ⊙ (U_u ⊗ a)`, then `mergeTop₂Cell` at the bundle `t ⊗ r`
whiskered by the idle last letter `U_u ⊗ a_{t,r,Z}`, with the reassociations of `⊙`. -/
def mergeTop₃Cell (z₁ z₂ u t r : Obj B) :
    Cell (.comp (wCrossUnder z₁ z₂ u (t.tensor r))
        (.whiskerL u (wBlock₂ z₁ z₂ t r (.braid (z₁.tensor z₂) (t.tensor r)))))
      (wBlock₃ z₁ z₂ u t r (wHexR (z₁.tensor z₂) u (t.tensor r))) :=
  let Z := z₁.tensor z₂
  let T := t.tensor r
  let CU := wCrossUnder z₁ z₂ u T
  let Ai₀ := Word.assocInv z₁ z₂ T
  let b₀ := Word.braid Z T
  let a₀ := Word.assoc t r Z
  let Ai' := Word.assocInv z₁ z₂ (u.tensor T)
  let Hx := wHexR Z u T
  let a' := Word.assoc u T Z
  .trans (.compL CU (.whiskerL u (.symm (.compAssoc Ai₀ b₀ a₀))))
  (.trans (.compL CU (.symm (.whiskerLComp u (Ai₀.comp b₀) a₀)))
  (.trans (.symm (.compAssoc CU (Word.whiskerL u (Ai₀.comp b₀)) (Word.whiskerL u a₀)))
  (.trans (.compR (mergeTop₂Cell z₁ z₂ u T) (Word.whiskerL u a₀))
  (.trans (.compAssoc Ai' (Hx.comp a') (Word.whiskerL u a₀))
  (.compL Ai' (.compAssoc Hx a' (Word.whiskerL u a₀)))))))

/-- `mergeTop₃`'s `rebr` is the 2-cell of `mergeTop₃Cell` (`rebr_eq_cell`). -/
theorem mergeTop₃_rebr_eq (z₁ z₂ u t r : B) :
    rebr (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor (.atom r)))
        (.whiskerL (.atom u) (wBlock₂ (.atom z₁) (.atom z₂) (.atom t) (.atom r)
          (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom t).tensor (.atom r))))))
      (wBlock₃ (.atom z₁) (.atom z₂) (.atom u) (.atom t) (.atom r)
        (wHexR ((Obj.atom z₁).tensor (.atom z₂)) (.atom u) ((Obj.atom t).tensor (.atom r)))) =
    (mergeTop₃Cell (.atom z₁) (.atom z₂) (.atom u) (.atom t) (.atom r)).eval :=
  rebr_eq_cell _ _

set_option maxHeartbeats 1000000 in
/-- **`mergeTop₃` through `mergeTop₂` at the bundle**: the crossing block of the two strands above `u` is rebracketed and
split by the tensorator, then `mergeTop₂ z₁ z₂ u (t ⊗ r)` acts under the idle last letter `U_u ⊗ a_{t,r,Z}`. -/
theorem mergeTop₃_eq_mergeTop₂ (z₁ z₂ u t r : B) :
    mergeTop₃ z₁ z₂ u t r =
      whiskerLeftIso (crossUnder z₁ z₂ u (t ⊗ r))
          (tlComp₁₂ u (α_ (assocInv z₁ z₂ (t ⊗ r)) (braid (z₁ ⊗ z₂) (t ⊗ r)) (assoc t r (z₁ ⊗ z₂))).symm) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (mergeTop₂ z₁ z₂ u (t ⊗ r)) (𝟙 u ⊗ₘ assoc t r (z₁ ⊗ z₂)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assocInv z₁ z₂ (u ⊗ (t ⊗ r))) (α_ _ _ _) := by
  rw [mergeTop₂_eq_cells, mergeTop₃, mergeTop₃_rebr_eq]
  ext
  dsimp only [mergeTop₃Cell, mergeTop₂Cell, Cell.eval, Word.eval, Obj.eval, whiskerLeftIso, whiskerRightIso, Iso.trans,
    Iso.symm, Iso.refl, tlIso, PrelaxFunctor.map₂Iso, Functor.mapIso, PrelaxFunctor.mapFunctor, Iso.prod, tlComp₁₂,
    assocUnitBraid, tlWhisk, crossTop, crossUnder, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso]
  repeat rw [map₂_id_prod_comp]
  bicategory

end MergeThree

section RhsNormal

variable (w₁ v w₄ : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

local notation "tv" => (v ⊗ w₄)
local notation "zZ" => (z₁ ⊗ z₂)
local notation "aV" => (assoc v w₄ (z₁ ⊗ z₂))
local notation "aW" => (assoc w₁ (v ⊗ w₄) (z₁ ⊗ z₂))
local notation "jT" => (jumpUnderTop w₄ S)
local notation "jSv" => (jumpUnderStrand v w₄ S)
local notation "jSw" => (jumpUnderStrand w₁ (v ⊗ w₄) S)
local notation "jTW" => (jumpUnderTop (w₁ ⊗ (v ⊗ w₄)) S)
local notation "M₂" => (mergeTop₂ z₁ z₂ v w₄)
local notation "M₃" => (mergeTop₃ z₁ z₂ w₁ v w₄)
local notation "tIUv" => (topInsertUnnest' v w₄ S)
local notation "tIUw" => (topInsertUnnest' w₁ (v ⊗ w₄) S)
local notation "cT₄" => (crossTop z₁ z₂ w₄)
local notation "cT" => (crossTop z₁ z₂ (v ⊗ w₄))
local notation "cUv" => (crossUnder z₁ z₂ v w₄)
local notation "cB₂" => (crossBlock₂ z₁ z₂ v w₄)
local notation "cU" => (crossUnder z₁ z₂ w₁ (v ⊗ w₄))
local notation "sIv" => (srcIns (v ⊗ w₄) S)
local notation "sIW" => (srcIns (w₁ ⊗ (v ⊗ w₄)) S)

set_option maxHeartbeats 1000000 in
/-- **The right side of L1''₁ bundled**: the jumps under `w₄`, `v`, `w₁` with the merges at `(v,w₄)` and `(w₁; v⊗w₄)`
are the two un-nestings (`topInsertUnnest'` at `(v,w₄)` under `U_{w₁} ⊗ −`, then at `(w₁, v⊗w₄)`) followed by the top jump
of the bundle `w₁ ⊗ (v ⊗ w₄)` (`nestedJumpTop_eq` twice, `mergeTop₃_eq_mergeTop₂`). -/
theorem rhsNested_hom_eq :
    (tlComp₁₂ w₁ (tlComp₁₂ v jT)).hom ≫
      (whiskerRightIso (tlComp₁₂ w₁ jSv) (𝟙 w₁ ⊗ₘ (𝟙 v ⊗ₘ cT₄)) ≪≫ α_ _ _ _).hom ≫
      (whiskerRightIso jSw ((𝟙 w₁ ⊗ₘ cUv) ≫ (𝟙 w₁ ⊗ₘ (𝟙 v ⊗ₘ cT₄))) ≪≫ α_ _ _ _).hom ≫
      (whiskerLeftIso sIW (whiskerLeftIso cU (tlComp₂₁ w₁ M₂))).hom ≫
      (whiskerLeftIso sIW M₃).hom =
    (tlComp₁₂ w₁ (tIUv ≪≫ (α_ _ _ _).symm)).hom ⊗≫
      ((tIUw ≪≫ (α_ _ _ _).symm).hom ≫ (jTW).hom ▷ aW) ▷ (𝟙 w₁ ⊗ₘ aV) ⊗≫
      𝟙 (sIW ≫ crossBlock₃ z₁ z₂ w₁ v w₄) := by
  have hN₁ : (tlComp₁₂ w₁ (nestedJumpTop v w₄ S)).hom =
      (tlComp₁₂ w₁ (tlComp₁₂ v jT)).hom ≫ (tlComp₁₂ w₁ jSv).hom ▷ (𝟙 w₁ ⊗ₘ (𝟙 v ⊗ₘ cT₄)) ≫
        (α_ _ _ _).hom ≫ (𝟙 w₁ ⊗ₘ sIv) ◁ (tlComp₂₁ w₁ M₂).hom := by
    rw [nestedJumpTop, tlComp₁₂_nested]
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  have hN₂ : (nestedJumpTop w₁ tv S).hom =
      (tlComp₁₂ w₁ (jumpUnderTop tv S)).hom ≫ (jSw).hom ▷ (𝟙 w₁ ⊗ₘ cT) ≫ (α_ _ _ _).hom ≫
        sIW ◁ (mergeTop₂ z₁ z₂ w₁ tv).hom := by
    simp only [nestedJumpTop, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  have hM : (tlComp₂₁ w₁ (α_ (assocInv z₁ z₂ tv) (braid zZ tv) aV)).hom =
      (tlComp₁₂ w₁ (α_ (assocInv z₁ z₂ tv) (braid zZ tv) aV).symm).inv := tlComp₂₁_hom_eq _ _
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  calc _ = (tlComp₁₂ w₁ (tlComp₁₂ v jT)).hom ⊗≫ (tlComp₁₂ w₁ jSv).hom ▷ (𝟙 w₁ ⊗ₘ (𝟙 v ⊗ₘ cT₄)) ⊗≫
          ((jSw).hom ▷ ((𝟙 w₁ ⊗ₘ cUv) ≫ (𝟙 w₁ ⊗ₘ (𝟙 v ⊗ₘ cT₄))) ≫ (sIW ≫ cU) ◁ (tlComp₂₁ w₁ M₂).hom) ⊗≫
          sIW ◁ (M₃).hom ⊗≫ 𝟙 (sIW ≫ crossBlock₃ z₁ z₂ w₁ v w₄) := by
        bicategory
    _ = (tlComp₁₂ w₁ (tlComp₁₂ v jT)).hom ⊗≫ (tlComp₁₂ w₁ jSv).hom ▷ (𝟙 w₁ ⊗ₘ (𝟙 v ⊗ₘ cT₄)) ⊗≫
          ((𝟙 w₁ ⊗ₘ sIv) ◁ (tlComp₂₁ w₁ M₂).hom ≫ (jSw).hom ▷ (𝟙 w₁ ⊗ₘ cB₂)) ⊗≫
          sIW ◁ (M₃).hom ⊗≫ 𝟙 (sIW ≫ crossBlock₃ z₁ z₂ w₁ v w₄) := by
        rw [← whisker_exchange]
    _ = (tlComp₁₂ w₁ (nestedJumpTop v w₄ S)).hom ⊗≫ (jSw).hom ▷ (𝟙 w₁ ⊗ₘ cB₂) ⊗≫
          sIW ◁ (M₃).hom ⊗≫ 𝟙 (sIW ≫ crossBlock₃ z₁ z₂ w₁ v w₄) := by
        rw [hN₁]; bicategory
    _ = (tlComp₁₂ w₁ (tIUv ≪≫ (α_ _ _ _).symm)).hom ⊗≫
          (tlComp₁₂ w₁ (jumpUnderTop tv S)).hom ▷ (𝟙 w₁ ⊗ₘ aV) ⊗≫
          ((𝟙 w₁ ⊗ₘ sIv) ◁ (tlComp₁₂ w₁ (α_ (assocInv z₁ z₂ tv) (braid zZ tv) aV).symm).inv ≫
            (jSw).hom ▷ (𝟙 w₁ ⊗ₘ cB₂)) ⊗≫
          (sIW ≫ cU) ◁ (tlComp₁₂ w₁ (α_ (assocInv z₁ z₂ tv) (braid zZ tv) aV).symm).hom ⊗≫
          sIW ◁ ((mergeTop₂ z₁ z₂ w₁ tv).hom ▷ (𝟙 w₁ ⊗ₘ aV)) ⊗≫ 𝟙 (sIW ≫ crossBlock₃ z₁ z₂ w₁ v w₄) := by
        rw [nestedJumpTop_eq, mergedJumpTop_eq_jumpUnderTop, tlComp₁₂_nested, mergeTop₃_eq_mergeTop₂]
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
        rw [hM]
        bicategory
    _ = (tlComp₁₂ w₁ (tIUv ≪≫ (α_ _ _ _).symm)).hom ⊗≫
          (tlComp₁₂ w₁ (jumpUnderTop tv S)).hom ▷ (𝟙 w₁ ⊗ₘ aV) ⊗≫
          ((jSw).hom ▷ ((𝟙 w₁ ⊗ₘ cT) ≫ (𝟙 w₁ ⊗ₘ aV)) ≫
            (sIW ≫ cU) ◁ (tlComp₁₂ w₁ (α_ (assocInv z₁ z₂ tv) (braid zZ tv) aV).symm).inv) ⊗≫
          (sIW ≫ cU) ◁ (tlComp₁₂ w₁ (α_ (assocInv z₁ z₂ tv) (braid zZ tv) aV).symm).hom ⊗≫
          sIW ◁ ((mergeTop₂ z₁ z₂ w₁ tv).hom ▷ (𝟙 w₁ ⊗ₘ aV)) ⊗≫ 𝟙 (sIW ≫ crossBlock₃ z₁ z₂ w₁ v w₄) := by
        rw [whisker_exchange]
    _ = (tlComp₁₂ w₁ (tIUv ≪≫ (α_ _ _ _).symm)).hom ⊗≫
          (tlComp₁₂ w₁ (jumpUnderTop tv S)).hom ▷ (𝟙 w₁ ⊗ₘ aV) ⊗≫
          (jSw).hom ▷ ((𝟙 w₁ ⊗ₘ cT) ≫ (𝟙 w₁ ⊗ₘ aV)) ⊗≫
          ((sIW ≫ cU) ◁ (tlComp₁₂ w₁ (α_ (assocInv z₁ z₂ tv) (braid zZ tv) aV).symm).inv ≫
            (sIW ≫ cU) ◁ (tlComp₁₂ w₁ (α_ (assocInv z₁ z₂ tv) (braid zZ tv) aV).symm).hom) ⊗≫
          sIW ◁ ((mergeTop₂ z₁ z₂ w₁ tv).hom ▷ (𝟙 w₁ ⊗ₘ aV)) ⊗≫ 𝟙 (sIW ≫ crossBlock₃ z₁ z₂ w₁ v w₄) := by
        bicategory
    _ = (tlComp₁₂ w₁ (tIUv ≪≫ (α_ _ _ _).symm)).hom ⊗≫
          (tlComp₁₂ w₁ (jumpUnderTop tv S)).hom ▷ (𝟙 w₁ ⊗ₘ aV) ⊗≫
          (jSw).hom ▷ ((𝟙 w₁ ⊗ₘ cT) ≫ (𝟙 w₁ ⊗ₘ aV)) ⊗≫
          𝟙 ((sIW ≫ cU) ≫ ((𝟙 w₁ ⊗ₘ cT) ≫ (𝟙 w₁ ⊗ₘ aV))) ⊗≫
          sIW ◁ ((mergeTop₂ z₁ z₂ w₁ tv).hom ▷ (𝟙 w₁ ⊗ₘ aV)) ⊗≫ 𝟙 (sIW ≫ crossBlock₃ z₁ z₂ w₁ v w₄) := by
        rw [whiskerLeft_inv_hom]
    _ = (tlComp₁₂ w₁ (tIUv ≪≫ (α_ _ _ _).symm)).hom ⊗≫
          ((tlComp₁₂ w₁ (jumpUnderTop tv S)).hom ≫ (jSw).hom ▷ (𝟙 w₁ ⊗ₘ cT) ≫ (α_ _ _ _).hom ≫
            sIW ◁ (mergeTop₂ z₁ z₂ w₁ tv).hom) ▷ (𝟙 w₁ ⊗ₘ aV) ⊗≫ 𝟙 (sIW ≫ crossBlock₃ z₁ z₂ w₁ v w₄) := by
        bicategory
    _ = (tlComp₁₂ w₁ (tIUv ≪≫ (α_ _ _ _).symm)).hom ⊗≫ (nestedJumpTop w₁ tv S).hom ▷ (𝟙 w₁ ⊗ₘ aV) ⊗≫
          𝟙 (sIW ≫ crossBlock₃ z₁ z₂ w₁ v w₄) := by
        rw [hN₂]
    _ = _ := by
        rw [nestedJumpTop_eq, mergedJumpTop_eq_jumpUnderTop]
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
        bicategory

end RhsNormal

/-- **The counit of `a` carried along `(f, g, h)`** (`assocCounit_isModif` inverted): the inverse counit at `(X, Y, Z)`
followed by the inverse naturality cells of `a` and `a•` at `(f, g, h)` is the inverse counit at `(X', Y', Z')`. -/
theorem assocCounit_carry {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (λ_ (f ⊗ₘ (g ⊗ₘ h))).inv ≫ (assocCounit X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h)) ≫
        (α_ (assocInv X Y Z) (assoc X Y Z) (f ⊗ₘ (g ⊗ₘ h))).hom ≫ assocInv X Y Z ◁ (assocNat f g h).inv ≫
        (α_ (assocInv X Y Z) ((f ⊗ₘ g) ⊗ₘ h) (assoc X' Y' Z')).inv ≫ (assocInvNat f g h).inv ▷ assoc X' Y' Z' ≫
        (α_ (f ⊗ₘ (g ⊗ₘ h)) (assocInv X' Y' Z') (assoc X' Y' Z')).hom =
      (ρ_ (f ⊗ₘ (g ⊗ₘ h))).inv ≫ (f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').inv := by
  have E : (f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').hom ≫ (idNat (f ⊗ₘ (g ⊗ₘ h))).hom =
      (compNat (assocInvNat f g h) (assocNat f g h)).hom ≫ (assocCounit X Y Z).hom ▷ (f ⊗ₘ (g ⊗ₘ h)) :=
    assocCounit_isModif f g h
  simp only [compNat_hom, idNat_hom, Category.assoc] at E
  rw [← Category.assoc, Iso.comp_inv_eq] at E
  rw [← cancel_mono ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').hom ≫ (ρ_ (f ⊗ₘ (g ⊗ₘ h))).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]
  rw [E]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc,
    whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]

section JumpTopModif

variable {W W' : B} (G : W ⟶ W') {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

local notation "zZ" => (z₁ ⊗ z₂)
local notation "GZ" => (𝟙 (z₁ ⊗ z₂) ⊗ₘ G)
local notation "GG" => (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ G))
local notation "YG" => ((𝟙 z₁ ⊗ₘ 𝟙 z₂) ⊗ₘ G)
local notation "Gb" => (G ⊗ₘ 𝟙 (z₁ ⊗ z₂))
local notation "aZW" => (assoc z₁ z₂ W)
local notation "aZW'" => (assoc z₁ z₂ W')
local notation "AiW" => (assocInv z₁ z₂ W)
local notation "AiW'" => (assocInv z₁ z₂ W')
local notation "bW" => (braid (z₁ ⊗ z₂) W)
local notation "bW'" => (braid (z₁ ⊗ z₂) W')
local notation "LW" => (lunitInv W)
local notation "LW'" => (lunitInv W')
local notation "SW" => (S ⊗ₘ 𝟙 W)
local notation "SW'" => (S ⊗ₘ 𝟙 W')
local notation "ηW" => (assocUnit z₁ z₂ W)
local notation "ηW'" => (assocUnit z₁ z₂ W')
local notation "tILG" => (tensorIdLeft z₁ z₂ G)
local notation "aNG" => (assocNat (𝟙 z₁) (𝟙 z₂) G)
local notation "aING" => (assocInvNat (𝟙 z₁) (𝟙 z₂) G)
local notation "lING" => (lunitInvNaturality G)
local notation "bISG" => (blockInterchange S G)
local notation "bNG" => (braidNat (𝟙 (z₁ ⊗ z₂)) G)
local notation "rING" => (runitInvNaturality G)
local notation "bIGS" => (blockInterchange G S)

/-- **The inserted unit of `a_{z₁,z₂,−}` is natural in the strand**: along `G`, with the strand's event written
`U_Z ⊗ G` (`slotKappa`, `assocInvNat` with the unit constraint `tensorIdLeft`), from `assocUnit_isModif`. -/
theorem unitIns_modif_eq :
    GZ ◁ (ηW').hom ≫ (compNat (slotKappa z₁ z₂ G) (aING ≪≫ whiskerLeftIso AiW tILG)).hom =
      (idNat GZ).hom ≫ (ηW).hom ▷ GZ := by
  have E : YG ◁ (ηW').hom ≫ (compNat aNG aING).hom = (idNat YG).hom ≫ (ηW).hom ▷ YG :=
    assocUnit_isModif (𝟙 z₁) (𝟙 z₂) G
  simp only [compNat_hom, idNat_hom, slotKappa, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Category.assoc] at E ⊢
  calc _ = 𝟙 (GZ ≫ 𝟙 (zZ ⊗ W')) ⊗≫ (GZ ◁ (ηW').hom ≫ (tILG).inv ▷ (aZW' ≫ AiW')) ⊗≫
          ((α_ YG aZW' AiW').inv ≫ (aNG).hom ▷ AiW' ≫ (α_ aZW GG AiW').hom ≫ aZW ◁ (aING).hom ≫
            (α_ aZW AiW YG).inv) ⊗≫ (aZW ≫ AiW) ◁ (tILG).hom ⊗≫ 𝟙 ((aZW ≫ AiW) ≫ GZ) := by
        bicategory
    _ = 𝟙 (GZ ≫ 𝟙 (zZ ⊗ W')) ⊗≫ ((tILG).inv ▷ 𝟙 (zZ ⊗ W') ≫ YG ◁ (ηW').hom) ⊗≫
          ((α_ YG aZW' AiW').inv ≫ (aNG).hom ▷ AiW' ≫ (α_ aZW GG AiW').hom ≫ aZW ◁ (aING).hom ≫
            (α_ aZW AiW YG).inv) ⊗≫ (aZW ≫ AiW) ◁ (tILG).hom ⊗≫ 𝟙 ((aZW ≫ AiW) ≫ GZ) := by
        rw [whisker_exchange]
    _ = 𝟙 (GZ ≫ 𝟙 (zZ ⊗ W')) ⊗≫ (tILG).inv ▷ 𝟙 (zZ ⊗ W') ⊗≫
          (YG ◁ (ηW').hom ≫ (α_ YG aZW' AiW').inv ≫ (aNG).hom ▷ AiW' ≫ (α_ aZW GG AiW').hom ≫
            aZW ◁ (aING).hom ≫ (α_ aZW AiW YG).inv) ⊗≫ (aZW ≫ AiW) ◁ (tILG).hom ⊗≫ 𝟙 ((aZW ≫ AiW) ≫ GZ) := by
        bicategory
    _ = 𝟙 (GZ ≫ 𝟙 (zZ ⊗ W')) ⊗≫ (tILG).inv ▷ 𝟙 (zZ ⊗ W') ⊗≫
          ((ρ_ YG).hom ≫ (λ_ YG).inv ≫ (ηW).hom ▷ YG) ⊗≫ (aZW ≫ AiW) ◁ (tILG).hom ⊗≫ 𝟙 ((aZW ≫ AiW) ≫ GZ) := by
        rw [E]
    _ = 𝟙 (GZ ≫ 𝟙 (zZ ⊗ W')) ⊗≫ (tILG).inv ▷ 𝟙 (zZ ⊗ W') ⊗≫
          ((ηW).hom ▷ YG ≫ (aZW ≫ AiW) ◁ (tILG).hom) ⊗≫ 𝟙 ((aZW ≫ AiW) ≫ GZ) := by
        bicategory
    _ = 𝟙 (GZ ≫ 𝟙 (zZ ⊗ W')) ⊗≫ (tILG).inv ▷ 𝟙 (zZ ⊗ W') ⊗≫
          (𝟙 (zZ ⊗ W) ◁ (tILG).hom ≫ (ηW).hom ▷ GZ) ⊗≫ 𝟙 ((aZW ≫ AiW) ≫ GZ) := by
        rw [← whisker_exchange]
    _ = 𝟙 (GZ ≫ 𝟙 (zZ ⊗ W')) ⊗≫ ((tILG).inv ≫ (tILG).hom) ⊗≫ (ηW).hom ▷ GZ ⊗≫ 𝟙 ((aZW ≫ AiW) ≫ GZ) := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory

/-- **The top jump is natural in the strand**: along `G : W ⟶ W'`, `jumpUnderTop W S` is a modification from the carry of
`G` past the top insertion (`runitInvNaturality G`, `blockInterchange G S`) to its carry past the inserted source and the
crossing (`srcBottomPast S G`, `assocInvNat`, `tensorIdLeft`, `braidNat`): `jumpUnderCell_isModif` and `unitIns_modif_eq`. -/
theorem jumpUnderTop_modif_eq :
    G ◁ (jumpUnderTop W' S).hom ≫
        (compNat (srcBottomPast S G) (compNat (aING ≪≫ whiskerLeftIso AiW tILG) bNG)).hom =
      (compNat rING (bIGS).symm).hom ≫ (jumpUnderTop W S).hom ▷ Gb := by
  have hJC : G ◁ (jumpUnderCell W' S).hom ≫ (compNat lING (compNat bISG bNG)).hom =
      (compNat rING (bIGS).symm).hom ≫ (jumpUnderCell W S).hom ▷ Gb := jumpUnderCell_isModif G S
  have hU : GZ ◁ (ηW').hom ≫ (compNat (slotKappa z₁ z₂ G) (aING ≪≫ whiskerLeftIso AiW tILG)).hom =
      (idNat GZ).hom ≫ (ηW).hom ▷ GZ := unitIns_modif_eq G
  simp only [compNat_hom, idNat_hom, Iso.trans_hom, whiskerLeftIso_hom, slotKappa, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc] at hJC hU
  rw [jumpUnderTop_eq, jumpUnderTop_eq, srcBottomPast_eq_compNat]
  simp only [assocUnitBraid, compNat_hom, slotKappa, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.comp_id, whiskerLeft_comp,
    comp_whiskerRight]
  calc _ = 𝟙 (G ≫ srcTop W' S) ⊗≫ G ◁ (jumpUnderCell W' S).hom ⊗≫
          ((G ≫ (LW' ≫ SW')) ◁ ((λ_ bW').inv ≫ (ηW').hom ▷ bW') ≫
            ((α_ G LW' SW').inv ≫ (lING).hom ▷ SW' ≫ (α_ LW (𝟙 (unitObj B) ⊗ₘ G) SW').hom ≫ LW ◁ (bISG).hom ≫
              (α_ LW SW GZ).inv) ▷ ((aZW' ≫ AiW') ≫ bW')) ⊗≫
          (LW ≫ SW) ◁ (((tILG).inv ▷ aZW' ≫ (aNG).hom) ▷ (AiW' ≫ bW')) ⊗≫
          (LW ≫ SW) ◁ (aZW ◁ (((aING).hom ≫ AiW ◁ (tILG).hom) ▷ bW')) ⊗≫
          (LW ≫ SW) ◁ (aZW ◁ AiW ◁ (bNG).hom) ⊗≫ 𝟙 ((srcIns W S ≫ crossTop z₁ z₂ W) ≫ Gb) := by
        bicategory
    _ = 𝟙 (G ≫ srcTop W' S) ⊗≫ G ◁ (jumpUnderCell W' S).hom ⊗≫
          (((α_ G LW' SW').inv ≫ (lING).hom ▷ SW' ≫ (α_ LW (𝟙 (unitObj B) ⊗ₘ G) SW').hom ≫ LW ◁ (bISG).hom ≫
              (α_ LW SW GZ).inv) ▷ bW' ≫ ((LW ≫ SW) ≫ GZ) ◁ ((λ_ bW').inv ≫ (ηW').hom ▷ bW')) ⊗≫
          (LW ≫ SW) ◁ (((tILG).inv ▷ aZW' ≫ (aNG).hom) ▷ (AiW' ≫ bW')) ⊗≫
          (LW ≫ SW) ◁ (aZW ◁ (((aING).hom ≫ AiW ◁ (tILG).hom) ▷ bW')) ⊗≫
          (LW ≫ SW) ◁ (aZW ◁ AiW ◁ (bNG).hom) ⊗≫ 𝟙 ((srcIns W S ≫ crossTop z₁ z₂ W) ≫ Gb) := by
        rw [whisker_exchange]
    _ = 𝟙 (G ≫ srcTop W' S) ⊗≫ G ◁ (jumpUnderCell W' S).hom ⊗≫ ((α_ G LW' SW').inv ≫ (lING).hom ▷ SW' ≫ (α_ LW (𝟙 (unitObj B) ⊗ₘ G) SW').hom ≫ LW ◁ (bISG).hom ≫
              (α_ LW SW GZ).inv) ▷ bW' ⊗≫
          (LW ≫ SW) ◁ ((GZ ◁ (ηW').hom ≫ (α_ GZ aZW' AiW').inv ≫
            ((tILG).inv ▷ aZW' ≫ (aNG).hom) ▷ AiW' ≫ (α_ aZW GG AiW').hom ≫
            aZW ◁ ((aING).hom ≫ AiW ◁ (tILG).hom) ≫ (α_ aZW AiW GZ).inv) ▷ bW') ⊗≫
          (LW ≫ SW) ◁ (aZW ◁ AiW ◁ (bNG).hom) ⊗≫ 𝟙 ((srcIns W S ≫ crossTop z₁ z₂ W) ≫ Gb) := by
        bicategory
    _ = 𝟙 (G ≫ srcTop W' S) ⊗≫ G ◁ (jumpUnderCell W' S).hom ⊗≫ ((α_ G LW' SW').inv ≫ (lING).hom ▷ SW' ≫ (α_ LW (𝟙 (unitObj B) ⊗ₘ G) SW').hom ≫ LW ◁ (bISG).hom ≫
              (α_ LW SW GZ).inv) ▷ bW' ⊗≫
          (LW ≫ SW) ◁ (((ρ_ GZ).hom ≫ (λ_ GZ).inv ≫ (ηW).hom ▷ GZ) ▷ bW') ⊗≫
          (LW ≫ SW) ◁ (aZW ◁ AiW ◁ (bNG).hom) ⊗≫ 𝟙 ((srcIns W S ≫ crossTop z₁ z₂ W) ≫ Gb) := by
        rw [hU]
    _ = 𝟙 (G ≫ srcTop W' S) ⊗≫ G ◁ (jumpUnderCell W' S).hom ⊗≫ ((α_ G LW' SW').inv ≫ (lING).hom ▷ SW' ≫ (α_ LW (𝟙 (unitObj B) ⊗ₘ G) SW').hom ≫ LW ◁ (bISG).hom ≫
              (α_ LW SW GZ).inv) ▷ bW' ⊗≫
          (LW ≫ SW) ◁ ((ηW).hom ▷ (GZ ≫ bW') ≫ (aZW ≫ AiW) ◁ (bNG).hom) ⊗≫
          𝟙 ((srcIns W S ≫ crossTop z₁ z₂ W) ≫ Gb) := by
        bicategory
    _ = 𝟙 (G ≫ srcTop W' S) ⊗≫ G ◁ (jumpUnderCell W' S).hom ⊗≫ ((α_ G LW' SW').inv ≫ (lING).hom ▷ SW' ≫ (α_ LW (𝟙 (unitObj B) ⊗ₘ G) SW').hom ≫ LW ◁ (bISG).hom ≫
              (α_ LW SW GZ).inv) ▷ bW' ⊗≫
          (LW ≫ SW) ◁ (𝟙 (zZ ⊗ W) ◁ (bNG).hom ≫ (ηW).hom ▷ (bW ≫ Gb)) ⊗≫
          𝟙 ((srcIns W S ≫ crossTop z₁ z₂ W) ≫ Gb) := by
        rw [← whisker_exchange]
    _ = 𝟙 (G ≫ srcTop W' S) ⊗≫
          (G ◁ (jumpUnderCell W' S).hom ≫ (α_ G LW' (SW' ≫ bW')).inv ≫ (lING).hom ▷ (SW' ≫ bW') ≫
            (α_ LW (𝟙 (unitObj B) ⊗ₘ G) (SW' ≫ bW')).hom ≫
            LW ◁ ((α_ (𝟙 (unitObj B) ⊗ₘ G) SW' bW').inv ≫ (bISG).hom ▷ bW' ≫ (α_ SW GZ bW').hom ≫
              SW ◁ (bNG).hom ≫ (α_ SW bW Gb).inv) ≫ (α_ LW (SW ≫ bW) Gb).inv) ⊗≫
          (LW ≫ SW) ◁ ((ηW).hom ▷ (bW ≫ Gb)) ⊗≫ 𝟙 ((srcIns W S ≫ crossTop z₁ z₂ W) ≫ Gb) := by
        bicategory
    _ = 𝟙 (G ≫ srcTop W' S) ⊗≫
          ((α_ G (runitInv W') (𝟙 W' ⊗ₘ S)).inv ≫ (rING).hom ▷ (𝟙 W' ⊗ₘ S) ≫
            (α_ (runitInv W) (G ⊗ₘ 𝟙 (unitObj B)) (𝟙 W' ⊗ₘ S)).hom ≫ runitInv W ◁ (bIGS).inv ≫
            (α_ (runitInv W) (𝟙 W ⊗ₘ S) Gb).inv ≫ (jumpUnderCell W S).hom ▷ Gb) ⊗≫
          (LW ≫ SW) ◁ ((ηW).hom ▷ (bW ≫ Gb)) ⊗≫ 𝟙 ((srcIns W S ≫ crossTop z₁ z₂ W) ≫ Gb) := by
        rw [hJC]
    _ = _ := by
        bicategory

end JumpTopModif

end Assembly

end

end BraidedMonoidalBicategory
end Cattrace
