import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesLiftCubes
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesBridges
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevCells

/-!
# The Boxes identity (H-C), part 5c: the `pentShiftLeft` cell is a modification along the block

DAG node `lem_three_block_openings_sort_bot_levels_boxes` (G2 hand cb, for hand rj's `pentShiftLeft_cube`). `pentShiftLeft X A S W :
(U_X ⊗ a•_{A,S,W}) ⊙ a•_{X,A⊗S,W} ≅ a•_{X,A,S⊗W} ⊙ a•_{X⊗A,S,W} ⊙ (a_{X,A,S} ⊗ U_W)` (ShadowThreeBlockRebracketUpper: the mirrored
pentagon `pentVar₂Mirror` with its last edge inverted by the counit of `a`) is natural in the block `X` along `u : Bx ⟶ Bx'`, with the
kit's passes as the squares: `pentShiftLeft_isModif_weak`, the modification axiom from `compNat (blockInterchange u a•)⁻¹ (k6Gen u (A⊗S) W)⁻¹`
to `compNat (k6Gen u A (S⊗W))⁻¹ (compNat (k6Gen (u ⊗ U_A) S W)⁻¹ (rightStrandLift (assocNatFirst u A S) W))` (rj's statement; rj derives
`pentShiftLeft_cube` from it).

Two steps. (1) `pentShiftLeft_isModif_raw`: the axiom at any 1-cell `(f, g, h, k)`, between the pastings of the raw squares `whiskerNatLeft`,
`assocInvNat`, `whiskerNatRight (assocNat …)` — letter by letter of the definition (`IsModif.leftUnitor_inv`, `assocCounit_isModif`,
`pentVar₂Mirror_isModif_weak`, the `≪⊗≫` glue by `IsModif.bicategoricalIsoComp`); of the weak twins of `SlotUnitForms.Modif`'s
`section Pentagon`, `pentRev_isModif_weak` is in `ThreeBlockCells.PentRevCells` (in-place layering, 2026-11-15) and `pentVar₂Mirror_isModif_weak` is here (same proofs; the sylleptic `pentRev_isModif'` of
`Weak.CyclicShiftMirrorBraidNaturality` is bound too strongly). (2) At `(u, U_A, U_S, U_W)` the raw squares are the kit's letters conjugated
by the unit constraints of `⊗` at the internal 1-cells, which cancel pairwise (`compNat_conj_middle`): `assocInvNat_id_id_id_conj`
(et) for `U_A ⊗ a•_{(U,U,U)}` against `blockInterchange u a•`, `assocInvNat_unitNest_mid` (et) and the new `assocInvNat_unitNest_last` for the
nests `U_A ⊗ U_S`, `U_S ⊗ U_W` inside `a•`'s letters, rj's Bridges `assocInvNat_eq_k6Gen_symm`, `assocNat_eq_assocNatFirst`,
`rightStrandLift_eq_whiskerNatRight` for the kit's cells.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

/-! ### The pentagon twins of `SlotUnitForms.Modif` under the weak class -/

section Pentagon

open BraidedMonoidalBicategory (whiskerLeftEquivCounit_isModif whiskerRightEquivCounit_isModif)

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The mirrored pentagon `pentVar₂Mirror : a•_{X⊗Y,Z,W} ⊙ (a_{X,Y,Z} ⊗ U_W) ≅ a_{X,Y,Z⊗W} ⊙ (U_X ⊗ a•_{Y,Z,W}) ⊙ a•_{X,Y⊗Z,W}`
is a modification: at `(f, g, h, k)` its instances satisfy the axiom from `compNat (assocInvNat (f ⊗ₘ g) h k)
(whiskerNatRight (assocNat f g h) k)` to `compNat (assocNat f g (h ⊗ₘ k)) (compNat (whiskerNatLeft f (assocInvNat g h k))
(assocInvNat f (g ⊗ₘ h) k))` (`IsModif.varSrcFirst` and `IsModif.varTgtLast` of `pentRev_isModif_weak`; the weak twin of
`Modif.pentVar₂Mirror_isModif`). -/
theorem pentVar₂Mirror_isModif_weak {X X' Y Y' Z Z' W W' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W ⟶ W') :
    IsModif (compNat (assocInvNat (f ⊗ₘ g) h k) (whiskerNatRight (assocNat f g h) k))
      (compNat (assocNat f g (h ⊗ₘ k)) (compNat (whiskerNatLeft f (assocInvNat g h k)) (assocInvNat f (g ⊗ₘ h) k)))
      (pentVar₂Mirror X' Y' Z' W').hom (pentVar₂Mirror X Y Z W).hom := by
  have hv := IsModif.varSrcFirst (ε := (assocUnit X Y (Z ⊗ W)).symm) (ε₁ := (assocUnit X' Y' (Z' ⊗ W')).symm)
    (θ := (pentRev X Y Z W).symm) (θ₁ := (pentRev X' Y' Z' W').symm)
    (IsModif.symm (θ := assocUnit X' Y' (Z' ⊗ W')) (θ' := assocUnit X Y (Z ⊗ W)) (assocUnit_isModif f g (h ⊗ₘ k)))
    (IsModif.symm (θ := pentRev X' Y' Z' W') (θ' := pentRev X Y Z W) (pentRev_isModif_weak f g h k))
  have hw : IsModif (assocInvNat (f ⊗ₘ g) h k)
      (compNat (compNat (assocNat f g (h ⊗ₘ k)) (compNat (whiskerNatLeft f (assocInvNat g h k))
        (assocInvNat f (g ⊗ₘ h) k))) (whiskerNatRight (assocInvNat f g h) k))
      (varSrcFirst (assocUnit X' Y' (Z' ⊗ W')).symm (pentRev X' Y' Z' W').symm ≪⊗≫
        Iso.refl ((assoc X' Y' (Z' ⊗ W') ≫ (𝟙 X' ⊗ₘ assocInv Y' Z' W') ≫ assocInv X' (Y' ⊗ Z') W') ≫
          (assocInv X' Y' Z' ⊗ₘ 𝟙 W'))).hom
      (varSrcFirst (assocUnit X Y (Z ⊗ W)).symm (pentRev X Y Z W).symm ≪⊗≫
        Iso.refl ((assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W) ≫
          (assocInv X Y Z ⊗ₘ 𝟙 W))).hom := by
    refine IsModif.bicategoricalIsoComp hv ?_ (IsModif.id _)
    unfold IsModif
    simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, BicategoricalCoherence.assoc'_iso, Category.assoc,
      whiskerLeft_comp, comp_whiskerRight]
    bicategory
  unfold pentVar₂Mirror
  exact IsModif.varTgtLast (η := (whiskerRightEquivCounit (assocCounit X Y Z) W).symm)
    (η₁ := (whiskerRightEquivCounit (assocCounit X' Y' Z') W').symm)
    (IsModif.symm (θ := whiskerRightEquivCounit (assocCounit X' Y' Z') W')
      (θ' := whiskerRightEquivCounit (assocCounit X Y Z) W)
      (whiskerRightEquivCounit_isModif (assocCounit_isModif f g h) k)) hw

/-- **`pentShiftLeft` is a modification** at any 1-cell `(f, g, h, k)`: from the pasting of the raw squares of its source letters
`U ⊗ a•_{−,−,−}`, `a•_{−,−⊗−,−}` to that of its target letters `a•_{−,−,−⊗−}`, `a•_{−⊗−,−,−}`, `a_{−,−,−} ⊗ U`. Letter by letter of
the definition: the unitor, the counit `ε_a` at `(X, Y, Z ⊗ W)` inverted (`assocCounit_isModif`), the mirrored pentagon
(`pentVar₂Mirror_isModif_weak`), the `≪⊗≫` glue (`IsModif.bicategoricalIsoComp`). -/
theorem pentShiftLeft_isModif_raw {X X' Y Y' Z Z' W W' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W ⟶ W') :
    IsModif (compNat (whiskerNatLeft f (assocInvNat g h k)) (assocInvNat f (g ⊗ₘ h) k))
      (compNat (assocInvNat f g (h ⊗ₘ k)) (compNat (assocInvNat (f ⊗ₘ g) h k) (whiskerNatRight (assocNat f g h) k)))
      (pentShiftLeft X' Y' Z' W').hom (pentShiftLeft X Y Z W).hom := by
  have h1 := IsModif.leftUnitor_inv (compNat (whiskerNatLeft f (assocInvNat g h k)) (assocInvNat f (g ⊗ₘ h) k))
  have h2 := (IsModif.symm (θ := assocCounit X' Y' (Z' ⊗ W')) (θ' := assocCounit X Y (Z ⊗ W))
    (assocCounit_isModif f g (h ⊗ₘ k))).whiskerRight
      (compNat (whiskerNatLeft f (assocInvNat g h k)) (assocInvNat f (g ⊗ₘ h) k))
  have h3 := (IsModif.symm (θ := pentVar₂Mirror X' Y' Z' W') (θ' := pentVar₂Mirror X Y Z W)
    (pentVar₂Mirror_isModif_weak f g h k)).whiskerLeft (assocInvNat f g (h ⊗ₘ k))
  unfold pentShiftLeft
  refine IsModif.trans h1 (IsModif.bicategoricalIsoComp h2 ?_ (IsModif.bicategoricalIsoComp h3 ?_ (IsModif.id _)))
  all_goals
    unfold IsModif
    simp only [compNat_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

end Pentagon

/-! ### The unit nests at `(u, U_A, U_S, U_W)` -/

section Nests

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `a•_{(f,g,U_{Z⊗W})}` through `a•_{(f,g,U_Z ⊗ U_W)}`: the naturality of the naturality cell of `a•` in the unit constraint `ι_{Z,W}` of
its last strand (the `a•` twin of et's `assocNat_unitNest_last`). -/
theorem assocInvNat_unitNest_last {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') (Z W : B) :
    assocInvNat f g (𝟙 (Z ⊗ W)) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (tensorIdRight g Z W))).symm (assocInv X' Y' (Z ⊗ W)) ≪≫
        assocInvNat f g (𝟙 Z ⊗ₘ 𝟙 W) ≪≫
        whiskerLeftIso (assocInv X Y (Z ⊗ W)) (tensorIdRight (f ⊗ₘ g) Z W) := by
  have h := (assocEquiv B).inv.naturality_naturality_iso
    (Iso.prod (Iso.refl f) (Iso.prod (Iso.refl g) ((tensorFun B).mapId (Z, W))) :
      (f ×ₘ (g ×ₘ (𝟙 Z ⊗ₘ 𝟙 W))) ≅ (f ×ₘ (g ×ₘ 𝟙 (Z ⊗ W))))
  refine h.trans ?_
  rw [← assocSource_map₂Iso_mapId_last]
  rfl

/-- The nested unit constraint `U_A ⊗ (U_S ⊗ U_W) ≅ U_{A⊗(S⊗W)}` tensored with `u` on the left, split into its two layers. -/
theorem map₂Iso_refl_unitLeftNest {X X' : B} (u : X ⟶ X') (A S W : B) :
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl u) (unitLeftNest A S W)) =
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl u) (tensorIdRight (𝟙 A) S W)) ≪≫ tensorIdRight u A (S ⊗ W) := by
  ext
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, unitLeftNest, tensorIdRight,
    ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) rfl

/-- The nested unit constraint `(U_A ⊗ U_S) ⊗ U_W ≅ U_{(A⊗S)⊗W}` tensored with `u` on the left, split into its two layers. -/
theorem map₂Iso_refl_unitRightNest {X X' : B} (u : X ⟶ X') (A S W : B) :
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl u) (unitRightNest A S W)) =
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl u) (tensorIdLeft A S (𝟙 W))) ≪≫ tensorIdRight u (A ⊗ S) W := by
  ext
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, unitRightNest, tensorIdRight,
    ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) rfl

/-- The source letter `U ⊗ a•_{(U_A,U_S,U_W)}` of the raw square, with the nested unit constraints tensored with `u` in front and behind,
is the interchange `blockInterchange u a•_{A,S,W}` inverted (the `a•` mirror of et's `pentSrc₁Iso_eq`: `assocInvNat_id_id_id_conj`,
`prodSq_whiskerRight_snd`, `prodSq_whiskerLeft_snd`, `postNat_whiskerRight/Left`). -/
theorem whiskerNatLeft_assocInvNat_id_conj {X X' : B} (u : X ⟶ X') (A S W : B) :
    (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl u) (unitLeftNest A S W))).symm (𝟙 X' ⊗ₘ assocInv A S W) ≪≫
        whiskerNatLeft u (assocInvNat (𝟙 A) (𝟙 S) (𝟙 W))) ≪≫
      whiskerLeftIso (𝟙 X ⊗ₘ assocInv A S W) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl u) (unitRightNest A S W))) =
    (blockInterchange u (assocInv A S W)).symm := by
  rw [map₂Iso_symm', prodIso_symm, Iso.refl_symm]
  rw [blockInterchange_symm_eq_interchanger_weak, whiskerNatLeft_eq_postNat, postNat_whiskerRight, postNat_whiskerLeft,
    prodSq_whiskerRight_snd, prodSq_whiskerLeft_snd, assocInvNat_id_id_id_conj]
  ext
  simp only [postNat_hom, interchanger, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom, Category.comp_id]

/-- The kit's strand lift of `assocNatFirst u A S` is the raw square `whiskerNatRight (assocNat u U_A U_S) U_W` with the unit constraint
`tensorIdRight u A S ⊗ U_W` behind it (rj's `rightStrandLift_eq_whiskerNatRight`, `assocNat_eq_assocNatFirst`). -/
theorem rightStrandLift_assocNatFirst_eq {X X' : B} (u : X ⟶ X') (A S W : B) :
    rightStrandLift (assocNatFirst u A S) W =
      whiskerNatRight (assocNat u (𝟙 A) (𝟙 S)) (𝟙 W) ≪≫
        whiskerLeftIso (assoc X A S ⊗ₘ 𝟙 W) ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight u A S) (Iso.refl (𝟙 W)))) := by
  rw [rightStrandLift_eq_whiskerNatRight, assocNat_eq_assocNatFirst, whiskerNatRight_eq_postNat, whiskerNatRight_eq_postNat,
    postNat_whiskerLeft]
  congr 1
  ext <;> simp

end Nests

/-! ### The modification along the block, in the kit's letters -/

section Main

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {Bx Bx' : B} (u : Bx ⟶ Bx')

/-- **`pentShiftLeft` is a modification along the block** (the axiom behind rj's `pentShiftLeft_cube`): from the kit's passes of its
two source letters, `blockInterchange u a•_{A,S,W}` and `k6Gen u (A⊗S) W` inverted, to the kit's passes of its three target letters,
`k6Gen u A (S⊗W)` and `k6Gen (u ⊗ U_A) S W` inverted and `assocNatFirst u A S` lifted into `(−) ⊗ U_W`. `pentShiftLeft_isModif_raw` at
`(u, U_A, U_S, U_W)` with the unit nests of `⊗` absorbed into the kit's letters. -/
theorem pentShiftLeft_isModif_weak (A S W : B) :
    IsModif (compNat (blockInterchange u (assocInv A S W)).symm (k6Gen u (A ⊗ S) W).symm)
      (compNat (k6Gen u A (S ⊗ W)).symm (compNat (k6Gen (u ⊗ₘ 𝟙 A) S W).symm (rightStrandLift (assocNatFirst u A S) W)))
      (pentShiftLeft Bx' A S W).hom (pentShiftLeft Bx A S W).hom := by
  -- the raw letters at `(u, U_A, U_S, U_W)` are the kit's letters conjugated by the unit nests of `⊗` (in front: `ψ₀ : u ⊗ (U_A ⊗ (U_S ⊗ U_W))
  -- ≅ u ⊗ U_{A⊗(S⊗W)}`; between the letters: `ψ₁ : u ⊗ ((U_A ⊗ U_S) ⊗ U_W) ≅ u ⊗ U_{(A⊗S)⊗W}`, `φx : (u ⊗ U_A) ⊗ (U_S ⊗ U_W) ≅ (u ⊗ U_A) ⊗ U_{S⊗W}`;
  -- behind: `φy : (u ⊗ (U_A ⊗ U_S)) ⊗ U_W ≅ (u ⊗ U_{A⊗S}) ⊗ U_W`)
  have hL1 : whiskerNatLeft u (assocInvNat (𝟙 A) (𝟙 S) (𝟙 W)) =
      (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl u) (unitLeftNest A S W))) (𝟙 Bx' ⊗ₘ assocInv A S W) ≪≫
        (blockInterchange u (assocInv A S W)).symm) ≪≫
        whiskerLeftIso (𝟙 Bx ⊗ₘ assocInv A S W)
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl u) (unitRightNest A S W))).symm := by
    rw [← whiskerNatLeft_assocInvNat_id_conj u A S W]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, hom_inv_whiskerRight_assoc,
      whiskerLeft_hom_inv, Category.comp_id]
  have hL2 : assocInvNat u (𝟙 A ⊗ₘ 𝟙 S) (𝟙 W) =
      (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl u) (unitRightNest A S W))) (assocInv Bx' (A ⊗ S) W) ≪≫
        (k6Gen u (A ⊗ S) W).symm) ≪≫
        whiskerLeftIso (assocInv Bx (A ⊗ S) W)
          ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight u A S) (Iso.refl (𝟙 W)))).symm := by
    have e := congrArg Iso.hom ((assocInvNat_unitNest_mid u A S W).symm.trans (assocInvNat_eq_k6Gen_symm u (A ⊗ S) W))
    rw [map₂Iso_refl_unitRightNest]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight] at e ⊢
    rw [← reassoc_of% e]
    simp only [hom_inv_whiskerRight_assoc,
      
      whiskerLeft_hom_inv, Category.comp_id]
  have hM1 : assocInvNat u (𝟙 A) (𝟙 S ⊗ₘ 𝟙 W) =
      (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl u) (unitLeftNest A S W))) (assocInv Bx' A (S ⊗ W)) ≪≫
        (k6Gen u A (S ⊗ W)).symm) ≪≫
        whiskerLeftIso (assocInv Bx A (S ⊗ W)) (tensorIdRight (u ⊗ₘ 𝟙 A) S W).symm := by
    have e := congrArg Iso.hom ((assocInvNat_unitNest_last u (𝟙 A) S W).symm.trans (assocInvNat_eq_k6Gen_symm u A (S ⊗ W)))
    rw [map₂Iso_refl_unitLeftNest]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight] at e ⊢
    rw [← reassoc_of% e]
    simp only [hom_inv_whiskerRight_assoc,
      
      whiskerLeft_hom_inv, Category.comp_id]
  have hM2 := assocInvNat_eq_k6Gen_symm (u ⊗ₘ 𝟙 A) S W
  have hM3 : whiskerNatRight (assocNat u (𝟙 A) (𝟙 S)) (𝟙 W) =
      rightStrandLift (assocNatFirst u A S) W ≪≫
        whiskerLeftIso (assoc Bx A S ⊗ₘ 𝟙 W) ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight u A S) (Iso.refl (𝟙 W)))).symm := by
    rw [rightStrandLift_assocNatFirst_eq]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc, 
      
      whiskerLeft_hom_inv, Category.comp_id]
  -- the source square: the two conjugations at the middle `ψ₁` cancel
  have hSRC : (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl u) (unitLeftNest A S W))).symm
        ((𝟙 Bx' ⊗ₘ assocInv A S W) ≫ assocInv Bx' (A ⊗ S) W) ≪≫
        compNat (whiskerNatLeft u (assocInvNat (𝟙 A) (𝟙 S) (𝟙 W))) (assocInvNat u (𝟙 A ⊗ₘ 𝟙 S) (𝟙 W))) ≪≫
      whiskerLeftIso ((𝟙 Bx ⊗ₘ assocInv A S W) ≫ assocInv Bx (A ⊗ S) W)
        ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight u A S) (Iso.refl (𝟙 W)))) =
      compNat (blockInterchange u (assocInv A S W)).symm (k6Gen u (A ⊗ S) W).symm := by
    rw [hL1, hL2, compNat_conj_middle]
    have c : whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl u) (unitRightNest A S W))).symm (assocInv Bx' (A ⊗ S) W) ≪≫
        ((whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl u) (unitRightNest A S W))) (assocInv Bx' (A ⊗ S) W) ≪≫
          (k6Gen u (A ⊗ S) W).symm) ≪≫
          whiskerLeftIso (assocInv Bx (A ⊗ S) W)
            ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight u A S) (Iso.refl (𝟙 W)))).symm) =
        (k6Gen u (A ⊗ S) W).symm ≪≫
          whiskerLeftIso (assocInv Bx (A ⊗ S) W)
            ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight u A S) (Iso.refl (𝟙 W)))).symm := by
      ext
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, 
      inv_hom_whiskerRight_assoc, 
      ]
    rw [c, ← compNat_whiskerRight, ← compNat_whiskerLeft]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, 
      inv_hom_whiskerRight_assoc, 
      whiskerLeft_inv_hom, Category.comp_id]
  -- the target square: the conjugations at the middles `φx` cancel
  have hTGT : (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl u) (unitLeftNest A S W))).symm
        (assocInv Bx' A (S ⊗ W) ≫ assocInv (Bx' ⊗ A) S W ≫ (assoc Bx' A S ⊗ₘ 𝟙 W)) ≪≫
        compNat (assocInvNat u (𝟙 A) (𝟙 S ⊗ₘ 𝟙 W))
          (compNat (assocInvNat (u ⊗ₘ 𝟙 A) (𝟙 S) (𝟙 W)) (whiskerNatRight (assocNat u (𝟙 A) (𝟙 S)) (𝟙 W)))) ≪≫
      whiskerLeftIso (assocInv Bx A (S ⊗ W) ≫ assocInv (Bx ⊗ A) S W ≫ (assoc Bx A S ⊗ₘ 𝟙 W))
        ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight u A S) (Iso.refl (𝟙 W)))) =
      compNat (k6Gen u A (S ⊗ W)).symm (compNat (k6Gen (u ⊗ₘ 𝟙 A) S W).symm (rightStrandLift (assocNatFirst u A S) W)) := by
    rw [hM1, hM2, hM3, compNat_conj_middle, ← compNat_whiskerRight, ← compNat_whiskerRight]
    have c : whiskerRightIso (tensorIdRight (u ⊗ₘ 𝟙 A) S W).symm (assocInv (Bx' ⊗ A) S W ≫ (assoc Bx' A S ⊗ₘ 𝟙 W)) ≪≫
        (whiskerRightIso (tensorIdRight (u ⊗ₘ 𝟙 A) S W) (assocInv (Bx' ⊗ A) S W ≫ (assoc Bx' A S ⊗ₘ 𝟙 W)) ≪≫
          compNat (k6Gen (u ⊗ₘ 𝟙 A) S W).symm
            (rightStrandLift (assocNatFirst u A S) W ≪≫
              whiskerLeftIso (assoc Bx A S ⊗ₘ 𝟙 W)
                ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight u A S) (Iso.refl (𝟙 W)))).symm)) =
        compNat (k6Gen (u ⊗ₘ 𝟙 A) S W).symm
          (rightStrandLift (assocNatFirst u A S) W ≪≫
            whiskerLeftIso (assoc Bx A S ⊗ₘ 𝟙 W)
              ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight u A S) (Iso.refl (𝟙 W)))).symm) := by
      ext
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, 
      inv_hom_whiskerRight_assoc, 
      ]
    rw [c, ← compNat_whiskerLeft, ← compNat_whiskerLeft]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, 
      inv_hom_whiskerRight_assoc, 
      whiskerLeft_inv_hom, Category.comp_id]
  have H := ((pentShiftLeft_isModif_raw u (𝟙 A) (𝟙 S) (𝟙 W)).preWhisker
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl u) (unitLeftNest A S W))).symm).postWhisker
    ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight u A S) (Iso.refl (𝟙 W))))
  rw [← hSRC, ← hTGT]
  exact H

end Main

end Cattrace.MonoidalBicategory
