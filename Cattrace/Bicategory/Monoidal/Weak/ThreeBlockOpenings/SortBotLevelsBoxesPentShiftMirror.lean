import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesLiftCubesMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesBridgesMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesPentShift

/-!
# MIRROR — The Boxes identity (H-C), part 5c: the `pentShiftRight` cell is a modification along the block

DAG node `lem_three_block_openings_sort_bot_upper_levels_boxes` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of cb's
`SortBotLevelsBoxesPentShift` (dd05f158), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; `pentShiftLeft ↦ pentShiftRight` (ShadowThreeBlockRebracket), the pentagon facts for the mirrored pentagon).
The Lean text is authoritative; the paragraph below is cb's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). PREPARED 2026-11-14 for the batch after G1's green.

DAG node `lem_three_block_openings_sort_bot_levels_boxes` (G2 hand cb, for hand rj's `pentShiftRight_cube`). `pentShiftRight X A S W :
(U_X ⊗ a_{A,S,W}) ⊙ a_{X,A⊗S,W} ≅ a_{X,A,S⊗W} ⊙ a_{X⊗A,S,W} ⊙ (a_{X,A,S} ⊗ U_W)` (ShadowThreeBlockRebracketUpper: the mirrored
pentagon `pentVar₂` with its last edge inverted by the counit of `a`) is natural in the block `X` along `u : Bx ⟶ Bx'`, with the
kit's passes as the squares: `pentShiftRight_isModif_weak`, the modification axiom from `compNat (blockInterchange u a)⁻¹ (k16Gen u (A⊗S) W)⁻¹`
to `compNat (k16Gen u A (S⊗W))⁻¹ (compNat (k16Gen (u ⊗ U_A) S W)⁻¹ (leftStrandLift (assocInvNatLast u A S) W))` (rj's statement; rj derives
`pentShiftRight_cube` from it).

Two steps. (1) `pentShiftRight_isModif_raw`: the axiom at any 1-cell `(f, g, h, k)`, between the pastings of the raw squares `whiskerNatRight`,
`assocNat`, `whiskerNatLeft (assocInvNat …)` — letter by letter of the definition (`IsModif.leftUnitor_inv`, `assocUnit_isModif`,
`pentVar₂_isModif_weak`, the `≪⊗≫` glue by `IsModif.bicategoricalIsoComp`); the weak twins `pentagonator_isModif`,
`pentVar₂_isModif_weak` of `SlotUnitForms.Modif`'s `section Pentagon` are here (same proofs; the sylleptic `pentRev_isModif'` of
`Weak.CyclicShiftMirrorBraidNaturality` is bound too strongly). (2) At `(u, U_A, U_S, U_W)` the raw squares are the kit's letters conjugated
by the unit constraints of `⊗` at the internal 1-cells, which cancel pairwise (`compNat_conj_middle`): `assocNat_id_id_id_conj`
(et) for `U_A ⊗ a_{(U,U,U)}` against `blockInterchange u a`, `assocInvNat_unitNest_mid` (et) and the new `assocNat_unitNest_first` for the
nests `U_A ⊗ U_S`, `U_S ⊗ U_W` inside `a`'s letters, rj's Bridges `assocNat_eq_k16Gen_symm`, `assocInvNat_eq_assocInvNatLast`,
`leftStrandLift_eq_whiskerNatLeft` for the kit's cells.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

/-! ### The pentagon twins of `SlotUnitForms.Modif` under the weak class -/

section Pentagon

open BraidedMonoidalBicategory (whiskerLeftEquivCounit_isModif whiskerRightEquivCounit_isModif)

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

-- the mirror of `pentRev_isModif_weak` is the library's `pentagonator_isModif`: cited, not re-stated.

/-- Mirror of `pentVar₂Mirror_isModif_weak` (`SortBotLevelsBoxesPentShift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The mirrored pentagon `pentVar₂ : a_{X⊗Y,Z,W} ⊙ (a_{X,Y,Z} ⊗ U_W) ≅ a_{X,Y,Z⊗W} ⊙ (U_X ⊗ a_{Y,Z,W}) ⊙ a_{X,Y⊗Z,W}`
is a modification: at `(f, g, h, k)` its instances satisfy the axiom from `compNat (assocNat (f ⊗ₘ g) h k)
(whiskerNatLeft (assocInvNat f g h) k)` to `compNat (assocInvNat f g (h ⊗ₘ k)) (compNat (whiskerNatRight f (assocNat g h k))
(assocNat f (g ⊗ₘ h) k))` (`IsModif.varSrcFirst` and `IsModif.varTgtLast` of `pentagonator_isModif`; the weak twin of
`Modif.pentVar₂Mirror_isModif`). -/
theorem pentVar₂_isModif_weak {X X' Y Y' Z Z' W W' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W ⟶ W') :
    IsModif (compNat (assocNat k h (g ⊗ₘ f)) (whiskerNatLeft k (assocInvNat h g f))) (compNat (assocInvNat (k ⊗ₘ h) g f) (compNat (whiskerNatRight (assocNat k h g) f) (assocNat k (h ⊗ₘ g) f))) (pentVar₂ W' Z' Y' X').hom (pentVar₂ W Z Y X).hom := by
  have hv :=
      IsModif.varSrcFirst (ε := (assocCounit (W ⊗ Z) Y X)) (ε₁ := (assocCounit (W' ⊗ Z') Y' X')) (θ := (pentagonator W Z Y X).symm) (θ₁ := (pentagonator W' Z' Y' X').symm) (IsModif.symm (θ := (assocCounit (W' ⊗ Z') Y' X').symm) (θ' := (assocCounit (W ⊗ Z) Y X).symm) (assocCounit_isModif (k ⊗ₘ h) g f).symm) (IsModif.symm (θ := pentagonator W' Z' Y' X') (θ' := pentagonator W Z Y X) (pentagonator_isModif k h g f))
  simp only [pentSrcNat] at hv
  have hw : IsModif (assocNat k h (g ⊗ₘ f)) (compNat (compNat (assocInvNat (k ⊗ₘ h) g f) (compNat (whiskerNatRight (assocNat k h g) f) (assocNat k (h ⊗ₘ g) f))) (whiskerNatLeft k (assocNat h g f))) (varSrcFirst (assocCounit (W' ⊗ Z') Y' X') (pentagonator W' Z' Y' X').symm ≪⊗≫ Iso.refl ((assocInv (W' ⊗ Z') Y' X' ≫ (assoc W' Z' Y' ⊗ₘ 𝟙 X') ≫ assoc W' (Z' ⊗ Y') X') ≫ (𝟙 W' ⊗ₘ assoc Z' Y' X'))).hom (varSrcFirst (assocCounit (W ⊗ Z) Y X) (pentagonator W Z Y X).symm ≪⊗≫ Iso.refl ((assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X) ≫ (𝟙 W ⊗ₘ assoc Z Y X))).hom := by
    refine IsModif.bicategoricalIsoComp hv ?_ (IsModif.id _)
    unfold IsModif
    simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, BicategoricalCoherence.assoc'_iso, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory
  have eU : ∀ (V : B) (Z Y X : B), whiskerLeftEquivUnit V (assocUnit Z Y X) = (whiskerLeftEquivCounit V (assocUnit Z Y X).symm).symm := by
    intro V Z Y X
    ext
    simp only [whiskerLeftEquivUnit, whiskerLeftEquivCounit, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
      PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  unfold pentVar₂
  rw [eU, eU]
  exact IsModif.varTgtLast (η := (whiskerLeftEquivCounit W (assocUnit Z Y X).symm).symm) (η₁ := (whiskerLeftEquivCounit W' (assocUnit Z' Y' X').symm).symm) (IsModif.symm (θ := whiskerLeftEquivCounit W' (assocUnit Z' Y' X').symm) (θ' := whiskerLeftEquivCounit W (assocUnit Z Y X).symm) (whiskerLeftEquivCounit_isModif (assocUnit_isModif h g f).symm k)) hw

/-- Mirror of `pentShiftLeft_isModif_raw` (`SortBotLevelsBoxesPentShift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **`pentShiftRight` is a modification** at any 1-cell `(f, g, h, k)`: from the pasting of the raw squares of its source letters
`U ⊗ a_{−,−,−}`, `a_{−,−⊗−,−}` to that of its target letters `a_{−,−,−⊗−}`, `a_{−⊗−,−,−}`, `a_{−,−,−} ⊗ U`. Letter by letter of
the definition: the unitor, the counit `ε_a` at `(X, Y, Z ⊗ W)` inverted (`assocUnit_isModif`), the mirrored pentagon
(`pentVar₂_isModif_weak`), the `≪⊗≫` glue (`IsModif.bicategoricalIsoComp`). -/
theorem pentShiftRight_isModif_raw {X X' Y Y' Z Z' W W' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W ⟶ W') :
    IsModif (compNat (whiskerNatRight (assocNat k h g) f) (assocNat k (h ⊗ₘ g) f)) (compNat (assocNat (k ⊗ₘ h) g f) (compNat (assocNat k h (g ⊗ₘ f)) (whiskerNatLeft k (assocInvNat h g f)))) (pentShiftRight W' Z' Y' X').hom (pentShiftRight W Z Y X).hom := by
  have h1 := IsModif.leftUnitor_inv (compNat (whiskerNatRight (assocNat k h g) f) (assocNat k (h ⊗ₘ g) f))
  have h2 :=
      (IsModif.symm (θ := (assocUnit (W' ⊗ Z') Y' X').symm) (θ' := (assocUnit (W ⊗ Z) Y X).symm) (assocUnit_isModif (k ⊗ₘ h) g f).symm).whiskerRight (compNat (whiskerNatRight (assocNat k h g) f) (assocNat k (h ⊗ₘ g) f))
  have h3 :=
      (IsModif.symm (θ := pentVar₂ W' Z' Y' X') (θ' := pentVar₂ W Z Y X) (pentVar₂_isModif_weak f g h k)).whiskerLeft (assocNat (k ⊗ₘ h) g f)
  unfold pentShiftRight
  refine IsModif.trans h1 (IsModif.bicategoricalIsoComp h2 ?_ (IsModif.bicategoricalIsoComp h3 ?_ (IsModif.id _)))
  all_goals
    unfold IsModif
    simp only [compNat_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

end Pentagon

/-! ### The unit nests at `(u, U_A, U_S, U_W)` -/

section Nests

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Mirror of `assocInvNat_unitNest_last` (`SortBotLevelsBoxesPentShift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `a_{(f,g,U_{Z⊗W})}` through `a_{(f,g,U_Z ⊗ U_W)}`: the naturality of the naturality cell of `a` in the unit constraint `ι_{Z,W}` of
its last strand (the `a` twin of et's `assocNatMirror_unitNest_last`). -/
theorem assocNat_unitNest_first {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') (Z W : B) :
    assocNat (𝟙 (W ⊗ Z)) g f =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft W Z g) (Iso.refl f))).symm (assoc (W ⊗ Z) Y' X') ≪≫ assocNat (𝟙 W ⊗ₘ 𝟙 Z) g f ≪≫ whiskerLeftIso (assoc (W ⊗ Z) Y X) (tensorIdLeft W Z (g ⊗ₘ f)) := by
  have h :=
      (assocEquiv B).hom.naturality_naturality_iso (Iso.prod ((tensorFun B).mapId (W, Z)) (Iso.prod (Iso.refl g) (Iso.refl f)) : ((𝟙 W ⊗ₘ 𝟙 Z) ×ₘ (g ×ₘ f)) ≅ (𝟙 (W ⊗ Z) ×ₘ (g ×ₘ f)))
  refine h.trans ?_
  rw [← assocSourceMirror_map₂Iso_mapId_last]
  rfl

/-- Mirror of `map₂Iso_refl_unitLeftNest` (`SortBotLevelsBoxesPentShift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The nested unit constraint `U_A ⊗ (U_S ⊗ U_W) ≅ U_{A⊗(S⊗W)}` tensored with `u` on the left, split into its two layers. -/
theorem map₂Iso_unitRightNest_refl_mirror {X X' : B} (u : X ⟶ X') (A S W : B) :
    (tensorFun B).map₂Iso (Iso.prod (unitRightNest W S A) (Iso.refl u)) =
      (tensorFun B).map₂Iso (Iso.prod (tensorIdLeft W S (𝟙 A)) (Iso.refl u)) ≪≫ tensorIdLeft (W ⊗ S) A u := by
  ext
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, unitRightNest, tensorIdLeft, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext rfl (by simp)

/-- Mirror of `map₂Iso_refl_unitRightNest` (`SortBotLevelsBoxesPentShift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The nested unit constraint `(U_A ⊗ U_S) ⊗ U_W ≅ U_{(A⊗S)⊗W}` tensored with `u` on the left, split into its two layers. -/
theorem map₂Iso_unitLeftNest_refl_mirror {X X' : B} (u : X ⟶ X') (A S W : B) :
    (tensorFun B).map₂Iso (Iso.prod (unitLeftNest W S A) (Iso.refl u)) =
      (tensorFun B).map₂Iso (Iso.prod (tensorIdRight (𝟙 W) S A) (Iso.refl u)) ≪≫ tensorIdLeft W (S ⊗ A) u := by
  ext
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, unitLeftNest, tensorIdLeft, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext rfl (by simp)

/-- Mirror of `whiskerNatLeft_assocInvNat_id_conj` (`SortBotLevelsBoxesPentShift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The source letter `U ⊗ a_{(U_A,U_S,U_W)}` of the raw square, with the nested unit constraints tensored with `u` in front and behind,
is the interchange `blockInterchange u a_{A,S,W}` inverted (the `a` mirror of et's `pentSrc₁IsoMirror_eq`: `assocNat_id_id_id_conj`,
`prodSq_whiskerRight_fst`, `prodSq_whiskerLeft_fst`, `postNat_whiskerRight/Left`). -/
theorem whiskerNatRight_assocNat_id_conj_nest {X X' : B} (u : X ⟶ X') (A S W : B) :
    (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (unitRightNest W S A) (Iso.refl u))).symm (assoc W S A ⊗ₘ 𝟙 X') ≪≫ whiskerNatRight (assocNat (𝟙 W) (𝟙 S) (𝟙 A)) u) ≪≫ whiskerLeftIso (assoc W S A ⊗ₘ 𝟙 X) ((tensorFun B).map₂Iso (Iso.prod (unitLeftNest W S A) (Iso.refl u))) =
      (blockInterchange (assoc W S A) u) := by
  rw [map₂Iso_symm', prodIsoMirror_symm, Iso.refl_symm]
  rw [blockInterchange_eq_interchanger_symm_weak, whiskerNatRight_eq_postNat, postNat_whiskerRight, postNat_whiskerLeft, prodSq_whiskerRight_fst, prodSq_whiskerLeft_fst, assocNat_id_id_id_conj]
  ext
  simp only [postNat_hom, interchanger, Iso.trans_hom, Iso.symm_hom, Iso.prod_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom, Category.comp_id, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv]

/-- Mirror of `rightStrandLift_assocNatFirst_eq` (`SortBotLevelsBoxesPentShift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The kit's strand lift of `assocInvNatLast u A S` is the raw square `whiskerNatLeft (assocInvNat u U_A U_S) U_W` with the unit constraint
`tensorIdLeft u A S ⊗ U_W` behind it (rj's `leftStrandLift_eq_whiskerNatLeft`, `assocInvNat_eq_assocInvNatLast`). -/
theorem leftStrandLift_assocInvNatLast_eq {X X' : B} (u : X ⟶ X') (A S W : B) :
    leftStrandLift (assocInvNatLast S A u) W =
      whiskerNatLeft (𝟙 W) (assocInvNat (𝟙 S) (𝟙 A) u) ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ assocInv S A X) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (tensorIdLeft S A u))) := by
  rw [leftStrandLift_eq_whiskerNatLeft, assocInvNat_eq_assocInvNatLast, whiskerNatLeft_eq_postNat, whiskerNatLeft_eq_postNat, postNat_whiskerLeft]
  congr 1
  ext <;> simp

end Nests

/-! ### The modification along the block, in the kit's letters -/

section Main

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {Bx Bx' : B} (u : Bx ⟶ Bx')

/-- Mirror of `pentShiftLeft_isModif_weak` (`SortBotLevelsBoxesPentShift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **`pentShiftRight` is a modification along the block** (the axiom behind rj's `pentShiftRight_cube`): from the kit's passes of its
two source letters, `blockInterchange u a_{A,S,W}` and `k16Gen u (A⊗S) W` inverted, to the kit's passes of its three target letters,
`k16Gen u A (S⊗W)` and `k16Gen (u ⊗ U_A) S W` inverted and `assocInvNatLast u A S` lifted into `(−) ⊗ U_W`. `pentShiftRight_isModif_raw` at
`(u, U_A, U_S, U_W)` with the unit nests of `⊗` absorbed into the kit's letters. -/
theorem pentShiftRight_isModif_weak (A S W : B) :
    IsModif (compNat (blockInterchange (assoc W S A) u) (k16Gen W (S ⊗ A) u).symm) (compNat (k16Gen (W ⊗ S) A u).symm (compNat (k16Gen W S (𝟙 A ⊗ₘ u)).symm (leftStrandLift (assocInvNatLast S A u) W))) (pentShiftRight W S A Bx').hom (pentShiftRight W S A Bx).hom := by
  -- the raw letters at `(u, U_A, U_S, U_W)` are the kit's letters conjugated by the unit nests of `⊗` (in front: `ψ₀ : u ⊗ (U_A ⊗ (U_S ⊗ U_W))
  -- ≅ u ⊗ U_{A⊗(S⊗W)}`; between the letters: `ψ₁ : u ⊗ ((U_A ⊗ U_S) ⊗ U_W) ≅ u ⊗ U_{(A⊗S)⊗W}`, `φx : (u ⊗ U_A) ⊗ (U_S ⊗ U_W) ≅ (u ⊗ U_A) ⊗ U_{S⊗W}`;
  -- behind: `φy : (u ⊗ (U_A ⊗ U_S)) ⊗ U_W ≅ (u ⊗ U_{A⊗S}) ⊗ U_W`)
  have hL1 : whiskerNatRight (assocNat (𝟙 W) (𝟙 S) (𝟙 A)) u = (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (unitRightNest W S A) (Iso.refl u))) (assoc W S A ⊗ₘ 𝟙 Bx') ≪≫ (blockInterchange (assoc W S A) u)) ≪≫ whiskerLeftIso (assoc W S A ⊗ₘ 𝟙 Bx) ((tensorFun B).map₂Iso (Iso.prod (unitLeftNest W S A) (Iso.refl u))).symm := by
    rw [← whiskerNatRight_assocNat_id_conj_nest u A S W]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Category.comp_id]
  have hL2 : assocNat (𝟙 W) (𝟙 S ⊗ₘ 𝟙 A) u = (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (unitLeftNest W S A) (Iso.refl u))) (assoc W (S ⊗ A) Bx') ≪≫ (k16Gen W (S ⊗ A) u).symm) ≪≫ whiskerLeftIso (assoc W (S ⊗ A) Bx) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (tensorIdLeft S A u))).symm := by
    have e := congrArg Iso.hom ((assocInvNatMirror_unitNest_mid u A S W).symm.trans (assocNat_eq_k16Gen_symm u (S ⊗ A) W))
    rw [map₂Iso_unitLeftNest_refl_mirror]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight] at e ⊢
    rw [← reassoc_of% e]
    simp only [hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Category.comp_id]
  have hM1 : assocNat (𝟙 W ⊗ₘ 𝟙 S) (𝟙 A) u = (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (unitRightNest W S A) (Iso.refl u))) (assoc (W ⊗ S) A Bx') ≪≫ (k16Gen (W ⊗ S) A u).symm) ≪≫ whiskerLeftIso (assoc (W ⊗ S) A Bx) (tensorIdLeft W S (𝟙 A ⊗ₘ u)).symm := by
    have e := congrArg Iso.hom ((assocNat_unitNest_first u (𝟙 A) S W).symm.trans (assocNat_eq_k16Gen_symm u A (W ⊗ S)))
    rw [map₂Iso_unitRightNest_refl_mirror]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight] at e ⊢
    rw [← reassoc_of% e]
    simp only [hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Category.comp_id]
  have hM2 := assocNat_eq_k16Gen_symm (𝟙 A ⊗ₘ u) S W
  have hM3 : whiskerNatLeft (𝟙 W) (assocInvNat (𝟙 S) (𝟙 A) u) = leftStrandLift (assocInvNatLast S A u) W ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ assocInv S A Bx) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (tensorIdLeft S A u))).symm := by
    rw [leftStrandLift_assocInvNatLast_eq]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc, whiskerLeft_hom_inv, Category.comp_id]
  -- the source square: the two conjugations at the middle `ψ₁` cancel
  have hSRC : (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (unitRightNest W S A) (Iso.refl u))).symm ((assoc W S A ⊗ₘ 𝟙 Bx') ≫ assoc W (S ⊗ A) Bx') ≪≫ compNat (whiskerNatRight (assocNat (𝟙 W) (𝟙 S) (𝟙 A)) u) (assocNat (𝟙 W) (𝟙 S ⊗ₘ 𝟙 A) u)) ≪≫ whiskerLeftIso ((assoc W S A ⊗ₘ 𝟙 Bx) ≫ assoc W (S ⊗ A) Bx) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (tensorIdLeft S A u))) = compNat (blockInterchange (assoc W S A) u) (k16Gen W (S ⊗ A) u).symm := by
    rw [hL1, hL2, compNat_conj_middle]
    have c : whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (unitLeftNest W S A) (Iso.refl u))).symm (assoc W (S ⊗ A) Bx') ≪≫ ((whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (unitLeftNest W S A) (Iso.refl u))) (assoc W (S ⊗ A) Bx') ≪≫ (k16Gen W (S ⊗ A) u).symm) ≪≫ whiskerLeftIso (assoc W (S ⊗ A) Bx) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (tensorIdLeft S A u))).symm) = (k16Gen W (S ⊗ A) u).symm ≪≫ whiskerLeftIso (assoc W (S ⊗ A) Bx) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (tensorIdLeft S A u))).symm := by
      ext
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, inv_hom_whiskerRight_assoc]
    rw [c, ← compNat_whiskerRight, ← compNat_whiskerLeft]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom, Category.comp_id]
  -- the target square: the conjugations at the middles `φx` cancel
  have hTGT : (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (unitRightNest W S A) (Iso.refl u))).symm (assoc (W ⊗ S) A Bx' ≫ assoc W S (A ⊗ Bx') ≫ (𝟙 W ⊗ₘ assocInv S A Bx')) ≪≫ compNat (assocNat (𝟙 W ⊗ₘ 𝟙 S) (𝟙 A) u) (compNat (assocNat (𝟙 W) (𝟙 S) (𝟙 A ⊗ₘ u)) (whiskerNatLeft (𝟙 W) (assocInvNat (𝟙 S) (𝟙 A) u)))) ≪≫ whiskerLeftIso (assoc (W ⊗ S) A Bx ≫ assoc W S (A ⊗ Bx) ≫ (𝟙 W ⊗ₘ assocInv S A Bx)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (tensorIdLeft S A u))) = compNat (k16Gen (W ⊗ S) A u).symm (compNat (k16Gen W S (𝟙 A ⊗ₘ u)).symm (leftStrandLift (assocInvNatLast S A u) W)) := by
    rw [hM1, hM2, hM3, compNat_conj_middle, ← compNat_whiskerRight, ← compNat_whiskerRight]
    have c : whiskerRightIso (tensorIdLeft W S (𝟙 A ⊗ₘ u)).symm (assoc W S (A ⊗ Bx') ≫ (𝟙 W ⊗ₘ assocInv S A Bx')) ≪≫ (whiskerRightIso (tensorIdLeft W S (𝟙 A ⊗ₘ u)) (assoc W S (A ⊗ Bx') ≫ (𝟙 W ⊗ₘ assocInv S A Bx')) ≪≫ compNat (k16Gen W S (𝟙 A ⊗ₘ u)).symm (leftStrandLift (assocInvNatLast S A u) W ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ assocInv S A Bx) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (tensorIdLeft S A u))).symm)) = compNat (k16Gen W S (𝟙 A ⊗ₘ u)).symm (leftStrandLift (assocInvNatLast S A u) W ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ assocInv S A Bx) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (tensorIdLeft S A u))).symm) := by
      ext
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, inv_hom_whiskerRight_assoc]
    rw [c, ← compNat_whiskerLeft, ← compNat_whiskerLeft]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom, Category.comp_id]
  have H :=
      ((pentShiftRight_isModif_raw u (𝟙 A) (𝟙 S) (𝟙 W)).preWhisker ((tensorFun B).map₂Iso (Iso.prod (unitRightNest W S A) (Iso.refl u))).symm).postWhisker ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (tensorIdLeft S A u)))
  rw [← hSRC, ← hTGT]
  exact H

end Main

end Cattrace.MonoidalBicategory
