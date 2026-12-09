import Cattrace.Bicategory.Monoidal.ShadowThreeBlockCasts
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Tensorator
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3
import Cattrace.Paper.ThreeBlockCyclicShiftCompatCasts

/-!
# The (O) dictionary, cell level: every cell of `kappaTop ≫ omegaTop` and `closedAssoc ≫ kappaBot ≫ omegaBot` as a cast or a Σ

DAG node `lem_shadow_three_block_openings_agree_lower` (G2 quasistrict desk with G3's UGROUP4, 2026-10-31). The lower companion of
`Cattrace.Paper.ShadowThreeBlockOpeningUpper.Dictionary` (W3's form): for each landed hand cell `c` of the two sides of the S7 goal
(`lean/.sandbox/G3/threeblock/S7_GOAL_O.md`, atoms L1–L14, R1–R13 of `S7_ATOMS.md`) either the cast rows `c_hom_eqToHom : c.hom = eqToHom
(isCast_c …).choose`, `c_inv_eqToHom` (G3's block, §2: the cells whose `isCast_c` is in `Cattrace.Bicategory.Monoidal.ShadowThreeBlockCasts`,
66 theorems, pasted verbatim from `dictionary_rows_lower.lean`, md5 3c5216d4), or the Σ identification `c_eq_sigma` / `c_hom_eq_sigma`
(`c_inv_eq_sigma` where the S7 atom is an inverse): the genuine cells `k3`, `k10`, `w10` of `ShadowRearrangement` /
`ShadowThreeBlockOpeningCells` are `trComp₂₂` of a `blockInterchange` (§3), the T3/T6/T7 instances `unitBlockMerge`, `tensorIdCompLeft`,
`compTensorRightId` at generating 1-cells are `blockInterchange`s in casts (`NecklaceSigma.Tensorator`'s C1 forms; their inverse forms and
the missing kit rows T4/T5/`blockUnitMerge` in §1). The ω-level instance rows at the S7 atoms are the companion module
`Cattrace.Paper.ShadowThreeBlockOpening.Dictionary.ThreeBlock`. The letter-level forms (`CastWord₁`: an atom IS an interchanger letter)
are the pair-swap hand's `Cattrace.Paper.ThreeBlockOpeningsLetters`, not here. Imported, not restated: the rebracket family's casts
(`isCast_rebracketPre/PostA/PostB`, `isCast_lunitInvUnitSplit`, `isCast_lunitUnitMerge`, … of `Paper.ThreeBlockCyclicShiftCompatCasts`),
G1's kit, G4's `NecklaceCasts.Tactic` (`isCast_blockInterchange_assocInv_fst/snd`), G3's `ShadowThreeBlockCasts`.
No instance, no simp attribute; strictness local to the proofs.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-! ### §1 Helpers: `− ⊗ 𝟙 W` on a rewriting of two events, inverses of cast-conjugated cells, the missing kit rows -/

section Helpers

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
open MonoidalBicategory BraidedMonoidalBicategory
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The inverse of a cell written as casts around a cell `i`: `e.hom = cast ≫ i.hom ≫ cast` gives `e.inv = cast ≫ i.inv ≫ cast`. -/
theorem castConj_inv_of_hom {C : Type u} [Category C] {x y a b : C} (e : x ≅ y) (i : a ≅ b) (p : x = a) (q : b = y)
    (h : e.hom = eqToHom p ≫ i.hom ≫ eqToHom q) : e.inv = eqToHom q.symm ≫ i.inv ≫ eqToHom p.symm := by
  have he : e = eqToIso p ≪≫ i ≪≫ eqToIso q := Iso.ext (by simpa using h)
  rw [he]; simp

namespace MonoidalBicategory

/-- The C1 form of a cell under `− ⊗ 𝟙 W`: `trComp₂₂ h W` is the tensorator casts around `h.hom ⊗ 𝟙 (𝟙 W)` (the twin of W3's
`tlComp₂₂_hom_eq_cast`). -/
theorem trComp₂₂_hom_eq_cast {Y Z Z' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V} (h : a ≫ b ≅ a' ≫ b') (W : B) :
    (trComp₂₂ h W).hom =
      eqToHom (comp_tensorHom_id a b W).symm ≫ (tensorFun B).map₂ (h.hom ×ₘ 𝟙 (𝟙 W)) ≫
        eqToHom (comp_tensorHom_id a' b' W) := by
  rw [trComp₂₂, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    (isCast_tensorRightComp a b W).eq_of (comp_tensorHom_id a b W).symm,
    (isCast_tensorRightComp a' b' W).inv.eq_of (comp_tensorHom_id a' b' W)]
  rfl

/-- T5 `compTensorLeftId` is a cast (kit: `isCast_compTensorLeftId`): its rows. -/
theorem compTensorLeftId_hom_eqToHom {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (compTensorLeftId f g h).hom = eqToHom (isCast_compTensorLeftId f g h).choose :=
  (isCast_compTensorLeftId f g h).eq_eqToHom
theorem compTensorLeftId_inv_eqToHom {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (compTensorLeftId f g h).inv = eqToHom (isCast_compTensorLeftId f g h).choose.symm :=
  (isCast_compTensorLeftId f g h).inv.eq_of _

/-- T4 `tensorIdCompRight` is a cast (kit: `isCast_tensorIdCompRight`): its rows. -/
theorem tensorIdCompRight_hom_eqToHom {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (tensorIdCompRight f g h).hom = eqToHom (isCast_tensorIdCompRight f g h).choose :=
  (isCast_tensorIdCompRight f g h).eq_eqToHom
theorem tensorIdCompRight_inv_eqToHom {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (tensorIdCompRight f g h).inv = eqToHom (isCast_tensorIdCompRight f g h).choose.symm :=
  (isCast_tensorIdCompRight f g h).inv.eq_of _

/-- T3' `blockUnitMerge` is a cast (`isCast_blockUnitMerge`, `blockUnitMerge_hom_eqToHom` of `NecklaceSigma.Tensorator`): its inverse row. -/
theorem blockUnitMerge_inv_eqToHom {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (blockUnitMerge f g).inv = eqToHom (tensorHom_eq_comp f g) :=
  (isCast_blockUnitMerge f g).inv.eq_of _

/-- T3 `unitBlockMerge f g` **is a Σ** (`unitBlockMerge_hom_eq`): the inverse form, `Σ_{f,g}⁻¹` after the cast. -/
theorem unitBlockMerge_inv_eq_sigma {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (unitBlockMerge f g).inv = eqToHom (tensorHom_eq_comp f g) ≫ (blockInterchange f g).inv := by
  have he : unitBlockMerge f g = blockInterchange f g ≪≫ eqToIso (tensorHom_eq_comp f g).symm :=
    Iso.ext (by simpa using unitBlockMerge_hom_eq f g)
  rw [he]; simp

/-- T7 `compTensorRightId f g h` **is a Σ** (`compTensorRightId_hom_eq`): the inverse form. -/
theorem compTensorRightId_inv_eq_sigma {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (compTensorRightId f g h).inv =
      eqToHom (compTensorRightId_tgt_eq f g h).symm ≫ (g ⊗ₘ 𝟙 X) ◁ (blockInterchange h f).inv ≫
        eqToHom (compTensorRightId_src_eq f g h).symm :=
  castConj_inv_of_hom (compTensorRightId f g h) (whiskerLeftIso (g ⊗ₘ 𝟙 X) (blockInterchange h f)) _ _
    (compTensorRightId_hom_eq f g h)

/-- T6 `tensorIdCompLeft f g h` **is a Σ** (`tensorIdCompLeft_hom_eq`): the inverse form. -/
theorem tensorIdCompLeft_inv_eq_sigma {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (tensorIdCompLeft f g h).inv =
      eqToHom (tensorIdCompLeft_tgt_eq f g h).symm ≫ (blockInterchange f g).inv ▷ (𝟙 X' ⊗ₘ h) ≫
        eqToHom (tensorIdCompLeft_src_eq f g h).symm :=
  castConj_inv_of_hom (tensorIdCompLeft f g h) (whiskerRightIso (blockInterchange f g) (𝟙 X' ⊗ₘ h)) _ _
    (tensorIdCompLeft_hom_eq f g h)

end MonoidalBicategory

end Helpers

/-! ### §2 G3's cast rows (UGROUP4, `dictionary_rows_lower.lean` md5 3c5216d4, pasted verbatim) -/

-- BEGIN dictionary_rows_lower (paste inside `namespace Cattrace`)
section LowerCastRows

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
open MonoidalBicategory BraidedMonoidalBicategory
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### §1 Structural cells and the T6/T7 instances (namespace `MonoidalBicategory`) -/

namespace MonoidalBicategory

section
variable (X Y Z W : B)
/-- `pentagonInvPair` (`ShadowRearrangement`) as a cast. -/
theorem pentagonInvPair_hom_eqToHom : (pentagonInvPair X Y Z W).hom = eqToHom (isCast_pentagonInvPair X Y Z W).choose := (isCast_pentagonInvPair X Y Z W).eq_eqToHom
theorem pentagonInvPair_inv_eqToHom : (pentagonInvPair X Y Z W).inv = eqToHom (isCast_pentagonInvPair X Y Z W).choose.symm := (isCast_pentagonInvPair X Y Z W).inv.eq_of _
end

section
variable {X X' Y Z W S V : B} (f : X ⟶ X')
/-- T6 at `L•_I` as a cast. -/
theorem tensorIdCompLeft_lunitInv_hom_eqToHom {Y : B} (h : unitObj B ⊗ unitObj B ⟶ Y) :
    (tensorIdCompLeft f (lunitInv (unitObj B)) h).hom = eqToHom (isCast_tensorIdCompLeft_lunitInv f h).choose :=
  (isCast_tensorIdCompLeft_lunitInv f h).eq_eqToHom
theorem tensorIdCompLeft_lunitInv_inv_eqToHom {Y : B} (h : unitObj B ⊗ unitObj B ⟶ Y) :
    (tensorIdCompLeft f (lunitInv (unitObj B)) h).inv = eqToHom (isCast_tensorIdCompLeft_lunitInv f h).choose.symm :=
  (isCast_tensorIdCompLeft_lunitInv f h).inv.eq_of _
/-- T6 at `a•` as a cast. -/
theorem tensorIdCompLeft_assocInv_hom_eqToHom (h : (Y ⊗ Z) ⊗ W ⟶ V) :
    (tensorIdCompLeft f (assocInv Y Z W) h).hom = eqToHom (isCast_tensorIdCompLeft_assocInv f h).choose :=
  (isCast_tensorIdCompLeft_assocInv f h).eq_eqToHom
theorem tensorIdCompLeft_assocInv_inv_eqToHom (h : (Y ⊗ Z) ⊗ W ⟶ V) :
    (tensorIdCompLeft f (assocInv Y Z W) h).inv = eqToHom (isCast_tensorIdCompLeft_assocInv f h).choose.symm :=
  (isCast_tensorIdCompLeft_assocInv f h).inv.eq_of _
/-- T6 at `a` as a cast. -/
theorem tensorIdCompLeft_assoc_hom_eqToHom (h : Y ⊗ (Z ⊗ W) ⟶ V) :
    (tensorIdCompLeft f (assoc Y Z W) h).hom = eqToHom (isCast_tensorIdCompLeft_assoc f h).choose :=
  (isCast_tensorIdCompLeft_assoc f h).eq_eqToHom
theorem tensorIdCompLeft_assoc_inv_eqToHom (h : Y ⊗ (Z ⊗ W) ⟶ V) :
    (tensorIdCompLeft f (assoc Y Z W) h).inv = eqToHom (isCast_tensorIdCompLeft_assoc f h).choose.symm :=
  (isCast_tensorIdCompLeft_assoc f h).inv.eq_of _
/-- T6 at `a• ⊗ U_S` as a cast. -/
theorem tensorIdCompLeft_assocInv_tensorId_hom_eqToHom (h : ((Y ⊗ Z) ⊗ W) ⊗ S ⟶ V) :
    (tensorIdCompLeft f (assocInv Y Z W ⊗ₘ 𝟙 S) h).hom = eqToHom (isCast_tensorIdCompLeft_assocInv_tensorId f h).choose :=
  (isCast_tensorIdCompLeft_assocInv_tensorId f h).eq_eqToHom
theorem tensorIdCompLeft_assocInv_tensorId_inv_eqToHom (h : ((Y ⊗ Z) ⊗ W) ⊗ S ⟶ V) :
    (tensorIdCompLeft f (assocInv Y Z W ⊗ₘ 𝟙 S) h).inv = eqToHom (isCast_tensorIdCompLeft_assocInv_tensorId f h).choose.symm :=
  (isCast_tensorIdCompLeft_assocInv_tensorId f h).inv.eq_of _
/-- T7 at `L_I` as a cast. -/
theorem compTensorRightId_lunit_hom_eqToHom {Y : B} (g : Y ⟶ unitObj B ⊗ unitObj B) :
    (compTensorRightId f g (lunit (unitObj B))).hom = eqToHom (isCast_compTensorRightId_lunit f g).choose :=
  (isCast_compTensorRightId_lunit f g).eq_eqToHom
theorem compTensorRightId_lunit_inv_eqToHom {Y : B} (g : Y ⟶ unitObj B ⊗ unitObj B) :
    (compTensorRightId f g (lunit (unitObj B))).inv = eqToHom (isCast_compTensorRightId_lunit f g).choose.symm :=
  (isCast_compTensorRightId_lunit f g).inv.eq_of _
/-- T7 at `a•` as a cast. -/
theorem compTensorRightId_assocInv_hom_eqToHom (g : V ⟶ Y ⊗ (Z ⊗ W)) :
    (compTensorRightId f g (assocInv Y Z W)).hom = eqToHom (isCast_compTensorRightId_assocInv f g).choose :=
  (isCast_compTensorRightId_assocInv f g).eq_eqToHom
theorem compTensorRightId_assocInv_inv_eqToHom (g : V ⟶ Y ⊗ (Z ⊗ W)) :
    (compTensorRightId f g (assocInv Y Z W)).inv = eqToHom (isCast_compTensorRightId_assocInv f g).choose.symm :=
  (isCast_compTensorRightId_assocInv f g).inv.eq_of _
/-- T7 at `a` as a cast. -/
theorem compTensorRightId_assoc_hom_eqToHom (g : V ⟶ (Y ⊗ Z) ⊗ W) :
    (compTensorRightId f g (assoc Y Z W)).hom = eqToHom (isCast_compTensorRightId_assoc f g).choose :=
  (isCast_compTensorRightId_assoc f g).eq_eqToHom
theorem compTensorRightId_assoc_inv_eqToHom (g : V ⟶ (Y ⊗ Z) ⊗ W) :
    (compTensorRightId f g (assoc Y Z W)).inv = eqToHom (isCast_compTensorRightId_assoc f g).choose.symm :=
  (isCast_compTensorRightId_assoc f g).inv.eq_of _
/-- T7 at `a• ⊗ U_S` as a cast. -/
theorem compTensorRightId_assocInv_tensorId_hom_eqToHom (g : V ⟶ (Y ⊗ (Z ⊗ W)) ⊗ S) :
    (compTensorRightId f g (assocInv Y Z W ⊗ₘ 𝟙 S)).hom = eqToHom (isCast_compTensorRightId_assocInv_tensorId f g).choose :=
  (isCast_compTensorRightId_assocInv_tensorId f g).eq_eqToHom
theorem compTensorRightId_assocInv_tensorId_inv_eqToHom (g : V ⟶ (Y ⊗ (Z ⊗ W)) ⊗ S) :
    (compTensorRightId f g (assocInv Y Z W ⊗ₘ 𝟙 S)).inv = eqToHom (isCast_compTensorRightId_assocInv_tensorId f g).choose.symm :=
  (isCast_compTensorRightId_assocInv_tensorId f g).inv.eq_of _
end

section
variable {X X' Y Y' W : B} (f : W ⟶ Y)
/-- The strand shifts' tensorator `(U, f), (a•, U)` as a cast. -/
theorem tensor_mapComp_assocInv_fst_hom_eqToHom :
    ((tensorFun B).mapComp (𝟙 (X' ⊗ (X ⊗ Y')) ×ₘ f) (assocInv X' X Y' ×ₘ 𝟙 Y)).hom =
      eqToHom (isCast_tensor_mapComp_assocInv_fst (X := X) (X' := X') (Y' := Y') f).choose :=
  (isCast_tensor_mapComp_assocInv_fst f).eq_eqToHom
theorem tensor_mapComp_assocInv_fst_inv_eqToHom :
    ((tensorFun B).mapComp (𝟙 (X' ⊗ (X ⊗ Y')) ×ₘ f) (assocInv X' X Y' ×ₘ 𝟙 Y)).inv =
      eqToHom (isCast_tensor_mapComp_assocInv_fst (X := X) (X' := X') (Y' := Y') f).choose.symm :=
  (isCast_tensor_mapComp_assocInv_fst f).inv.eq_of _
/-- The strand shifts' tensorator `(f, U), (U, a•)` as a cast. -/
theorem tensor_mapComp_assocInv_snd_hom_eqToHom :
    ((tensorFun B).mapComp (f ×ₘ 𝟙 (X' ⊗ (X ⊗ Y'))) (𝟙 Y ×ₘ assocInv X' X Y')).hom =
      eqToHom (isCast_tensor_mapComp_assocInv_snd (X := X) (X' := X') (Y' := Y') f).choose :=
  (isCast_tensor_mapComp_assocInv_snd f).eq_eqToHom
theorem tensor_mapComp_assocInv_snd_inv_eqToHom :
    ((tensorFun B).mapComp (f ×ₘ 𝟙 (X' ⊗ (X ⊗ Y'))) (𝟙 Y ×ₘ assocInv X' X Y')).inv =
      eqToHom (isCast_tensor_mapComp_assocInv_snd (X := X) (X' := X') (Y' := Y') f).choose.symm :=
  (isCast_tensor_mapComp_assocInv_snd f).inv.eq_of _
end

section
variable {X X' : B} (f : X ⟶ X')
/-- The naturality 2-cell of `L•` as a cast. -/
theorem lunitEquiv_inv_naturality_hom_eqToHom :
    ((lunitEquiv B).inv.naturality f).hom = eqToHom (isCast_lunitEquiv_inv_naturality f).choose :=
  (isCast_lunitEquiv_inv_naturality f).eq_eqToHom
theorem lunitEquiv_inv_naturality_inv_eqToHom :
    ((lunitEquiv B).inv.naturality f).inv = eqToHom (isCast_lunitEquiv_inv_naturality f).choose.symm :=
  (isCast_lunitEquiv_inv_naturality f).inv.eq_of _
end

end MonoidalBicategory

/-! ### §2 The cells of the openings (namespace `ShadowDatum`) -/

namespace ShadowDatum

section Shifts
variable (X X' Y Y' Z : B)
/-- The strand shift of the second strand as a cast. -/
theorem strandShiftSecond_hom_eqToHom (f : Z ⟶ Y) : (strandShiftSecond X X' Y Y' Z f).hom = eqToHom (isCast_strandShiftSecond X X' Y Y' Z f).choose := (isCast_strandShiftSecond X X' Y Y' Z f).eq_eqToHom
theorem strandShiftSecond_inv_eqToHom (f : Z ⟶ Y) : (strandShiftSecond X X' Y Y' Z f).inv = eqToHom (isCast_strandShiftSecond X X' Y Y' Z f).choose.symm := (isCast_strandShiftSecond X X' Y Y' Z f).inv.eq_of _
/-- The strand shift of the first strand as a cast. -/
theorem strandShiftFirst_hom_eqToHom (f : Z ⟶ X) : (strandShiftFirst X X' Y Y' Z f).hom = eqToHom (isCast_strandShiftFirst X X' Y Y' Z f).choose := (isCast_strandShiftFirst X X' Y Y' Z f).eq_eqToHom
theorem strandShiftFirst_inv_eqToHom (f : Z ⟶ X) : (strandShiftFirst X X' Y Y' Z f).inv = eqToHom (isCast_strandShiftFirst X X' Y Y' Z f).choose.symm := (isCast_strandShiftFirst X X' Y Y' Z f).inv.eq_of _
end Shifts

section Kappa
variable {R S : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (M : R ⟶ S) (N : S ⟶ R)
/-- (k1) as a cast. -/
theorem k1_hom_eqToHom : (k1 dR dS M N).hom = eqToHom (isCast_k1 dR dS M N).choose := (isCast_k1 dR dS M N).eq_eqToHom
theorem k1_inv_eqToHom : (k1 dR dS M N).inv = eqToHom (isCast_k1 dR dS M N).choose.symm := (isCast_k1 dR dS M N).inv.eq_of _
/-- (k2) as a cast. -/
theorem k2_hom_eqToHom : (k2 dR M).hom = eqToHom (isCast_k2 dR M).choose := (isCast_k2 dR M).eq_eqToHom
theorem k2_inv_eqToHom : (k2 dR M).inv = eqToHom (isCast_k2 dR M).choose.symm := (isCast_k2 dR M).inv.eq_of _
/-- (k5) as a cast. -/
theorem k5_hom_eqToHom : (k5 dR).hom = eqToHom (isCast_k5 dR).choose := (isCast_k5 dR).eq_eqToHom
theorem k5_inv_eqToHom : (k5 dR).inv = eqToHom (isCast_k5 dR).choose.symm := (isCast_k5 dR).inv.eq_of _
/-- (k6) as a cast. -/
theorem k6_hom_eqToHom : (k6 dR dS).hom = eqToHom (isCast_k6 dR dS).choose := (isCast_k6 dR dS).eq_eqToHom
theorem k6_inv_eqToHom : (k6 dR dS).inv = eqToHom (isCast_k6 dR dS).choose.symm := (isCast_k6 dR dS).inv.eq_of _
/-- (k8) as a cast. -/
theorem k8_hom_eqToHom : (k8 dR dS M).hom = eqToHom (isCast_k8 dR dS M).choose := (isCast_k8 dR dS M).eq_eqToHom
theorem k8_inv_eqToHom : (k8 dR dS M).inv = eqToHom (isCast_k8 dR dS M).choose.symm := (isCast_k8 dR dS M).inv.eq_of _
/-- (k9) as a cast. -/
theorem k9_hom_eqToHom : (k9 dR N).hom = eqToHom (isCast_k9 dR N).choose := (isCast_k9 dR N).eq_eqToHom
theorem k9_inv_eqToHom : (k9 dR N).inv = eqToHom (isCast_k9 dR N).choose.symm := (isCast_k9 dR N).inv.eq_of _
/-- (k11) as a cast. -/
theorem k11_hom_eqToHom : (k11 dR dS N).hom = eqToHom (isCast_k11 dR dS N).choose := (isCast_k11 dR dS N).eq_eqToHom
theorem k11_inv_eqToHom : (k11 dR dS N).inv = eqToHom (isCast_k11 dR dS N).choose.symm := (isCast_k11 dR dS N).inv.eq_of _
/-- (k12) as a cast. -/
theorem k12_hom_eqToHom : (k12 dR dS N).hom = eqToHom (isCast_k12 dR dS N).choose := (isCast_k12 dR dS N).eq_eqToHom
theorem k12_inv_eqToHom : (k12 dR dS N).inv = eqToHom (isCast_k12 dR dS N).choose.symm := (isCast_k12 dR dS N).inv.eq_of _
/-- (k14) as a cast. -/
theorem k14_hom_eqToHom : (k14 dR dS).hom = eqToHom (isCast_k14 dR dS).choose := (isCast_k14 dR dS).eq_eqToHom
theorem k14_inv_eqToHom : (k14 dR dS).inv = eqToHom (isCast_k14 dR dS).choose.symm := (isCast_k14 dR dS).inv.eq_of _
/-- (k16) as a cast. -/
theorem k16_hom_eqToHom : (k16 dR dS).hom = eqToHom (isCast_k16 dR dS).choose := (isCast_k16 dR dS).eq_eqToHom
theorem k16_inv_eqToHom : (k16 dR dS).inv = eqToHom (isCast_k16 dR dS).choose.symm := (isCast_k16 dR dS).inv.eq_of _
/-- (k18) as a cast. -/
theorem k18_hom_eqToHom : (k18 dR).hom = eqToHom (isCast_k18 dR).choose := (isCast_k18 dR).eq_eqToHom
theorem k18_inv_eqToHom : (k18 dR).inv = eqToHom (isCast_k18 dR).choose.symm := (isCast_k18 dR).inv.eq_of _
end Kappa

section Inner
variable {X Y Z : B} (dX : ShadowDatum .lower X) (dY : ShadowDatum .lower Y) (M : X ⟶ Y) (N : Y ⟶ Z)
/-- (w1) of the inner opening as a cast. -/
theorem w1_hom_eqToHom : (w1 dX dY M N).hom = eqToHom (isCast_w1 dX dY M N).choose := (isCast_w1 dX dY M N).eq_eqToHom
theorem w1_inv_eqToHom : (w1 dX dY M N).inv = eqToHom (isCast_w1 dX dY M N).choose.symm := (isCast_w1 dX dY M N).inv.eq_of _
/-- (w9) of the inner opening as a cast. -/
theorem w9_hom_eqToHom : (w9 dX N).hom = eqToHom (isCast_w9 dX N).choose := (isCast_w9 dX N).eq_eqToHom
theorem w9_inv_eqToHom : (w9 dX N).inv = eqToHom (isCast_w9 dX N).choose.symm := (isCast_w9 dX N).inv.eq_of _
/-- (w11) of the inner opening as a cast. -/
theorem w11_hom_eqToHom : (w11 dX dY N).hom = eqToHom (isCast_w11 dX dY N).choose := (isCast_w11 dX dY N).eq_eqToHom
theorem w11_inv_eqToHom : (w11 dX dY N).inv = eqToHom (isCast_w11 dX dY N).choose.symm := (isCast_w11 dX dY N).inv.eq_of _
/-- (w12) of the inner opening as a cast. -/
theorem w12_hom_eqToHom : (w12 dX dY N).hom = eqToHom (isCast_w12 dX dY N).choose := (isCast_w12 dX dY N).eq_eqToHom
theorem w12_inv_eqToHom : (w12 dX dY N).inv = eqToHom (isCast_w12 dX dY N).choose.symm := (isCast_w12 dX dY N).inv.eq_of _
end Inner

section ThreeBlock
variable {R S P : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)
/-- The evaluation tail of `omegaTop` as a cast. -/
theorem evalTail_hom_eqToHom : (evalTail dR dS dP).hom = eqToHom (isCast_evalTail dR dS dP).choose := (isCast_evalTail dR dS dP).eq_eqToHom
theorem evalTail_inv_eqToHom : (evalTail dR dS dP).inv = eqToHom (isCast_evalTail dR dS dP).choose.symm := (isCast_evalTail dR dS dP).inv.eq_of _
/-- `closedAssoc = Sh_R(a°_1)` as a cast. -/
theorem closedAssoc_hom_eqToHom : (closedAssoc dR dS dP M N Q).hom = eqToHom (isCast_closedAssoc dR dS dP M N Q).choose := (isCast_closedAssoc dR dS dP M N Q).eq_eqToHom
theorem closedAssoc_inv_eqToHom : (closedAssoc dR dS dP M N Q).inv = eqToHom (isCast_closedAssoc dR dS dP M N Q).choose.symm := (isCast_closedAssoc dR dS dP M N Q).inv.eq_of _
/-- The front rebracketing of `omegaBot` as a cast. -/
theorem omegaBotRebracketFront_hom_eqToHom : (omegaBotRebracketFront dR dS dP M N Q).hom = eqToHom (isCast_omegaBotRebracketFront dR dS dP M N Q).choose := (isCast_omegaBotRebracketFront dR dS dP M N Q).eq_eqToHom
theorem omegaBotRebracketFront_inv_eqToHom : (omegaBotRebracketFront dR dS dP M N Q).inv = eqToHom (isCast_omegaBotRebracketFront dR dS dP M N Q).choose.symm := (isCast_omegaBotRebracketFront dR dS dP M N Q).inv.eq_of _
/-- The back rebracketing of `omegaBot` as a cast. -/
theorem omegaBotRebracketBack_hom_eqToHom : (omegaBotRebracketBack dR dS dP M N Q).hom = eqToHom (isCast_omegaBotRebracketBack dR dS dP M N Q).choose := (isCast_omegaBotRebracketBack dR dS dP M N Q).eq_eqToHom
theorem omegaBotRebracketBack_inv_eqToHom : (omegaBotRebracketBack dR dS dP M N Q).inv = eqToHom (isCast_omegaBotRebracketBack dR dS dP M N Q).choose.symm := (isCast_omegaBotRebracketBack dR dS dP M N Q).inv.eq_of _
end ThreeBlock

end ShadowDatum

end LowerCastRows
-- END dictionary_rows_lower

/-! ### §3 The Σ identifications of the genuine κ / inner-opening cells: `k3`, `k10`, `w10` -/

section SigmaCells

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
open MonoidalBicategory BraidedMonoidalBicategory
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

namespace ShadowDatum

section Kappa
variable {R S : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (M : R ⟶ S) (N : S ⟶ R)

/-- (k3) **is a Σ**: `Σ_{C'_S, M}` under `− ⊗ 𝟙 R'` (S7 atoms L1, L7, R1 at their data). -/
theorem k3_eq_sigma : k3 dR dS M = trComp₂₂ (blockInterchange dS.coev M) dR.dual := rfl
/-- (k3) in C1 form: casts around `Σ_{C'_S, M} ⊗ 𝟙 R'`. -/
theorem k3_hom_eq_sigma :
    (k3 dR dS M).hom =
      eqToHom (comp_tensorHom_id (𝟙 (unitObj B) ⊗ₘ M) (dS.coev ⊗ₘ 𝟙 S) dR.dual).symm ≫
        (tensorFun B).map₂ ((blockInterchange dS.coev M).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫
        eqToHom (comp_tensorHom_id (dS.coev ⊗ₘ 𝟙 R) (𝟙 (S ⊗ dS.dual) ⊗ₘ M) dR.dual) := by
  rw [k3_eq_sigma, trComp₂₂_hom_eq_cast]

/-- (k10) **is a Σ**: `Σ_{N, E'_S}` under `− ⊗ 𝟙 R'` (S7 atoms L3, R3). -/
theorem k10_eq_sigma : k10 dR dS N = trComp₂₂ (blockInterchange N dS.ev) dR.dual := rfl
theorem k10_hom_eq_sigma :
    (k10 dR dS N).hom =
      eqToHom (comp_tensorHom_id (𝟙 S ⊗ₘ dS.ev) (N ⊗ₘ 𝟙 (unitObj B)) dR.dual).symm ≫
        (tensorFun B).map₂ ((blockInterchange N dS.ev).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫
        eqToHom (comp_tensorHom_id (N ⊗ₘ 𝟙 (dS.dual ⊗ S)) (𝟙 R ⊗ₘ dS.ev) dR.dual) := by
  rw [k10_eq_sigma, trComp₂₂_hom_eq_cast]

end Kappa

section Inner
variable {X Y Z : B} (dX : ShadowDatum .lower X) (dY : ShadowDatum .lower Y) (M : X ⟶ Y) (N : Y ⟶ Z)

/-- (w10) **is a Σ**: `Σ_{N, E'_Y}` under `− ⊗ 𝟙 X'` (S7 atoms L9, R9). -/
theorem w10_eq_sigma : w10 dX dY N = trComp₂₂ (blockInterchange N dY.ev) dX.dual := rfl
theorem w10_hom_eq_sigma :
    (w10 dX dY N).hom =
      eqToHom (comp_tensorHom_id (𝟙 Y ⊗ₘ dY.ev) (N ⊗ₘ 𝟙 (unitObj B)) dX.dual).symm ≫
        (tensorFun B).map₂ ((blockInterchange N dY.ev).hom ×ₘ 𝟙 (𝟙 dX.dual)) ≫
        eqToHom (comp_tensorHom_id (N ⊗ₘ 𝟙 (dY.dual ⊗ Y)) (𝟙 Z ⊗ₘ dY.ev) dX.dual) := by
  rw [w10_eq_sigma, trComp₂₂_hom_eq_cast]

end Inner

end ShadowDatum

end SigmaCells

end Cattrace
