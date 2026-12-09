import Cattrace.Paper.ShadowThreeBlockOpening.Dictionary

/-!
# The (O) dictionary, part 2: the three-block cells at the S7 atoms

The cells of `ShadowThreeBlockOpening` / `ShadowThreeBlockOpeningCells` that `kappaTop ≫ omegaTop` and `closedAssoc ≫ kappaBot ≫ omegaBot`
are built from, read under the quasistrict model at their instances (the lower twin of
`Cattrace.Paper.ShadowThreeBlockOpeningUpper.Dictionary.ThreeBlock`): the Σ instances in W3's `_hom_eq_sigma` / `_inv_eq_sigma` forms
(`NecklaceSigma.Tensorator`'s C1 forms T3/T6/T7 at the generating 1-cells of the openings — the S7 atoms L2, L4/L6, L5, L8, L10, L12,
L13, L14, R2, R4, R5, R6, R8, R10, R11, R13 of `lean/.sandbox/G3/threeblock/S7_ATOMS.md`), and the cast instances (`isCast_<cell>` from
the generic kit/G3 lemmas: T4, T5, T6/T7 at a structural letter, `blockUnitMerge`, `blockInterchange` at an associator; named
`…assocInvSigma` where the upper twin's `…assocSigma` row has the plain name, so that both modules can be imported together). The atoms L11 and
R12 (`blockInterchange` of two generating events) are Σ letters as they stand and need no row; the κ cells (`k3`, `k10`, `w10`: L1, L3,
L7, L9, R1, R3, R7, R9) are in the cell-level module. Part of DAG node `lem_shadow_three_block_openings_agree_lower` (the S7 sorting proof).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Cattrace.MonoidalBicategory CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section ThreeBlock

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

open MonoidalBicategory BraidedMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

namespace ShadowDatum

/-! #### The inner opening and the closing (`ShadowThreeBlockOpeningCells`) -/

section Inner
variable {X Y Z : B} (dX : ShadowDatum .lower X) (dY : ShadowDatum .lower Y) (M : X ⟶ Y) (N : Y ⟶ Z)

/-- `innerOpen`'s `unitBlockMerge C'_Y C'_X` **is a Σ** (T3): S7 atoms L8, R2 (at `dR dS`), R8 (at `dS dP`). -/
theorem innerOpen_unitBlockMerge₁_hom_eq_sigma :
    (unitBlockMerge dY.coev dX.coev).hom =
      (blockInterchange dY.coev dX.coev).hom ≫ eqToHom (tensorHom_eq_comp dY.coev dX.coev).symm :=
  unitBlockMerge_hom_eq _ _

/-- `innerOpen`'s `unitBlockMerge (N ⊗ 1_Y) (M ⊗ 1_X)` **is a Σ** (T3): S7 atoms L10, R4 (at `dR dS M N`), R10 (at `dS dP N Q`). -/
theorem innerOpen_unitBlockMerge₂_hom_eq_sigma :
    (unitBlockMerge (N ⊗ₘ 𝟙 dY.dual) (M ⊗ₘ 𝟙 dX.dual)).hom =
      (blockInterchange (N ⊗ₘ 𝟙 dY.dual) (M ⊗ₘ 𝟙 dX.dual)).hom ≫
        eqToHom (tensorHom_eq_comp (N ⊗ₘ 𝟙 dY.dual) (M ⊗ₘ 𝟙 dX.dual)).symm :=
  unitBlockMerge_hom_eq _ _

/-- `innerOpen`'s `lunitInvTensor X X'` is a cast (`xqs_isCast_lunitInvTensor`). -/
theorem isCast_innerOpen_lunitInvTensor : IsCastIso (lunitInvTensor X dX.dual) := xqs_isCast_lunitInvTensor _ _
theorem innerOpen_lunitInvTensor_hom_eqToHom :
    (lunitInvTensor X dX.dual).hom = eqToHom (xqs_isCast_lunitInvTensor X dX.dual).choose :=
  (xqs_isCast_lunitInvTensor X dX.dual).eq_eqToHom

end Inner

section Close
variable {Y Z : B} (dZ : ShadowDatum .lower Z) (dY : ShadowDatum .lower Y)

/-- `closeOpen`'s `unitBlockMerge E'_Z E'_Y` **is a Σ** (T3): S7 atoms L5 (`dR dP`), L14 (`dP dS`), R5 (`dR dS`), R13 (`dR dP`). -/
theorem closeOpen_unitBlockMerge_hom_eq_sigma :
    (unitBlockMerge dZ.ev dY.ev).hom =
      (blockInterchange dZ.ev dY.ev).hom ≫ eqToHom (tensorHom_eq_comp dZ.ev dY.ev).symm :=
  unitBlockMerge_hom_eq _ _

end Close

/-! #### `ω^{top}`: `omegaTopOpen`, `omegaTopOpenRest`, `omegaTopTail` -/

section Top
variable {R S P : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- `omegaTopOpen`'s `unitBlockMerge (Q ⊗ 1_P) (box ⊗ 1_R)` **is a Σ** (T3): S7 atom L4; its inverse is L6. -/
theorem omegaTopOpen_unitBlockMerge_hom_eq_sigma :
    (unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)).hom =
      (blockInterchange (Q ⊗ₘ 𝟙 dP.dual) ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)).hom ≫
        eqToHom (tensorHom_eq_comp (Q ⊗ₘ 𝟙 dP.dual) ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)).symm :=
  unitBlockMerge_hom_eq _ _
theorem omegaTopOpen_unitBlockMerge_inv_eq_sigma :
    (unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)).inv =
      eqToHom (tensorHom_eq_comp (Q ⊗ₘ 𝟙 dP.dual) ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)) ≫
        (blockInterchange (Q ⊗ₘ 𝟙 dP.dual) ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)).inv :=
  unitBlockMerge_inv_eq_sigma _ _

/-- `omegaTopOpen`'s first `compTensorLeftId` (T5, isolating `C'_R ⊙ (box ⊗ 1)` inside `C'_P ⊗ (−)`) is a cast. -/
theorem isCast_omegaTopOpen_compTensorLeftId₁ :
    IsCastIso (compTensorLeftId dP.coev dR.coev ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)) :=
  isCast_compTensorLeftId _ _ _
/-- `omegaTopOpen`'s `tensorIdCompLeft dP.coev (L•_I) _` (T6 at the unitor) is a cast. -/
theorem isCast_omegaTopOpen_tensorIdCompLeft :
    IsCastIso (tensorIdCompLeft dP.coev (lunitInv (unitObj B))
      ((dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
        assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) :=
  isCast_tensorIdCompLeft_lunitInv _ _
/-- `omegaTopOpen`'s second `compTensorLeftId` (T5, `C'_S ⊗ C'_R` out) is a cast. -/
theorem isCast_omegaTopOpen_compTensorLeftId₂ :
    IsCastIso (compTensorLeftId dP.coev (dS.coev ⊗ₘ dR.coev)
      (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫
        (blockClose dS P ⊗ₘ 𝟙 dR.dual))) :=
  isCast_compTensorLeftId _ _ _

/-- `omegaTopOpenRest`'s `blockInterchange (Q ⊗ 1_P) a•` is a cast (associator partner). -/
theorem isCast_omegaTopOpenRest_assocInvSigma :
    IsCastIso (blockInterchange (Q ⊗ₘ 𝟙 dP.dual) (assocInv (P ⊗ dS.dual) S dR.dual)) :=
  isCast_blockInterchange_assocInv_snd _ _ _ _
theorem omegaTopOpenRest_assocInvSigma_hom_eqToHom :
    (blockInterchange (Q ⊗ₘ 𝟙 dP.dual) (assocInv (P ⊗ dS.dual) S dR.dual)).hom =
      eqToHom (isCast_omegaTopOpenRest_assocInvSigma dR dS dP Q).choose :=
  (isCast_omegaTopOpenRest_assocInvSigma dR dS dP Q).eq_eqToHom
/-- `omegaTopOpenRest`'s `unitBlockMerge (Q ⊗ 1_P) ((N ⊗ 1_S) ⊗ (M ⊗ 1_R))` **is a Σ** (T3): S7 atom L12. -/
theorem omegaTopOpenRest_unitBlockMerge_hom_eq_sigma :
    (unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))).hom =
      (blockInterchange (Q ⊗ₘ 𝟙 dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))).hom ≫
        eqToHom (tensorHom_eq_comp (Q ⊗ₘ 𝟙 dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))).symm :=
  unitBlockMerge_hom_eq _ _

/-- `omegaTopTail`'s `tensorIdCompLeft E'_R (1_P ⊗ f) E'_P` **is a Σ** (T6): S7 atom L13. -/
theorem omegaTopTail_tensorIdCompLeft_hom_eq_sigma :
    (tensorIdCompLeft dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev).hom =
      eqToHom (tensorIdCompLeft_src_eq dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev) ≫
        (blockInterchange dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P)).hom ▷ (𝟙 (unitObj B) ⊗ₘ dP.ev) ≫
        eqToHom (tensorIdCompLeft_tgt_eq dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev) :=
  tensorIdCompLeft_hom_eq _ _ _
/-- `omegaTopTail`'s three `tensorIdCompLeft E'_R (associator) _` are casts (G3's T6 rows at a structural letter). -/
theorem isCast_omegaTopTail_tensorIdCompLeft₁ :
    IsCastIso (tensorIdCompLeft dR.ev (assocInv dP.dual (P ⊗ dS.dual) S)
      ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) :=
  isCast_tensorIdCompLeft_assocInv _ _
theorem isCast_omegaTopTail_tensorIdCompLeft₂ :
    IsCastIso (tensorIdCompLeft dR.ev (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)
      (assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) :=
  isCast_tensorIdCompLeft_assocInv_tensorId _ _
theorem isCast_omegaTopTail_tensorIdCompLeft₃ :
    IsCastIso (tensorIdCompLeft dR.ev (assoc (dP.dual ⊗ P) dS.dual S) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) :=
  isCast_tensorIdCompLeft_assoc _ _
/-- `omegaTopTail`'s `compTensorLeftId E'_R (E'_P ⊗ E'_S) L_I` (T5) is a cast. -/
theorem isCast_omegaTopTail_compTensorLeftId :
    IsCastIso (compTensorLeftId dR.ev (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B))) :=
  isCast_compTensorLeftId _ _ _

end Top

/-! #### `ω^{bot}`: `omegaBotOpen`, `omegaBotOpenRest`, `omegaBotTail` -/

section Bot
variable {R S P : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- `omegaBotOpen`'s `blockUnitMerge (box' ⊗ 1_S) (M ⊗ 1_R)` (T3') is a cast. -/
theorem isCast_omegaBotOpen_blockUnitMerge :
    IsCastIso (blockUnitMerge ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)) :=
  isCast_blockUnitMerge _ _
/-- `omegaBotOpen`'s `compTensorRightId C'_R C'_S (box' ⊗ 1_S)` **is a Σ** (T7): S7 atom R6. -/
theorem omegaBotOpen_compTensorRightId_hom_eq_sigma :
    (compTensorRightId dR.coev dS.coev ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual)).hom =
      eqToHom (compTensorRightId_src_eq dR.coev dS.coev ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual)) ≫
        (dS.coev ⊗ₘ 𝟙 (unitObj B)) ◁ (blockInterchange ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) dR.coev).hom ≫
        eqToHom (compTensorRightId_tgt_eq dR.coev dS.coev ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual)) :=
  compTensorRightId_hom_eq _ _ _
/-- `omegaBotOpen`'s `tensorIdCompRight C'_R (L•_I) _` (T4) is a cast. -/
theorem isCast_omegaBotOpen_tensorIdCompRight :
    IsCastIso (tensorIdCompRight dR.coev (lunitInv (unitObj B))
      ((dP.coev ⊗ₘ dS.coev) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫
        assocInv (R ⊗ dP.dual) P dS.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dS.dual))) :=
  isCast_tensorIdCompRight _ _ _
/-- `omegaBotOpen`'s `compTensorRightId C'_R (C'_P ⊗ C'_S) (boxes ≫ a• ≫ (f' ⊗ 1_S))` **is a Σ** (T7) against the composite:
S7 atom R11 is its inverse. -/
theorem omegaBotOpen_compTensorRightId₂_hom_eq_sigma :
    (compTensorRightId dR.coev (dP.coev ⊗ₘ dS.coev)
        (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ assocInv (R ⊗ dP.dual) P dS.dual ≫
          (blockClose dP R ⊗ₘ 𝟙 dS.dual))).hom =
      eqToHom (compTensorRightId_src_eq _ _ _) ≫
        ((dP.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B)) ◁
          (blockInterchange (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ assocInv (R ⊗ dP.dual) P dS.dual ≫
            (blockClose dP R ⊗ₘ 𝟙 dS.dual)) dR.coev).hom ≫
        eqToHom (compTensorRightId_tgt_eq _ _ _) :=
  compTensorRightId_hom_eq _ _ _
theorem omegaBotOpen_compTensorRightId₂_inv_eq_sigma :
    (compTensorRightId dR.coev (dP.coev ⊗ₘ dS.coev)
        (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ assocInv (R ⊗ dP.dual) P dS.dual ≫
          (blockClose dP R ⊗ₘ 𝟙 dS.dual))).inv =
      eqToHom (compTensorRightId_tgt_eq _ _ _).symm ≫
        ((dP.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B)) ◁
          (blockInterchange (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ assocInv (R ⊗ dP.dual) P dS.dual ≫
            (blockClose dP R ⊗ₘ 𝟙 dS.dual)) dR.coev).inv ≫
        eqToHom (compTensorRightId_src_eq _ _ _).symm :=
  compTensorRightId_inv_eq_sigma _ _ _

/-- `omegaBotOpenRest`'s `blockInterchange a• (M ⊗ 1_R)` is a cast (associator partner). -/
theorem isCast_omegaBotOpenRest_assocInvSigma :
    IsCastIso (blockInterchange (assocInv (R ⊗ dP.dual) P dS.dual) (M ⊗ₘ 𝟙 dR.dual)) :=
  isCast_blockInterchange_assocInv_fst _ _ _ _
theorem omegaBotOpenRest_assocInvSigma_inv_eqToHom :
    (blockInterchange (assocInv (R ⊗ dP.dual) P dS.dual) (M ⊗ₘ 𝟙 dR.dual)).inv =
      eqToHom (isCast_omegaBotOpenRest_assocInvSigma dR dS dP M).choose.symm :=
  (isCast_omegaBotOpenRest_assocInvSigma dR dS dP M).inv.eq_of _
/-- `omegaBotOpenRest`'s `blockUnitMerge ((Q ⊗ 1_P) ⊗ (N ⊗ 1_S)) (M ⊗ 1_R)` (T3') is a cast. -/
theorem isCast_omegaBotOpenRest_blockUnitMerge :
    IsCastIso (blockUnitMerge ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (M ⊗ₘ 𝟙 dR.dual)) :=
  isCast_blockUnitMerge _ _

/-- `omegaBotTail`'s `tensorIdCompRight E'_S (1_R ⊗ f') E'_R` (T4) is a cast. -/
theorem isCast_omegaBotTail_tensorIdCompRight₀ :
    IsCastIso (tensorIdCompRight dS.ev (𝟙 dR.dual ⊗ₘ blockClose dP R) dR.ev) :=
  isCast_tensorIdCompRight _ _ _
/-- `omegaBotTail`'s `compTensorRightId E'_S (E'_R ⊗ E'_P) L_I` (T7 at the unitor) is a cast (G3's row). -/
theorem isCast_omegaBotTail_compTensorRightId :
    IsCastIso (compTensorRightId dS.ev (dR.ev ⊗ₘ dP.ev) (lunit (unitObj B))) :=
  isCast_compTensorRightId_lunit _ _

end Bot

end ShadowDatum

end ThreeBlock

end Cattrace
