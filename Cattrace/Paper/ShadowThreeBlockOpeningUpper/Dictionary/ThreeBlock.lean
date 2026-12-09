import Cattrace.Paper.ShadowThreeBlockOpeningUpper.Dictionary

/-!
# The (O°) dictionary, part 2: the three-block cells

The cells of `ShadowThreeBlockNecklaceUpper` and `ShadowThreeBlockOpeningUpper` that `kappaTopMirror ≫ omegaTopMirror` and
`closedAssocMirror ≫ kappaBotMirror ≫ omegaBotMirror` are built from, read under the quasistrict model: casts (the triple
`isCast_<cell>`, `<cell>_hom_eqToHom`, `<cell>_inv_eqToHom`) and Σ's (the C1 forms of `NecklaceSigma.Tensorator`, T3/T6/T7, at their
instances). The cell-level part (`κ°`'s cells, the inner opening and closing, the rebracketing cells, the closure tactic `dict_closure`)
is `Cattrace.Paper.ShadowThreeBlockOpeningUpper.Dictionary`, which this module imports. Split off so that each module stays well under
the compile-time aim (the three big composites `omegaTopTailMirror`, `omegaBotRebracketFrontMirror`, `omegaBotRebracketBackMirror`
are here). Part of DAG node `lem_shadow_three_block_openings_agree_upper` (the theorem `openingsAgreeMirror`).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Cattrace.MonoidalBicategory CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-! ### The three-block cells (`ShadowThreeBlockNecklaceUpper`, `ShadowThreeBlockOpeningUpper`) -/

section ThreeBlock

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

open MonoidalBicategory BraidedMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

namespace ShadowDatum

variable {R S P : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- `Sh°_R(a°_1)` (the engine's `box_retext`) is a cast: `Sh°_R` applied to the associators of `⊙`, which are casts in
the strict `B`. -/
theorem isCast_closedAssocMirror : IsCastIso (closedAssocMirror dR dS dP M N Q) := by
  show IsCast (dR.coev ◁ ((tensorFun B).map₂
    (𝟙 (𝟙 dR.dual) ×ₘ (α_ M (dS.T ≫ N) (dP.T ≫ Q) ≪≫ whiskerLeftIso M (α_ dS.T N (dP.T ≫ Q))).hom) ▷
      (braid dR.dual R ≫ dR.ev)))
  exact IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.tensor_map₂_prod (IsCastIso.refl _)
    ((IsCastIso.associator _ _ _).trans (IsCastIso.whiskerLeftIso _ (IsCastIso.associator _ _ _)))) _)
theorem closedAssocMirror_hom_eqToHom :
    (closedAssocMirror dR dS dP M N Q).hom = eqToHom (isCast_closedAssocMirror dR dS dP M N Q).choose :=
  (isCast_closedAssocMirror dR dS dP M N Q).eq_eqToHom
theorem closedAssocMirror_inv_eqToHom :
    (closedAssocMirror dR dS dP M N Q).inv = eqToHom (isCast_closedAssocMirror dR dS dP M N Q).choose.symm :=
  (isCast_closedAssocMirror dR dS dP M N Q).inv.eq_of _

/-! #### `ω°^{top}`: the Σ's of `omegaTopOpenMirror` / `omegaTopOpenRestMirror`, the cast tail -/

/-- `omegaTopOpenRestMirror`'s second interchanger, `Σ_{a, 𝟙 ⊗ Q}`, is a cast (associator partner). -/
theorem isCast_omegaTopOpenRest_assocSigma :
    IsCastIso (blockInterchange (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dP.dual ⊗ₘ Q)) :=
  isCast_blockInterchange_assoc_fst _ _ _ _

/-- `omegaTopOpenMirror`'s `compTensorRightId dP.coev dR.coev (𝟙 ⊗ box)` **is a Σ** (T7): `Σ_{𝟙 R' ⊗ box, C'_P}` whiskered
by `C'_R ⊗ U_I`. -/
theorem omegaTopOpen_compTensorRightId_hom_eq_sigma :
    (compTensorRightId dP.coev dR.coev (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N)))).hom =
      eqToHom (compTensorRightId_src_eq dP.coev dR.coev (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N)))) ≫
        (dR.coev ⊗ₘ 𝟙 (unitObj B)) ◁ (blockInterchange (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) dP.coev).hom ≫
        eqToHom (compTensorRightId_tgt_eq dP.coev dR.coev (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N)))) :=
  compTensorRightId_hom_eq _ _ _

/-- `omegaTopOpenMirror`'s `compTensorRightId dP.coev (C'_R ⊗ C'_S) (boxes ≫ a ≫ (𝟙 ⊗ f°))` **is a Σ** against the
composite (T7; the emitter splits it by C2). -/
theorem omegaTopOpen_compTensorRightId₂_hom_eq_sigma :
    (compTensorRightId dP.coev (dR.coev ⊗ₘ dS.coev)
        (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫
          (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P))).hom =
      eqToHom (compTensorRightId_src_eq _ _ _) ≫
        ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B)) ◁
          (blockInterchange (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫
            (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) dP.coev).hom ≫
        eqToHom (compTensorRightId_tgt_eq _ _ _) :=
  compTensorRightId_hom_eq _ _ _

/-- `omegaTopOpenMirror`'s `tensorIdCompRight dP.coev (R•_I) _` is a cast (T4). -/
theorem isCast_omegaTopOpen_tensorIdCompRight :
    IsCastIso (tensorIdCompRight dP.coev (runitInv (unitObj B))
      ((dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫
        assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P))) :=
  isCast_tensorIdCompRight _ _ _

/-- `omegaTopTailMirror`'s `compTensorRightId dR.ev (E'_S ⊗ E'_P) (R_I)` is a cast (the partner is the unitor `R_I`). -/
theorem isCast_omegaTopTail_compTensorRightId :
    IsCastIso (compTensorRightId dR.ev (dS.ev ⊗ₘ dP.ev) (runit (unitObj B))) :=
  isCast_compTensorRightId_of_eq _ _ _ (runit_eqToHom _)

set_option maxHeartbeats 2000000 in
/-- The tail `omegaTopTailMirror` ((w4°), (w5°) of `ω°^{top}`) is a cast as a whole: `strandShiftSecondMirror`, the
cubical tensorators T4, `closeOpenMirror`, the unitor-partner T7 and `tensorRightComp₃`. -/
theorem isCast_omegaTopTailMirror : IsCastIso (omegaTopTailMirror dR dS dP) := by
  unfold omegaTopTailMirror
  have h1 := isCast_omegaTopTail_compTensorRightId dR dS dP
  dict_closure_only [h1, isCast_strandShiftSecondMirror, isCast_closeOpenMirror, isCast_tensorIdCompRight,
    isCast_tensorRightComp₃]
theorem omegaTopTailMirror_hom_eqToHom :
    (omegaTopTailMirror dR dS dP).hom = eqToHom (isCast_omegaTopTailMirror dR dS dP).choose :=
  (isCast_omegaTopTailMirror dR dS dP).eq_eqToHom

theorem isCast_omegaTopCloseMirror : IsCastIso (omegaTopCloseMirror dR dS dP M N Q) := by
  unfold omegaTopCloseMirror
  dict_closure_only [isCast_omegaTopTailMirror]
theorem omegaTopCloseMirror_hom_eqToHom :
    (omegaTopCloseMirror dR dS dP M N Q).hom = eqToHom (isCast_omegaTopCloseMirror dR dS dP M N Q).choose :=
  (isCast_omegaTopCloseMirror dR dS dP M N Q).eq_eqToHom

/-! #### `ω°^{bot}`: the Σ's of `omegaBotOpenMirror` / `omegaBotOpenRestMirror` / `omegaBotTailMirror`, the casts -/

/-- `omegaBotOpenMirror`'s `(unitBlockMerge (𝟙 ⊗ M) (𝟙 ⊗ box')).symm` **is a Σ** (T3): `Σ_{𝟙 R' ⊗ M, 𝟙 S' ⊗ box'}` then a
cast (the emitter splits the composite box' by C2 after step 7). -/
theorem omegaBotOpen_unitBlockMerge_hom_eq_sigma :
    (unitBlockMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))).hom =
      (blockInterchange (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))).hom ≫
        eqToHom (tensorHom_eq_comp (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))).symm :=
  unitBlockMerge_hom_eq _ _

/-- `omegaBotOpenMirror`'s `tensorIdCompLeft dR.coev (R•_I) _` is a cast (the partner is the unitor `R•_I`). -/
theorem isCast_omegaBotOpen_tensorIdCompLeft :
    IsCastIso (tensorIdCompLeft dR.coev (runitInv (unitObj B))
      ((dS.coev ⊗ₘ dP.coev) ≫ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
        assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) :=
  isCast_tensorIdCompLeft_of_eq _ _ _ (runitInv_eqToHom _)

/-- `omegaBotOpenRestMirror`'s second interchanger, `Σ_{𝟙 ⊗ M, a}`, is a cast (associator partner). -/
theorem isCast_omegaBotOpenRest_assocSigma :
    IsCastIso (blockInterchange (𝟙 dR.dual ⊗ₘ M) (assoc dS.dual P (dP.dual ⊗ R))) :=
  isCast_blockInterchange_assoc_snd _ _ _ _

/-- `omegaBotOpenRestMirror`'s `unitBlockMerge (𝟙 ⊗ M) ((𝟙 ⊗ N) ⊗ (𝟙 ⊗ Q))` **is a Σ** (T3) against the tensor of the two
boxes (the emitter splits it by C2 into `Σ(BQ, BM)`, `Σ(BN, BM)`). -/
theorem omegaBotOpenRest_unitBlockMerge_hom_eq_sigma :
    (unitBlockMerge (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))).hom =
      (blockInterchange (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))).hom ≫
        eqToHom (tensorHom_eq_comp (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))).symm :=
  unitBlockMerge_hom_eq _ _

/-- `omegaBotTailMirror`'s `tensorIdCompLeft dS.ev (f°' ⊗ 𝟙 R') dR.ev` **is a Σ** (T6): `Σ_{E'_S, f°' ⊗ U_{R'}}` whiskered
on the right by `𝟙 ⊗ E'_R`. -/
theorem omegaBotTail_tensorIdCompLeft_hom_eq_sigma :
    (tensorIdCompLeft dS.ev (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual) dR.ev).hom =
      eqToHom (tensorIdCompLeft_src_eq dS.ev (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual) dR.ev) ≫
        (blockInterchange dS.ev (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual)).hom ▷ (𝟙 (unitObj B) ⊗ₘ dR.ev) ≫
        eqToHom (tensorIdCompLeft_tgt_eq dS.ev (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual) dR.ev) :=
  tensorIdCompLeft_hom_eq _ _ _

/-- `omegaBotTailMirror`'s three `tensorIdCompLeft dS.ev (associator) _` are casts (associator partners). -/
theorem isCast_omegaBotTail_tensorIdCompLeft₁ :
    IsCastIso (tensorIdCompLeft dS.ev (assoc P (dP.dual ⊗ R) dR.dual)
      ((𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv P dP.dual (R ⊗ dR.dual) ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) :=
  isCast_tensorIdCompLeft_of_eq _ _ _ (assoc_eqToHom _ _ _)
theorem isCast_omegaBotTail_tensorIdCompLeft₂ :
    IsCastIso (tensorIdCompLeft dS.ev (𝟙 P ⊗ₘ assoc dP.dual R dR.dual)
      (assocInv P dP.dual (R ⊗ dR.dual) ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) :=
  isCast_tensorIdCompLeft_of_eq _ _ _ (id_tensorHom_assoc_eqToHom _ _ _ _)
theorem isCast_omegaBotTail_tensorIdCompLeft₃ :
    IsCastIso (tensorIdCompLeft dS.ev (assocInv P dP.dual (R ⊗ dR.dual)) ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) :=
  isCast_tensorIdCompLeft_of_eq _ _ _ (assocInv_eqToHom _ _ _)

/-- `evalTailMirror` is a cast. -/
theorem isCast_evalTailMirror : IsCastIso (evalTailMirror dR dS dP) := by
  unfold evalTailMirror; dict_closure_only [isCast_runitUnitMerge, isCast_assocInvNat]
theorem evalTailMirror_hom_eqToHom : (evalTailMirror dR dS dP).hom = eqToHom (isCast_evalTailMirror dR dS dP).choose :=
  (isCast_evalTailMirror dR dS dP).eq_eqToHom

/-- (w5°) before the braiding is a cast. -/
theorem isCast_omegaBotRebracketFrontMirror : IsCastIso (omegaBotRebracketFrontMirror dR dS dP M N Q) := by
  unfold omegaBotRebracketFrontMirror
  dict_closure_only [isCast_runitInvUnitSplit, isCast_rebracketPreMirror, isCast_assocNat, isCast_braidNat_id_fst]
theorem omegaBotRebracketFrontMirror_hom_eqToHom :
    (omegaBotRebracketFrontMirror dR dS dP M N Q).hom =
      eqToHom (isCast_omegaBotRebracketFrontMirror dR dS dP M N Q).choose :=
  (isCast_omegaBotRebracketFrontMirror dR dS dP M N Q).eq_eqToHom

/-- (w5°) after the braiding is a cast. -/
theorem isCast_omegaBotRebracketBackMirror : IsCastIso (omegaBotRebracketBackMirror dR dS dP M N Q) := by
  unfold omegaBotRebracketBackMirror
  dict_closure_only [isCast_rebracketPostAMirror, isCast_rebracketPostBMirror]
theorem omegaBotRebracketBackMirror_hom_eqToHom :
    (omegaBotRebracketBackMirror dR dS dP M N Q).hom =
      eqToHom (isCast_omegaBotRebracketBackMirror dR dS dP M N Q).choose :=
  (isCast_omegaBotRebracketBackMirror dR dS dP M N Q).eq_eqToHom

end ShadowDatum

end ThreeBlock

end Cattrace
