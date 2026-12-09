import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.Hex25

/-! The regroup group (post-crossing end) of block (25, 1): scratch (G3 worker a0426). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The nested right insertion on `Z = A ⊗ A*` (inside `A ⊗ −`). -/
abbrev t25 (d : TwoDualizableData A) : A ⊗ d.dual ⟶ A ⊗ (d.dual ⊗ (d.dual ⊗ A)) :=
  𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))

/-- The top-level right insertion on `Z`. -/
abbrev riZ25 (d : TwoDualizableData A) : A ⊗ d.dual ⟶ (A ⊗ d.dual) ⊗ (d.dual ⊗ A) :=
  runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual)

/-- The nested right insertion on `Z` un-nested: the top-level insertion followed by the nest letter. -/
abbrev split25 (d : TwoDualizableData A) : t25 d ≅ riZ25 d ≫ assoc A d.dual (d.dual ⊗ A) :=
  topInsertUnnest' A d.dual d.evDual ≪≫ (α_ _ _ _).symm

/-- The swap of `ins ⊗ U_Z` with the top-level right insertion on `W` followed by the nest letter `a_{A*,Z,T}`. -/
abbrev swapW25 (d : TwoDualizableData A) :=
  compNat (srcBottomPastR d.evDual (e8Ins d ⊗ₘ 𝟙 (A ⊗ d.dual)))
    (assocNat (e8Ins d) (𝟙 (A ⊗ d.dual)) (𝟙 (d.dual ⊗ A)) ≪≫
      whiskerLeftIso (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) (tensorIdRight (e8Ins d) (A ⊗ d.dual) (d.dual ⊗ A)))

/-- The letter coherence of the regroup group: the grown word's letters `(U_W ⊗ a) ⊙ Φ_{Y'}` against the generated
`Φ_{Z⊗T} ⊙ (U ⊗ (U ⊗ (U ⊗ a)))` (the naturality of `Φ` at `a_{A,A*,T}`). -/
abbrev κfg25 (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ assoc A d.dual (d.dual ⊗ A)) ≫
      srcNest d.dual A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≅ L7g25 d :=
  tlWhisk A (compNat (slotKappa d.dual (A ⊗ d.dual) (assoc A d.dual (d.dual ⊗ A)))
      (whiskerNatLeft (𝟙 d.dual) (slotKappa A d.dual (assoc A d.dual (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)))
      (tensorLeftComp d.dual (assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)))
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))))

/-- The identity fix on the lower source edge: `(U_A ⊗ U_{A*}) ⊗ U_T` is `U_{Z⊗T}`. -/
abbrev εa25 (d : TwoDualizableData A) :
    𝟙 A ⊗ₘ (e8Ins d ⊗ₘ ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≅
      𝟙 A ⊗ₘ (e8Ins d ⊗ₘ 𝟙 ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) :=
  tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (e8Ins d))
    (tensorIdLeft A d.dual (𝟙 (d.dual ⊗ A)) ≪≫ (tensorFun B).mapId (A ⊗ d.dual, d.dual ⊗ A))))


/-- The source-swap of the regroup group as produced by the un-nesting: the carry of `U_A ⊗ (ins ⊗ U_Z)` past the
top-level right insertion on `R`, then the naturality of the two nest letters at `ins ⊗ U_Z`. -/
abbrev swapA25 (d : TwoDualizableData A) :=
  compNat (srcBottomPastR d.evDual (𝟙 A ⊗ₘ (e8Ins d ⊗ₘ 𝟙 (A ⊗ d.dual))))
    (compNat (assocNat (𝟙 A) (e8Ins d ⊗ₘ 𝟙 (A ⊗ d.dual)) (𝟙 (d.dual ⊗ A)))
      (whiskerNatLeft (𝟙 A) (assocNat (e8Ins d) (𝟙 (A ⊗ d.dual)) (𝟙 (d.dual ⊗ A)) ≪≫
        whiskerLeftIso (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) (tensorIdRight (e8Ins d) (A ⊗ d.dual) (d.dual ⊗ A)))))

/-- `I25₆` (the generated swap, with its identity fixes) is the un-nesting's swap `swapA25` with the identity fix
transported to the lower source edge. -/
theorem I25₆_eq (d : TwoDualizableData A) :
    I25₆ d = swapA25 d ≪≫ whiskerLeftIso ((runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫
      (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual)) ≫
      (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) (εa25 d).symm := by
  rw [← compNat_conj_last, ← compNat_conj_last,
    show (εa25 d).symm = tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (e8Ins d))
      (tensorIdLeft A d.dual (𝟙 (d.dual ⊗ A)) ≪≫ (tensorFun B).mapId (A ⊗ d.dual, d.dual ⊗ A)))).symm from
      (tlWhisk_symm _ _).symm,
    ← tlComp₂₂_eq_whiskerNatLeft, ← tlComp₂₂_whiskerLeft, Iso.trans_assoc, ← whiskerLeftIso_trans',
    map₂Iso_prod_trans_right, Iso.trans_symm, tensorIdRight, Iso.self_symm_id_assoc, tensorIdLeft,
    assocNat_conj_snd_symm, tlComp₂₂_whiskerRight, ← compNat_conj_middle, tlWhisk_symm,
    assocNat_conj_snd_symm, compNat_conj_first, ← compNat_conj_middle, tlComp₂₂_eq_whiskerNatLeft]
  rfl

/-- `ρ25` is the lift of the regroup `srcRegroup` with the left unitor, the identity of `R` fixed. -/
theorem ρ25_eq (d : TwoDualizableData A) :
    ρ25 d = tlComp₂₂ A ((srcRegroup d.evDual d.dual (A ⊗ d.dual)).symm ≪≫ (λ_ _).symm) ≪≫
      whiskerRightIso (tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))) (𝟙 A ⊗ₘ e8InsOn d (d.dual ⊗ (A ⊗ d.dual))) := by
  simp only [ρ25, tlComp₂₂, tlComp₁₂, tlWhisk_trans, Iso.trans_symm, Iso.symm_symm_eq, ← tlWhisk_symm,
    Iso.trans_assoc]
  rw [tlWhisk_lunitInv_tensorLeftComp]

/-- `J25₂` as the double inverse. -/
theorem J25₂_eq (d : TwoDualizableData A) :
    J25₂ d = (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ t25 d)).symm).symm := by
  rw [← tlComp₂₂_symm, Iso.symm_symm_eq]

/-- Brick 4's letter 7 (`srcAcrossL7`) is the interchange of `ins` with `a_{A,A*,T}` followed by the regroup, with the
letter coherence `κfg25` and the identity fix `εa25` (the regroup hexagon at `t = a_{A,A*,T}`, `srcRegroup_isModif_rest`). -/
theorem srcAcrossL7_eq25 (d : TwoDualizableData A) :
    srcAcrossL7 d (d.dual ⊗ A) =
      whiskerRightIso (εa25 d) (L7g25 d) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ (e8Ins d ⊗ₘ 𝟙 ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)))) (κfg25 d).symm ≪≫
        tlComp₂₂ A (compNat (blockInterchange (e8Ins d) (assoc A d.dual (d.dual ⊗ A))).symm
          ((srcRegroup d.evDual d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ (λ_ _).symm)) ≪≫
        whiskerRightIso (tlWhisk A (ρ_ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))
          (𝟙 A ⊗ₘ e8InsOn d (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) := by
  rw [show tlWhisk A (ρ_ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))) =
      (tlWhisk A (ρ_ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))).symm).symm by
      rw [← tlWhisk_symm, Iso.symm_symm_eq],
    show (κfg25 d).symm = tlWhisk A (compNat (slotKappa d.dual (A ⊗ d.dual) (assoc A d.dual (d.dual ⊗ A)))
      (whiskerNatLeft (𝟙 d.dual) (slotKappa A d.dual (assoc A d.dual (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)))
        (tensorLeftComp d.dual (assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)))
          (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))).symm from (tlWhisk_symm _ _).symm,
    ← tlComp₂₂_conj_letters, ← tlComp₂₂_whiskerRight, srcAcrossL7, ← tlComp₂₂_symm]
  simp only [tlComp₂₂, Iso.symm_self_id_assoc]
  rw [tlWhisk_trans_assoc]
  refine congrArg (fun Z => tensorLeftComp A _ _ ≪≫ (tlWhisk A Z ≪≫ (tensorLeftComp A _ _).symm)) ?_
  rw [IsModif.conj_eq (srcRegroup_isModif_rest d.evDual d.dual (assoc A d.dual (d.dual ⊗ A)))]
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.iso, compNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom,
    id_whiskerRight, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
    inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc]
  conv_rhs => rw [← whisker_exchange_assoc]
  bicategory

/-- The constructed slot event of the regroup group at the grown word's last letter (the un-nesting form). -/
abbrev τ25ρc' (d : TwoDualizableData A) :=
  whiskerLeftIso ((runitInv (A ⊗ ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (A ⊗ d.dual))) ≫
      (𝟙 (A ⊗ ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual)) ≫
      (assoc A ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫
        (𝟙 A ⊗ₘ assoc (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) (d.dual ⊗ A)))) (κfg25 d).symm ≪≫
    whiskerRightIso (unnestEdge A ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (A ⊗ d.dual)) d.evDual
        (assoc (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) (d.dual ⊗ A)))
      (𝟙 A ⊗ₘ ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ assoc A d.dual (d.dual ⊗ A)) ≫
        srcNest d.dual A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≪≫
    whiskerNatLeft (𝟙 A)
      (whiskerRightIso (α_ _ _ _ ≪≫ (topInsertUnnest' (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) d.evDual).symm)
          ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ assoc A d.dual (d.dual ⊗ A)) ≫
            srcNest d.dual A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≪≫
        (α_ (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ riZ25 d) (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ assoc A d.dual (d.dual ⊗ A))
          (srcNest d.dual A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫
        whiskerRightIso (tlComp₁₂ (d.dual ⊗ (A ⊗ d.dual)) (split25 d)).symm
          (srcNest d.dual A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≪≫
        compNat (slotKappa d.dual (A ⊗ d.dual) (t25 d)) (whiskerNatLeft (𝟙 d.dual) (slotKappa A d.dual (t25 d))))

/-- The constructed slot event of the regroup group at the trivial letter (the un-nesting form). -/
abbrev τ25ρc (d : TwoDualizableData A) :=
  whiskerLeftIso ((runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual)) ≫
      (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A))))
      (tlWhisk A (ρ_ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))).symm ≪≫
    (whiskerRightIso (unnestEdge A (d.dual ⊗ (A ⊗ d.dual)) d.evDual (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)))
        (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)) ≫ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≪≫
      whiskerNatLeft (𝟙 A)
        (whiskerRightIso (α_ _ _ _ ≪≫ (topInsertUnnest' d.dual (A ⊗ d.dual) d.evDual).symm)
            ((𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)) ≫ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≪≫
          (α_ (𝟙 d.dual ⊗ₘ riZ25 d) (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))
            (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))).symm ≪≫
          whiskerRightIso (tlComp₁₂ d.dual (split25 d)).symm (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≪≫
          idNat (𝟙 d.dual ⊗ₘ t25 d))) ≪≫
    whiskerRightIso (tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ t25 d))

/-- **The sub-hexagon of the regrouping (the post-crossing end)** with the constructed slot events. -/
theorem hex25ρc (d : TwoDualizableData A) :
    whiskerRightIso (I25₆ d).symm (L7g25 d) ≪≫ squarePaste (ρ25 d) (τ25ρc' d) =
      squarePaste (τ25ρc d) (srcAcrossL7 d (d.dual ⊗ A)) ≪≫
        whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (J25₂ d) := by
  have H₀ := srcRegroup_hex_bi d.evDual d.dual (t25 d)
  rw [← Iso.symm_symm_eq (blockInterchange (e8Ins d) (t25 d)),
    ← swapTransport_blockInterchange_split (e8Ins d) (split25 d),
    ← Iso.symm_symm_eq (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ t25 d))] at H₀
  have hZ := hex_shift_b _ _ _ _ H₀
  have hW := hex_conj_events' (α_ _ _ _ ≪≫ (topInsertUnnest' d.dual (A ⊗ d.dual) d.evDual).symm) (Iso.refl _)
    (α_ _ _ _ ≪≫ (topInsertUnnest' (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) d.evDual).symm) (Iso.refl _) hZ
  rw [blockInterchange_rightIns_conj] at hW
  have hA₀ := tlComp₂₂_squarePaste_comm A hW
  have hA := hex_conj_events'
    (unnestEdge A (d.dual ⊗ (A ⊗ d.dual)) d.evDual (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A))) (Iso.refl _)
    (unnestEdge A ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (A ⊗ d.dual)) d.evDual
      (assoc (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) (d.dual ⊗ A))) (Iso.refl _) hA₀
  rw [← IsModif.conj_eq (tlComp₂₂_srcBottomPastR_isModif A d.evDual (e8Ins d ⊗ₘ 𝟙 (A ⊗ d.dual))
    (assocNat (e8Ins d) (𝟙 (A ⊗ d.dual)) (𝟙 (d.dual ⊗ A)) ≪≫
      whiskerLeftIso _ (tensorIdRight (e8Ins d) (A ⊗ d.dual) (d.dual ⊗ A))))] at hA
  have hL := hex_conj_letters (tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))) (Iso.refl _)
    (tlWhisk A (ρ_ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))) (κfg25 d) hA
  have hE := hex_conj_events (Iso.refl _) (εa25 d) hL
  clear H₀ hZ hW hA₀ hA hL
  simp only [whiskerLeftIso_refl', whiskerRightIso_refl', Iso.refl_symm, Iso.trans_refl, Iso.refl_trans] at hE
  rw [I25₆_eq, ρ25_eq, srcAcrossL7_eq25, J25₂_eq]
  exact hE

end

end Cattrace.TwoDualizableData
