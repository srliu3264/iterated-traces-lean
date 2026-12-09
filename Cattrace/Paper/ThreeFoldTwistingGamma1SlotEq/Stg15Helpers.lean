import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.BricksB
import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageAcrossTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UpperOpenRegroup
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossAboveNat

/-!
# `lem_3_fold_twisting_gamma1_eq_slot`, side (B): the helpers of the stage square `g1eBStg15` (G2)

The cells of the side-B stage square of step 15 (`EqStepsB15.g1eBStg15`: the closed slot `T*_A ⊗ U` carried across the
crossing `G2a` by `slotAcrossCrossW` and opened by `conjSlotOpen`/`upperTriangleOpen` on both sides, against the walk bricks
`g1eBSrcWAcross1` and `sinkAcrossCrossAbove`), as a chain of modifications (`IsModif`):

1. the slot cell `boxThroughBraid` through `slotAcrossCrossW_natural` (`stg15_step1`), the box `T*` opened in the slot
   against the crossing template `stg15_wX` (`slotAcrossCrossW_box_isModif`), the re-association `ρ : T* ⟶ E*-half ⊙ C*-half`
   and the split of the transport (`IsModif.of_transport_natural`, `IsModif.of_transport_comp`) — `stg15_steps1to4`;
2. the two bricks as the half-transports `stg15_Tr` conjugated by their regroupings (`stg15_srcW_eq'`: `g1eBSrcWAcross1⁻¹`
   with the unmerge `stg15_Unmerge`; `stg15_sinkAbove_eq'`: `sinkAcrossCrossAbove` through `SinkCrossAboveNat`'s
   `pairCrossNatR`, its rebr identified by `rebr_eq_cell` as `stg15_coh ≪≫ stg15_Unmerge⁻¹`), pasted by `paste_dict` —
   `stg15_step5`;
3. the opened letters on either side identified with the openings (`stg15_T`, `stg15_S`): `upperTriangleOpen_eq_regroup`
   at the rests `A ⊗ T` and `T`, the `Obj.homComp`/`tensorIdRight` dictionaries and the pseudofunctor unnestings of
   `StageAcrossTools`;
4. the whole as the modification `stg15_core_modif`, from which `g1eBStg15` follows by `IsModif.inv_square`,
   `tlComp_lift_split` and `split_rest_of`.

All names are prefixed `stg15_`. Imports beyond `EqStepsB15`'s closure: `SlotUnitForms.StageAcrossTools`,
`SlotUnitForms.UpperOpenRegroup`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option maxHeartbeats 1000000

section Probe

/-- The rest strand of step 15. -/
abbrev stg15_T (d : TwoDualizableData A) : B := d.dual ⊗ (d.dual ⊗ A)

/-- The template of the crossing `G2a` at step 15, hole = the strand `A` inside the pair, X's bracketing. -/
abbrev stg15_wX (d : TwoDualizableData A) :
    Word (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some (stg15_T d))))))
      (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some (stg15_T d)))))) :=
  Word.comp (Word.comp (Word.comp
      (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) (Obj.atom (some (stg15_T d)))))
      (Word.assocInv (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom none)) (Obj.atom (some (stg15_T d)))))
      (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom none))) (Obj.atom (some (stg15_T d)))))
    (Word.comp (Word.assoc (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom none)) (Obj.atom (some A)) (Obj.atom (some (stg15_T d))))
      (Word.assoc (Obj.atom (some d.dual)) (Obj.atom none) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some (stg15_T d))))))

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

end Probe

section Chain

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The conjugated slot content at `Z₁`. -/
abbrev stg15_Zc (d : TwoDualizableData A) : d.dual ⊗ A ⟶ d.dual ⊗ A := braid d.dual A ≫ gamma1SlotZ1 d ≫ braid A d.dual

/-- The two halves of the box `T*`: the source `E*_8` on the strand `A` and the sink `C*_7`. -/
abbrev stg15_X₂ (d : TwoDualizableData A) : A ⟶ A ⊗ (d.dual ⊗ A) := srcAtR d.evDual A
abbrev stg15_C7 (d : TwoDualizableData A) : A ⊗ (d.dual ⊗ A) ⟶ A :=
  assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A

/-- `T* = E*-half ⊙ C*-half` up to the associators of the bicategory. -/
abbrev stg15_ρ (d : TwoDualizableData A) : d.TStar ⟶ stg15_X₂ d ≫ stg15_C7 d :=
  (α_ _ _ _).hom ≫ (α_ _ _ _).hom

/-- The source and target objects of the crossing template. -/
abbrev stg15_s (d : TwoDualizableData A) : Obj (Option B) :=
  Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom none) (Obj.atom (some (stg15_T d)))))
abbrev stg15_t (d : TwoDualizableData A) : Obj (Option B) :=
  Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom none) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some (stg15_T d)))))

theorem stg15_σ₀_eq : (Iso.refl _ ≪⊗≫ slotAcrossCrossW A (stg15_Zc d) (stg15_T d) ≪⊗≫ Iso.refl _ :
    (𝟙 A ⊗ₘ (assocInv d.dual A (stg15_T d) ≫ (stg15_Zc d ⊗ₘ 𝟙 (stg15_T d)) ≫ assoc d.dual A (stg15_T d))) ≫
      ((((𝟙 A ⊗ₘ assocInv d.dual A (stg15_T d)) ≫ assocInv A (d.dual ⊗ A) (stg15_T d)) ≫ (braid A (d.dual ⊗ A) ⊗ₘ 𝟙 (stg15_T d))) ≫ (assoc (d.dual ⊗ A) A (stg15_T d) ≫ assoc d.dual A (A ⊗ stg15_T d))) ≅
    ((((𝟙 A ⊗ₘ assocInv d.dual A (stg15_T d)) ≫ assocInv A (d.dual ⊗ A) (stg15_T d)) ≫ (braid A (d.dual ⊗ A) ⊗ₘ 𝟙 (stg15_T d))) ≫ (assoc (d.dual ⊗ A) A (stg15_T d) ≫ assoc d.dual A (A ⊗ stg15_T d))) ≫
      (assocInv d.dual A (A ⊗ stg15_T d) ≫ (stg15_Zc d ⊗ₘ 𝟙 (A ⊗ stg15_T d)) ≫ assoc d.dual A (A ⊗ stg15_T d))) =
    slotAcrossCrossW A (stg15_Zc d) (stg15_T d) := by
  ext; simp [bicategoricalIsoComp]

/-- **Step 1**: `boxThroughBraid` inside the slot is a modification between the slot squares across `G2a`
(`slotAcrossCrossW_natural`). -/
theorem stg15_step1 :
    IsModif (slotAcrossCrossW A (stg15_Zc d) (stg15_T d)).symm
      (slotAcrossCrossW A (𝟙 d.dual ⊗ₘ d.TStar) (stg15_T d)).symm
      (slotIso (boxThroughBraid d.TStar) (A ⊗ stg15_T d)).hom
      (tlWhisk A (slotIso (boxThroughBraid d.TStar) (stg15_T d))).hom := by
  apply IsModif.of_inv_square
  simp only [Iso.symm_inv]
  have h := slotAcrossCrossW_natural (y₁ := d.dual) (y₂ := A) (z := A) (T := stg15_T d) (boxThroughBraid d.TStar).hom
  simpa only [slotIso_hom_eq_slotCell, slotCell, slotBlockMap, tlWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom] using h

end Chain

section SrcDict

variable (d : TwoDualizableData A)

/-- The first letter of `srcAcrossWR` (`g1eBSrcWAcross1`): the regrouping of `E*_8` with the first letter of the grown
crossing, then the first letter `U_A ⊗ a•_{(U, E*, U)}` of the transport. -/
theorem stg15_srcWR1_eq :
    srcAcrossWR1 d A d.dual A (stg15_T d) =
      whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ srcAt d.evDual (stg15_T d))))
          (tensorLeftComp A (𝟙 d.dual ⊗ₘ srcNestInv A d.dual A (stg15_T d))
            (assocInv d.dual (A ⊗ (d.dual ⊗ A)) (stg15_T d))).symm ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (tlComp₂₁ A (tlComp₂₁ d.dual (srcRegroupRInv d.evDual A (stg15_T d)).symm))
          (𝟙 A ⊗ₘ assocInv d.dual (A ⊗ (d.dual ⊗ A)) (stg15_T d)) ≪≫
        whiskerNatLeft (𝟙 A) (assocInvNat (𝟙 d.dual) (stg15_X₂ d) (𝟙 (stg15_T d))) := by
  rw [show srcAcrossWR1 d A d.dual A (stg15_T d) =
      tlComp₂₂ A (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₁ d.dual (srcRegroupRInv d.evDual A (stg15_T d)).symm)
          (assocInv d.dual (A ⊗ (d.dual ⊗ A)) (stg15_T d))) ≪≫ assocInvNat (𝟙 d.dual) (srcAtR d.evDual A) (𝟙 (stg15_T d)))
      from by unfold srcAcrossWR1; rw [Iso.trans_assoc]]
  rw [tlComp₂₂_trans, tlComp₂₂_front_merge, tlComp₂₂_eq_whiskerNatLeft]
  simp only [Iso.trans_assoc]

/-- The last letter of `srcAcrossWR`: the last letter `a_{(U, E*, U ⊗ U)}` of the transport, the unit constraint on the
grown box, and the regrouping of `E*_8` onto `A ⊗ T`. -/
theorem stg15_srcWR7_eq :
    srcAcrossWR7 d A d.dual A (stg15_T d) =
      (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocNat (𝟙 d.dual) (stg15_X₂ d) (𝟙 A ⊗ₘ 𝟙 (stg15_T d)))
          (𝟙 d.dual ⊗ₘ srcNest A d.dual A (A ⊗ stg15_T d)) ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso (assoc d.dual A (A ⊗ stg15_T d))
          (whiskerRightIso (tlWhisk d.dual (tensorIdRight (stg15_X₂ d) A (stg15_T d)))
              (𝟙 d.dual ⊗ₘ srcNest A d.dual A (A ⊗ stg15_T d)) ≪≫
            tlComp₂₁ d.dual (srcRegroupR d.evDual A (A ⊗ stg15_T d)).symm) := by
  ext
  simp only [srcAcrossWR7, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ ((tensorIdRight (𝟙 d.dual ⊗ₘ srcAtR d.evDual A) A (stg15_T d)).hom ▷
          assoc d.dual (A ⊗ (d.dual ⊗ A)) (A ⊗ stg15_T d) ≫ (assocNat (𝟙 d.dual) (srcAtR d.evDual A) (𝟙 (A ⊗ stg15_T d))).hom) ▷
          (𝟙 d.dual ⊗ₘ srcNest A d.dual A (A ⊗ stg15_T d)) ⊗≫
        assoc d.dual A (A ⊗ stg15_T d) ◁ (tlComp₂₁ d.dual (srcRegroupR d.evDual A (A ⊗ stg15_T d)).symm).hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((assocNat (𝟙 d.dual) (srcAtR d.evDual A) (𝟙 A ⊗ₘ 𝟙 (stg15_T d))).hom ≫
          assoc d.dual A (A ⊗ stg15_T d) ◁ (tlWhisk d.dual (tensorIdRight (srcAtR d.evDual A) A (stg15_T d))).hom) ▷
          (𝟙 d.dual ⊗ₘ srcNest A d.dual A (A ⊗ stg15_T d)) ⊗≫
        assoc d.dual A (A ⊗ stg15_T d) ◁ (tlComp₂₁ d.dual (srcRegroupR d.evDual A (A ⊗ stg15_T d)).symm).hom := by
        rw [sacw_assocNat_tensorIdRight]
    _ = _ := by bicategory

/-- The transport along `stg15_wX` as its explicit five-letter `compNat` chain. -/
abbrev stg15_Tr {X X' : B} (f : X ⟶ X') :=
  compNat (compNat (compNat (whiskerNatLeft (𝟙 A) (assocInvNat (𝟙 d.dual) f (𝟙 (stg15_T d))))
        (assocInvNat (𝟙 A) (𝟙 d.dual ⊗ₘ f) (𝟙 (stg15_T d)))) (whiskerNatRight (braidNat (𝟙 A) (𝟙 d.dual ⊗ₘ f)) (𝟙 (stg15_T d))))
    (compNat (assocNat (𝟙 d.dual ⊗ₘ f) (𝟙 A) (𝟙 (stg15_T d))) (assocNat (𝟙 d.dual) f (𝟙 A ⊗ₘ 𝟙 (stg15_T d))))

theorem stg15_Tr_eq {X X' : B} (f : X ⟶ X') : Word.transport f (stg15_wX d) = stg15_Tr d f := rfl

/-- The right-nested pair-crossing square of the brick is the left-nested transport along `stg15_wX`, up to the
associators between the two bracketings of the crossing. -/
theorem stg15_pairCrossNatR_eq_transport {X X' : B} (f : X ⟶ X') :
    pairCrossNatR (𝟙 A) (𝟙 d.dual) f (𝟙 (stg15_T d)) =
      whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (f ⊗ₘ 𝟙 (stg15_T d)))) ((α_ _ _ _).symm ≪≫ (α_ _ _ _).symm) ≪≫ stg15_Tr d f ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ α_ _ _ _) (𝟙 d.dual ⊗ₘ (f ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (stg15_T d)))) := by
  ext
  simp only [pairCrossNatR, stg15_Tr, compNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc]
  bicategory

/-- **The sink brick with the left-nested transport**: `sinkAcrossCrossAbove` with its transport read along `stg15_wX`
(`stg15_pairCrossNatR_eq_transport`), the regrouping cells and the bookkeeping `rebr` unchanged. -/
theorem stg15_sinkAbove_eq :
    sinkAcrossCrossAbove A d.dual d.coevDual A (stg15_T d) =
      whiskerRightIso (tlWhisk A (tlWhisk d.dual (sinkRegroup d.coevDual A (stg15_T d)) ≪≫
          (tensorLeftComp d.dual ((𝟙 A ⊗ₘ assocInv d.dual A (stg15_T d)) ≫ assocInv A (d.dual ⊗ A) (stg15_T d))
            (stg15_C7 d ⊗ₘ 𝟙 (stg15_T d))).symm) ≪≫
          (tensorLeftComp A (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ assocInv d.dual A (stg15_T d)) ≫ assocInv A (d.dual ⊗ A) (stg15_T d)))
            (𝟙 d.dual ⊗ₘ (stg15_C7 d ⊗ₘ 𝟙 (stg15_T d)))).symm)
        ((((𝟙 A ⊗ₘ assocInv d.dual A (stg15_T d)) ≫ assocInv A (d.dual ⊗ A) (stg15_T d)) ≫
          (braid A (d.dual ⊗ A) ⊗ₘ 𝟙 (stg15_T d))) ≫ (assoc (d.dual ⊗ A) A (stg15_T d) ≫ assoc d.dual A (A ⊗ stg15_T d))) ≪⊗≫
      whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ assocInv d.dual A (stg15_T d)) ≫ assocInv A (d.dual ⊗ A) (stg15_T d))))
        (stg15_Tr d (stg15_C7 d)) ≪⊗≫
      whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ assocInv d.dual A (stg15_T d)) ≫ assocInv A (d.dual ⊗ A) (stg15_T d))))
        (whiskerLeftIso ((((𝟙 A ⊗ₘ assocInv d.dual (A ⊗ (d.dual ⊗ A)) (stg15_T d)) ≫
              assocInv A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) (stg15_T d)) ≫ (braid A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ⊗ₘ 𝟙 (stg15_T d))) ≫
            (assoc (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) A (stg15_T d) ≫ assoc d.dual (A ⊗ (d.dual ⊗ A)) (A ⊗ stg15_T d)))
          (tlWhisk d.dual (tensorIdRight (stg15_C7 d) A (stg15_T d) ≪≫ sinkUnregroup d.coevDual A (A ⊗ stg15_T d)) ≪≫
            (tensorLeftComp d.dual (assoc A (d.dual ⊗ A) (A ⊗ stg15_T d) ≫ (𝟙 A ⊗ₘ assoc d.dual A (A ⊗ stg15_T d)))
              (assocInv A d.dual (A ⊗ (A ⊗ stg15_T d)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (A ⊗ stg15_T d))) ≫
                lunit (A ⊗ (A ⊗ stg15_T d)))).symm)) ≪⊗≫
      whiskerRightIso (sinkAcrossCrossAboveRebr A d.dual A d.dual A (stg15_T d))
        (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (A ⊗ stg15_T d)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (A ⊗ stg15_T d))) ≫
          lunit (A ⊗ (A ⊗ stg15_T d)))) ≪⊗≫ Iso.refl _ := by
  unfold sinkAcrossCrossAbove
  rw [sinkAcrossCrossAboveTr_pairCrossNatR, stg15_pairCrossNatR_eq_transport]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, 
    
    Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- **The source brick as a conjugate of the transport of `E*`**: `g1eBSrcWAcross1⁻¹` is the regrouping of `E*_8` with the
first letter of the grown crossing, the transport of `E*` along `G2a` with the idle regrouping `Φ` behind, and the
regrouping of the grown box onto `A ⊗ T`. -/
theorem stg15_srcW_eq (M N P : A ⟶ A) :
    (g1eBSrcWAcross1 d M N P).symm =
      whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ srcAt d.evDual (stg15_T d))))
          (whiskerRightIso (whiskerRightIso (whiskerRightIso
              (tensorLeftComp A (𝟙 d.dual ⊗ₘ srcNestInv A d.dual A (stg15_T d))
                (assocInv d.dual (A ⊗ (d.dual ⊗ A)) (stg15_T d))).symm _) _) _ ≪≫ ⊗𝟙) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (tlComp₂₁ A (tlComp₂₁ d.dual (srcRegroupRInv d.evDual A (stg15_T d)).symm)) _ ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (stg15_Tr d (stg15_X₂ d)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (whiskerRightIso (tlWhisk d.dual (tensorIdRight (stg15_X₂ d) A (stg15_T d))) _ ≪≫
          tlComp₂₁ d.dual (srcRegroupR d.evDual A (A ⊗ stg15_T d)).symm) := by
  rw [show g1eBSrcWAcross1 d M N P = srcAcrossCore (srcAcrossWR1 d A d.dual A (stg15_T d)) (srcAcrossWR7 d A d.dual A (stg15_T d))
    from rfl, stg15_srcWR1_eq, stg15_srcWR7_eq]
  ext
  simp only [srcAcrossCore, stg15_Tr, compNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, 
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.refl_hom, 
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end SrcDict

section Step5

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The letters of the grown crossing (after `E*_8`). -/
abbrev stg15_reg₀ (d : TwoDualizableData A) : d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ stg15_T d))) ⟶ d.dual ⊗ ((A ⊗ (d.dual ⊗ A)) ⊗ stg15_T d) :=
  𝟙 d.dual ⊗ₘ srcNestInv A d.dual A (stg15_T d)
abbrev stg15_regA (d : TwoDualizableData A) := 𝟙 A ⊗ₘ stg15_reg₀ d
abbrev stg15_reg' (d : TwoDualizableData A) := 𝟙 d.dual ⊗ₘ srcNest A d.dual A (A ⊗ stg15_T d)
abbrev stg15_E₁ (d : TwoDualizableData A) := 𝟙 A ⊗ₘ assocInv d.dual (A ⊗ (d.dual ⊗ A)) (stg15_T d)
abbrev stg15_aI₁' (d : TwoDualizableData A) := assocInv A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) (stg15_T d)
abbrev stg15_bT₁ (d : TwoDualizableData A) := braid A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ⊗ₘ 𝟙 (stg15_T d)
abbrev stg15_a₁ (d : TwoDualizableData A) := assoc (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) A (stg15_T d)
abbrev stg15_a₁'' (d : TwoDualizableData A) := assoc d.dual (A ⊗ (d.dual ⊗ A)) (A ⊗ stg15_T d)
/-- The grown crossing in the bracketing of the generated words. -/
abbrev stg15_Xafter (d : TwoDualizableData A) :=
  ((stg15_E₁ d ≫ stg15_aI₁' d) ≫ stg15_bT₁ d) ≫ (stg15_a₁ d ≫ stg15_a₁'' d)

/-- The crossing after the carry with the regroupings merged into its first and last letters (`X₁`), unmerged. -/
noncomputable def stg15_Unmerge :
    (((𝟙 A ⊗ₘ (stg15_reg₀ d ≫ assocInv d.dual (A ⊗ (d.dual ⊗ A)) (stg15_T d))) ≫ stg15_aI₁' d) ≫ stg15_bT₁ d) ≫
        (stg15_a₁ d ≫ (stg15_a₁'' d ≫ stg15_reg' d)) ≅
      stg15_regA d ≫ (stg15_Xafter d ≫ stg15_reg' d) :=
  whiskerRightIso (whiskerRightIso (whiskerRightIso
      (tensorLeftComp A (stg15_reg₀ d) (assocInv d.dual (A ⊗ (d.dual ⊗ A)) (stg15_T d))).symm (stg15_aI₁' d)) (stg15_bT₁ d))
    (stg15_a₁ d ≫ (stg15_a₁'' d ≫ stg15_reg' d)) ≪≫
  whiskerRightIso (whiskerRightIso (α_ (stg15_regA d) (stg15_E₁ d) (stg15_aI₁' d)) (stg15_bT₁ d) ≪≫
    α_ (stg15_regA d) (stg15_E₁ d ≫ stg15_aI₁' d) (stg15_bT₁ d)) (stg15_a₁ d ≫ (stg15_a₁'' d ≫ stg15_reg' d)) ≪≫
  α_ _ _ _ ≪≫
  whiskerLeftIso (stg15_regA d) (whiskerLeftIso _ (α_ (stg15_a₁ d) (stg15_a₁'' d) (stg15_reg' d)).symm ≪≫
    (α_ _ (stg15_a₁ d ≫ stg15_a₁'' d) (stg15_reg' d)).symm)

/-- `g1eBSrcWAcross1⁻¹` with the unmerge written out (`stg15_srcW_eq`). -/
theorem stg15_srcW_eq' :
    (g1eBSrcWAcross1 d M N P).symm =
      whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ srcAt d.evDual (stg15_T d)))) (stg15_Unmerge d) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (tlComp₂₁ A (tlComp₂₁ d.dual (srcRegroupRInv d.evDual A (stg15_T d)).symm)) _ ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (stg15_Tr d (stg15_X₂ d)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (whiskerRightIso (tlWhisk d.dual (tensorIdRight (stg15_X₂ d) A (stg15_T d))) _ ≪≫
          tlComp₂₁ d.dual (srcRegroupR d.evDual A (A ⊗ stg15_T d)).symm) := by
  rw [stg15_srcW_eq]
  ext
  simp only [stg15_Unmerge, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.refl_hom, 
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- The letters of the grown crossing as coherence words (atoms `A`, `A*`, `T`). -/
abbrev stg15_regw (d : TwoDualizableData A) : Word (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom (stg15_T d)))))
    (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom (stg15_T d))) :=
  Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom (stg15_T d))))
    (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom (stg15_T d)))
abbrev stg15_regAw (d : TwoDualizableData A) := Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (stg15_regw d))
abbrev stg15_aI₁w₀ (d : TwoDualizableData A) :=
  Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom (stg15_T d))
abbrev stg15_E₁w (d : TwoDualizableData A) := Word.whiskerL (Obj.atom A) (stg15_aI₁w₀ d)
abbrev stg15_aI₁'w (d : TwoDualizableData A) :=
  Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Obj.atom (stg15_T d))
abbrev stg15_bT₁w (d : TwoDualizableData A) :=
  Word.whiskerR (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Obj.atom (stg15_T d))
abbrev stg15_a₁w (d : TwoDualizableData A) :=
  Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Obj.atom A) (Obj.atom (stg15_T d))
abbrev stg15_a₁''w (d : TwoDualizableData A) :=
  Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.tensor (Obj.atom A) (Obj.atom (stg15_T d)))
abbrev stg15_reg'w (d : TwoDualizableData A) :=
  Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom A) (Obj.atom (stg15_T d))))
    (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom (stg15_T d))))))
abbrev stg15_Xafterw (d : TwoDualizableData A) :=
  Word.comp (Word.comp (Word.comp (stg15_E₁w d) (stg15_aI₁'w d)) (stg15_bT₁w d)) (Word.comp (stg15_a₁w d) (stg15_a₁''w d))
abbrev stg15_X₁w (d : TwoDualizableData A) :=
  Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.whiskerL (Obj.atom d.dual) (stg15_regw d)) (stg15_aI₁w₀ d)))
    (stg15_aI₁'w d)) (stg15_bT₁w d)) (Word.comp (stg15_a₁w d) (Word.comp (stg15_a₁''w d) (stg15_reg'w d)))

/-- The unmerge as a coherence cell. -/
noncomputable def stg15_UnmergeCell : Cell (stg15_X₁w d) (Word.comp (stg15_regAw d) (Word.comp (stg15_Xafterw d) (stg15_reg'w d))) :=
  Cell.trans (Cell.compR (Cell.compR (Cell.compR (Cell.symm (Cell.whiskerLComp (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (stg15_regw d)) (stg15_aI₁w₀ d)))
        (stg15_aI₁'w d)) (stg15_bT₁w d)) (Word.comp (stg15_a₁w d) (Word.comp (stg15_a₁''w d) (stg15_reg'w d))))
    (Cell.trans (Cell.compR (Cell.trans (Cell.compR (Cell.compAssoc (stg15_regAw d) (stg15_E₁w d) (stg15_aI₁'w d)) (stg15_bT₁w d))
        (Cell.compAssoc (stg15_regAw d) (Word.comp (stg15_E₁w d) (stg15_aI₁'w d)) (stg15_bT₁w d)))
        (Word.comp (stg15_a₁w d) (Word.comp (stg15_a₁''w d) (stg15_reg'w d))))
      (Cell.trans (Cell.compAssoc (stg15_regAw d) (Word.comp (Word.comp (stg15_E₁w d) (stg15_aI₁'w d)) (stg15_bT₁w d))
          (Word.comp (stg15_a₁w d) (Word.comp (stg15_a₁''w d) (stg15_reg'w d))))
        (Cell.compL (stg15_regAw d)
          (Cell.trans (Cell.compL (Word.comp (Word.comp (stg15_E₁w d) (stg15_aI₁'w d)) (stg15_bT₁w d))
              (Cell.symm (Cell.compAssoc (stg15_a₁w d) (stg15_a₁''w d) (stg15_reg'w d))))
            (Cell.symm (Cell.compAssoc (Word.comp (Word.comp (stg15_E₁w d) (stg15_aI₁'w d)) (stg15_bT₁w d))
              (Word.comp (stg15_a₁w d) (stg15_a₁''w d)) (stg15_reg'w d)))))))

/-- The rebracketing of the grown crossing (right-nested to the generated bracketing) as a coherence cell. -/
noncomputable def stg15_CohCell :
    Cell (Word.comp (stg15_regAw d) (Word.comp (Word.comp (stg15_E₁w d) (Word.comp (stg15_aI₁'w d) (Word.comp (stg15_bT₁w d)
        (Word.comp (stg15_a₁w d) (stg15_a₁''w d))))) (stg15_reg'w d)))
      (Word.comp (stg15_regAw d) (Word.comp (stg15_Xafterw d) (stg15_reg'w d))) :=
  Cell.compL (stg15_regAw d) (Cell.compR (Cell.trans
    (Cell.symm (Cell.compAssoc (stg15_E₁w d) (stg15_aI₁'w d) (Word.comp (stg15_bT₁w d) (Word.comp (stg15_a₁w d) (stg15_a₁''w d)))))
    (Cell.symm (Cell.compAssoc (Word.comp (stg15_E₁w d) (stg15_aI₁'w d)) (stg15_bT₁w d) (Word.comp (stg15_a₁w d) (stg15_a₁''w d)))))
    (stg15_reg'w d))

/-- **The brick's `rebr` is the rebracketing of the grown crossing followed by the inverse unmerge** (the bookkeeping
`rebr` identified with an explicit coherence cell). -/
theorem stg15_rebr_eq :
    sinkAcrossCrossAboveRebr A d.dual A d.dual A (stg15_T d) = (stg15_CohCell d).eval ≪≫ (stg15_Unmerge d).symm := by
  unfold sinkAcrossCrossAboveRebr
  erw [rebr_eq_cell (Cell.trans (stg15_CohCell d) (Cell.symm (stg15_UnmergeCell d)))]
  rfl

/-- The letter isos of Step 5: the opened letters against the half-boxes. -/
noncomputable def stg15_φ₁ (d : TwoDualizableData A) :=
  tlComp₂₁ A (tlComp₂₁ d.dual (srcRegroupRInv d.evDual A (stg15_T d)).symm)
noncomputable def stg15_Φc (d : TwoDualizableData A) :=
  tlWhisk A (tlWhisk d.dual (sinkRegroup d.coevDual A (stg15_T d)) ≪≫
      (tensorLeftComp d.dual (srcNestInv A d.dual A (stg15_T d)) (stg15_C7 d ⊗ₘ 𝟙 (stg15_T d))).symm) ≪≫
    (tensorLeftComp A (stg15_reg₀ d) (𝟙 d.dual ⊗ₘ (stg15_C7 d ⊗ₘ 𝟙 (stg15_T d)))).symm
noncomputable def stg15_back (d : TwoDualizableData A) :=
  tlWhisk d.dual (tensorIdRight (stg15_C7 d) A (stg15_T d) ≪≫ sinkUnregroup d.coevDual A (A ⊗ stg15_T d)) ≪≫
    (tensorLeftComp d.dual (srcNest A d.dual A (A ⊗ stg15_T d))
      (assocInv A d.dual (A ⊗ (A ⊗ stg15_T d)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (A ⊗ stg15_T d))) ≫ lunit (A ⊗ (A ⊗ stg15_T d)))).symm
noncomputable def stg15_χ (d : TwoDualizableData A) :=
  whiskerRightIso (tlWhisk d.dual (tensorIdRight (stg15_X₂ d) A (stg15_T d))) (stg15_reg' d) ≪≫
    tlComp₂₁ d.dual (srcRegroupR d.evDual A (A ⊗ stg15_T d)).symm

/-- The rebracketing of the grown crossing, with explicit types. -/
noncomputable def stg15_coh :
    stg15_regA d ≫ ((stg15_E₁ d ≫ (stg15_aI₁' d ≫ (stg15_bT₁ d ≫ (stg15_a₁ d ≫ stg15_a₁'' d)))) ≫ stg15_reg' d) ≅
      stg15_regA d ≫ (stg15_Xafter d ≫ stg15_reg' d) :=
  whiskerLeftIso (stg15_regA d) (whiskerRightIso
    ((α_ (stg15_E₁ d) (stg15_aI₁' d) (stg15_bT₁ d ≫ (stg15_a₁ d ≫ stg15_a₁'' d))).symm ≪≫
      (α_ (stg15_E₁ d ≫ stg15_aI₁' d) (stg15_bT₁ d) (stg15_a₁ d ≫ stg15_a₁'' d)).symm) (stg15_reg' d))

theorem stg15_CohCell_eval : (stg15_CohCell d).eval = stg15_coh d := rfl

/-- The `.hom` of the right-whiskered rebr, read off `stg15_rebr_eq` (stated at the hom level so that the
simp set can use it where the iso-level implicit arguments differ only up to definitional unfolding). -/
theorem stg15_rebr_hom :
    (sinkAcrossCrossAboveRebr A d.dual A d.dual A (stg15_T d)).hom =
      (stg15_regA d ◁ (((α_ (stg15_E₁ d) (stg15_aI₁' d) (stg15_bT₁ d ≫ (stg15_a₁ d ≫ stg15_a₁'' d))).inv ≫
          (α_ (stg15_E₁ d ≫ stg15_aI₁' d) (stg15_bT₁ d) (stg15_a₁ d ≫ stg15_a₁'' d)).inv) ▷ stg15_reg' d)) ≫
        (stg15_Unmerge d).inv := by
  rw [stg15_rebr_eq, stg15_CohCell_eval]; rfl

/-- The sink brick in the shape of `paste_dict`'s `c₀`. -/
theorem stg15_sinkAbove_eq' :
    sinkAcrossCrossAbove A d.dual d.coevDual A (stg15_T d) =
      whiskerRightIso (stg15_Φc d) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (stg15_regA d) (stg15_Tr d (stg15_C7 d)) ≪≫
        whiskerLeftIso (stg15_regA d) (whiskerLeftIso (stg15_Xafter d) (stg15_back d)) ≪≫
        whiskerLeftIso (stg15_regA d) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (stg15_Unmerge d).symm _ := by
  rw [stg15_sinkAbove_eq]
  ext
  simp only [stg15_Φc, stg15_back, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, 
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, 
    
    Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [stg15_rebr_hom]
  dsimp only [stg15_reg₀, stg15_regA, stg15_reg', stg15_Xafter, stg15_E₁, stg15_aI₁', stg15_bT₁, stg15_a₁, stg15_a₁'', srcNestInv,
    srcNest]
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.assoc, comp_whiskerRight,
    whiskerLeft_comp]
  bicategory

/-- **Step 5**: the opened letters are a modification from the pasting of the two half-transports to the pasting of the
two bricks (`paste_dict` at the dictionaries of the two bricks). -/
theorem stg15_step5 :
    IsModif (squarePaste (stg15_Tr d (stg15_X₂ d)) (stg15_Tr d (stg15_C7 d))).symm
      (squarePaste (g1eBSrcWAcross1 d M N P).symm (sinkAcrossCrossAbove A d.dual d.coevDual A (stg15_T d))).symm
      (_ ◁ (stg15_back d).hom ≫ (α_ _ _ _).inv ≫ (stg15_χ d).hom ▷ _)
      ((stg15_φ₁ d).inv ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (stg15_Φc d).inv) := by
  apply IsModif.of_inv_square
  simp only [Iso.symm_inv]
  rw [stg15_srcW_eq', stg15_sinkAbove_eq']
  exact paste_dict (stg15_φ₁ d) (stg15_Φc d) (stg15_Tr d (stg15_C7 d)) (stg15_Tr d (stg15_X₂ d)) (stg15_back d) (stg15_χ d)
    (stg15_Unmerge d)

end Step5

section Step6T

variable (d : TwoDualizableData A)

/-! The 1-cells of the target side (rest `A ⊗ T`). -/
abbrev stg15_AT (d : TwoDualizableData A) : B := A ⊗ stg15_T d
abbrev stg15_Xp (d : TwoDualizableData A) := stg15_X₂ d ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (stg15_T d))
abbrev stg15_Cp (d : TwoDualizableData A) := stg15_C7 d ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (stg15_T d))
abbrev stg15_Xr (d : TwoDualizableData A) := stg15_X₂ d ⊗ₘ 𝟙 (stg15_AT d)
abbrev stg15_sn (d : TwoDualizableData A) := srcNest A d.dual A (stg15_AT d)
abbrev stg15_C7c (d : TwoDualizableData A) :=
  assocInv A d.dual (A ⊗ stg15_AT d) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ stg15_AT d)) ≫ lunit (A ⊗ stg15_AT d)
abbrev stg15_E8c (d : TwoDualizableData A) :=
  𝟙 A ⊗ₘ (lunitInv (stg15_AT d) ≫ (d.evDual ⊗ₘ 𝟙 (stg15_AT d)) ≫ assoc d.dual A (stg15_AT d))

theorem stg15_back_hom :
    (stg15_back d).hom =
      (tensorLeft d.dual).map₂ (tensorIdRight (stg15_C7 d) A (stg15_T d) ≪≫ sinkUnregroup d.coevDual A (stg15_AT d)).hom ≫
        ((tensorLeft d.dual).mapComp (stg15_sn d) (stg15_C7c d)).hom := by
  rw [tensorLeft_mapComp_eq]; rfl

theorem stg15_χ_hom :
    (stg15_χ d).hom =
      (tensorLeft d.dual).map₂ (tensorIdRight (stg15_X₂ d) A (stg15_T d)).hom ▷ (tensorLeft d.dual).map (stg15_sn d) ≫
        ((tensorLeft d.dual).mapComp (stg15_Xr d) (stg15_sn d)).inv ≫
        (tensorLeft d.dual).map₂ (srcRegroupR d.evDual A (stg15_AT d)).inv := by
  rw [tensorLeft_mapComp_eq]; rfl

theorem stg15_hmap :
    Obj.homMap (stg15_ρ d) (stg15_t d) =
      (tensorLeft d.dual).map₂ ((tensorFun B).map₂ (a := (A, A ⊗ stg15_T d)) (b := (A, A ⊗ stg15_T d))
        (stg15_ρ d ×ₘ 𝟙 (𝟙 A ⊗ₘ 𝟙 (stg15_T d)))) := by
  show (tensorLeft d.dual).map₂ (Obj.homMap (stg15_ρ d)
    (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some (stg15_T d)))))) = _
  rw [homMap_hole_pair]
  rfl

theorem stg15_hcomp :
    (Obj.homComp (stg15_X₂ d) (stg15_C7 d) (stg15_t d)).hom =
      (tensorLeft d.dual).map₂ (homCompPair (stg15_X₂ d) (stg15_C7 d) A (stg15_T d)) ≫
        ((tensorLeft d.dual).mapComp (stg15_Xp d) (stg15_Cp d)).hom := by
  have h := congrArg Iso.hom (homComp_strand (stg15_X₂ d) (stg15_C7 d) d.dual
    (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some (stg15_T d))))))
  rw [tlComp₁₂_hom_eq, homComp_hole_pair_hom] at h
  exact h.symm

/-- **Step 6, target side, bare form**: at the rest `A ⊗ T`, the unit constraints, the re-association, the split and
the two regroups are the opening `upperTriangleOpen` (`upperTriangleOpen_eq_regroup`, `sinkUnregroup_eq_srcNestCounit`,
`homCompPair_tensorIdRight`, `tensorIdRight_natural`, two interchanges). -/
theorem stg15_T_bare :
    (tensorIdRight d.TStar A (stg15_T d)).inv ≫
        (tensorFun B).map₂ (a := (A, A ⊗ stg15_T d)) (b := (A, A ⊗ stg15_T d))
            (stg15_ρ d ×ₘ 𝟙 (𝟙 A ⊗ₘ 𝟙 (stg15_T d))) ≫ homCompPair (stg15_X₂ d) (stg15_C7 d) A (stg15_T d) ≫
        stg15_Xp d ◁ (tensorIdRight (stg15_C7 d) A (stg15_T d) ≪≫ sinkUnregroup d.coevDual A (stg15_AT d)).hom ≫
        (α_ (stg15_Xp d) (stg15_sn d) (stg15_C7c d)).inv ≫
        ((tensorIdRight (stg15_X₂ d) A (stg15_T d)).hom ▷ stg15_sn d ≫ (srcRegroupR d.evDual A (stg15_AT d)).inv) ▷
          stg15_C7c d =
      (d.upperTriangleOpen (stg15_AT d)).hom := by
  rw [upperTriangleOpen_eq_regroup, sinkUnregroup_eq_srcNestCounit]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Category.assoc]
  conv_lhs => rw [whiskerLeft_comp]
  simp only [Category.assoc]
  rw [whisker_exchange_assocInv_left, reassoc_of% (homCompPair_tensorIdRight (stg15_X₂ d) (stg15_C7 d) A (stg15_T d)),
    reassoc_of% (tensorIdRight_natural (stg15_ρ d) A (stg15_T d)), Iso.inv_hom_id_assoc]
  congr 2
  simp only [whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assocInv_right]

/-- Step 6, target side, through the pseudofunctor `U_{A*} ⊗ −`. -/
theorem stg15_T_F :
    (tensorLeft d.dual).map₂ (tensorIdRight d.TStar A (stg15_T d)).inv ≫
        (tensorLeft d.dual).map₂ ((tensorFun B).map₂ (a := (A, A ⊗ stg15_T d)) (b := (A, A ⊗ stg15_T d))
            (stg15_ρ d ×ₘ 𝟙 (𝟙 A ⊗ₘ 𝟙 (stg15_T d)))) ≫
        ((tensorLeft d.dual).map₂ (homCompPair (stg15_X₂ d) (stg15_C7 d) A (stg15_T d)) ≫
          ((tensorLeft d.dual).mapComp (stg15_Xp d) (stg15_Cp d)).hom) ≫
        (tensorLeft d.dual).map (stg15_Xp d) ◁
          ((tensorLeft d.dual).map₂ (tensorIdRight (stg15_C7 d) A (stg15_T d) ≪≫
              sinkUnregroup d.coevDual A (stg15_AT d)).hom ≫
            ((tensorLeft d.dual).mapComp (stg15_sn d) (stg15_C7c d)).hom) ≫
        (α_ _ _ _).inv ≫
        ((tensorLeft d.dual).map₂ (tensorIdRight (stg15_X₂ d) A (stg15_T d)).hom ▷ (tensorLeft d.dual).map (stg15_sn d) ≫
            ((tensorLeft d.dual).mapComp (stg15_Xr d) (stg15_sn d)).inv ≫
            (tensorLeft d.dual).map₂ (srcRegroupR d.evDual A (stg15_AT d)).inv) ▷
          (tensorLeft d.dual).map (stg15_C7c d) =
      (tensorLeft d.dual).map₂ (d.upperTriangleOpen (stg15_AT d)).hom ≫
        ((tensorLeft d.dual).mapComp (stg15_E8c d) (stg15_C7c d)).hom := by
  simp only [Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc, pf_unnest_T, ← stg15_T_bare]
  simp only [Category.assoc]

/-- **Step 6, target side**: the opened letters of Steps 1–5 on the `A ⊗ T` side are the opening `dd₀`'s second half. -/
theorem stg15_T_side :
    (tlWhisk d.dual (tensorIdRight d.TStar A (stg15_T d))).inv ≫ Obj.homMap (stg15_ρ d) (stg15_t d) ≫
        (Obj.homComp (stg15_X₂ d) (stg15_C7 d) (stg15_t d)).hom ≫
        (𝟙 d.dual ⊗ₘ stg15_Xp d) ◁ (stg15_back d).hom ≫ (α_ _ _ _).inv ≫ (stg15_χ d).hom ▷ (𝟙 d.dual ⊗ₘ stg15_C7c d) =
      (tlComp₁₂ d.dual (d.upperTriangleOpen (stg15_AT d))).hom := by
  rw [stg15_hmap, stg15_hcomp, stg15_back_hom, stg15_χ_hom, tlComp₁₂_hom_eq]
  exact stg15_T_F d

/-! The 1-cells of the source side (rest `T`). -/
abbrev stg15_Xt (d : TwoDualizableData A) := stg15_X₂ d ⊗ₘ 𝟙 (stg15_T d)
abbrev stg15_Ct (d : TwoDualizableData A) := stg15_C7 d ⊗ₘ 𝟙 (stg15_T d)
abbrev stg15_snT (d : TwoDualizableData A) := srcNest A d.dual A (stg15_T d)
abbrev stg15_snIT (d : TwoDualizableData A) := srcNestInv A d.dual A (stg15_T d)
abbrev stg15_E8t (d : TwoDualizableData A) := 𝟙 A ⊗ₘ srcAt d.evDual (stg15_T d)
abbrev stg15_C7t (d : TwoDualizableData A) :=
  assocInv A d.dual (A ⊗ stg15_T d) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ stg15_T d)) ≫ lunit (A ⊗ stg15_T d)

theorem stg15_φ₁_inv :
    (stg15_φ₁ d).inv =
      (tensorLeft A).map₂ ((tensorLeft d.dual).map₂ (srcRegroupRInv d.evDual A (stg15_T d)).hom ≫
          ((tensorLeft d.dual).mapComp (stg15_E8t d) (stg15_snIT d)).hom) ≫
        ((tensorLeft A).mapComp ((tensorLeft d.dual).map (stg15_E8t d)) ((tensorLeft d.dual).map (stg15_snIT d))).hom := by
  rw [tensorLeft_mapComp_eq, tensorLeft_mapComp_eq]; rfl

theorem stg15_Φc_inv :
    (stg15_Φc d).inv =
      ((tensorLeft A).mapComp ((tensorLeft d.dual).map (stg15_snIT d)) ((tensorLeft d.dual).map (stg15_Ct d))).inv ≫
        (tensorLeft A).map₂ (((tensorLeft d.dual).mapComp (stg15_snIT d) (stg15_Ct d)).inv ≫
          (tensorLeft d.dual).map₂ (sinkRegroup d.coevDual A (stg15_T d)).inv) := by
  rw [tensorLeft_mapComp_eq, tensorLeft_mapComp_eq]; rfl

theorem stg15_hmapS :
    Obj.homMap (stg15_ρ d) (stg15_s d) =
      (tensorLeft A).map₂ ((tensorLeft d.dual).map₂ ((tensorFun B).map₂ (a := (A, stg15_T d)) (b := (A, stg15_T d))
        (stg15_ρ d ×ₘ 𝟙 (𝟙 (stg15_T d))))) := rfl

theorem stg15_hcompS :
    (Obj.homComp (stg15_X₂ d) (stg15_C7 d) (stg15_s d)).hom =
      (tensorLeft A).map₂ ((tensorLeft d.dual).map₂ (tensorRightComp (stg15_X₂ d) (stg15_C7 d) (stg15_T d)).inv ≫
          ((tensorLeft d.dual).mapComp (stg15_Xt d) (stg15_Ct d)).hom) ≫
        ((tensorLeft A).mapComp ((tensorLeft d.dual).map (stg15_Xt d)) ((tensorLeft d.dual).map (stg15_Ct d))).hom := by
  have h1 := congrArg Iso.hom (homComp_strand (stg15_X₂ d) (stg15_C7 d) d.dual
    (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some (stg15_T d)))))
  rw [tlComp₁₂_hom_eq, homComp_hole_rest] at h1
  have h2 := congrArg Iso.hom (homComp_strand (stg15_X₂ d) (stg15_C7 d) A
    (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some (stg15_T d))))))
  rw [tlComp₁₂_hom_eq, ← h1] at h2
  exact h2.symm

/-- **Step 6, source side, bare form**: at the rest `T`, the re-association, the split, `srcRegroupRInv` and
`sinkRegroup⁻¹` are the opening (`upperTriangleOpen_eq_regroup`; the rest is coherence). -/
theorem stg15_S_bare :
    (tensorFun B).map₂ (a := (A, stg15_T d)) (b := (A, stg15_T d)) (stg15_ρ d ×ₘ 𝟙 (𝟙 (stg15_T d))) ≫
        (tensorRightComp (stg15_X₂ d) (stg15_C7 d) (stg15_T d)).inv ≫
        (srcRegroupRInv d.evDual A (stg15_T d)).hom ▷ stg15_Ct d ≫ (α_ (stg15_E8t d) (stg15_snIT d) (stg15_Ct d)).hom ≫
        stg15_E8t d ◁ (sinkRegroup d.coevDual A (stg15_T d)).inv =
      (d.upperTriangleOpen (stg15_T d)).hom := by
  rw [upperTriangleOpen_eq_regroup]
  unfold srcRegroupRInv
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  congr 2
  bicategory

/-- Step 6, source side, through the pseudofunctors `U_A ⊗ −` and `U_{A*} ⊗ −`. -/
theorem stg15_S_F :
    (tensorLeft A).map₂ ((tensorLeft d.dual).map₂ ((tensorFun B).map₂ (a := (A, stg15_T d)) (b := (A, stg15_T d))
        (stg15_ρ d ×ₘ 𝟙 (𝟙 (stg15_T d))))) ≫
      ((tensorLeft A).map₂ ((tensorLeft d.dual).map₂ (tensorRightComp (stg15_X₂ d) (stg15_C7 d) (stg15_T d)).inv ≫
          ((tensorLeft d.dual).mapComp (stg15_Xt d) (stg15_Ct d)).hom) ≫
        ((tensorLeft A).mapComp ((tensorLeft d.dual).map (stg15_Xt d)) ((tensorLeft d.dual).map (stg15_Ct d))).hom) ≫
      ((tensorLeft A).map₂ ((tensorLeft d.dual).map₂ (srcRegroupRInv d.evDual A (stg15_T d)).hom ≫
          ((tensorLeft d.dual).mapComp (stg15_E8t d) (stg15_snIT d)).hom) ≫
        ((tensorLeft A).mapComp ((tensorLeft d.dual).map (stg15_E8t d)) ((tensorLeft d.dual).map (stg15_snIT d))).hom) ▷
        (tensorLeft A).map ((tensorLeft d.dual).map (stg15_Ct d)) ≫
      (α_ _ _ _).hom ≫
      (tensorLeft A).map ((tensorLeft d.dual).map (stg15_E8t d)) ◁
        (((tensorLeft A).mapComp ((tensorLeft d.dual).map (stg15_snIT d)) ((tensorLeft d.dual).map (stg15_Ct d))).inv ≫
          (tensorLeft A).map₂ (((tensorLeft d.dual).mapComp (stg15_snIT d) (stg15_Ct d)).inv ≫
            (tensorLeft d.dual).map₂ (sinkRegroup d.coevDual A (stg15_T d)).inv)) =
    (tensorLeft A).map₂ ((tensorLeft d.dual).map₂ (d.upperTriangleOpen (stg15_T d)).hom ≫
        ((tensorLeft d.dual).mapComp (stg15_E8t d) (stg15_C7t d)).hom) ≫
      ((tensorLeft A).mapComp ((tensorLeft d.dual).map (stg15_E8t d)) ((tensorLeft d.dual).map (stg15_C7t d))).hom := by
  simp only [Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, pf_unnest_S]
  congr 2
  simp only [Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, pf_unnest_S, ← stg15_S_bare]
  simp only [Category.assoc]

/-- **Step 6, source side**: the opened letters of Steps 1–5 on the `T` side are the opening `h₀`'s second half. -/
theorem stg15_S_side :
    Obj.homMap (stg15_ρ d) (stg15_s d) ≫ (Obj.homComp (stg15_X₂ d) (stg15_C7 d) (stg15_s d)).hom ≫
        (stg15_φ₁ d).inv ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ stg15_Ct d)) ≫ (α_ _ _ _).hom ≫
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ stg15_E8t d)) ◁ (stg15_Φc d).inv =
      (tlComp₁₂ A (tlComp₁₂ d.dual (d.upperTriangleOpen (stg15_T d)))).hom := by
  rw [stg15_hmapS, stg15_hcompS, stg15_φ₁_inv, stg15_Φc_inv, tlComp₁₂_hom_eq, tlComp₁₂_hom_eq]
  exact stg15_S_F d

end Step6T

section Skeleton

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- Steps 1–4 of the core composed: from the slot square at `Z₁` to the pasting of the two half-transports. -/
theorem stg15_steps1to4 :
    IsModif (slotAcrossCrossW A (stg15_Zc d) (stg15_T d)).symm
      (squarePaste (Word.transport (stg15_X₂ d) (stg15_wX d)) (Word.transport (stg15_C7 d) (stg15_wX d))).symm
      ((slotIso (boxThroughBraid d.TStar) (A ⊗ stg15_T d)).hom ≫
        ((slotBoxUpper d.TStar (A ⊗ stg15_T d)).hom ≫ (tlWhisk d.dual (tensorIdRight d.TStar A (stg15_T d))).inv) ≫
        Obj.homMap (stg15_ρ d) (stg15_t d) ≫ (Obj.homComp (stg15_X₂ d) (stg15_C7 d) (stg15_t d)).hom)
      ((tlWhisk A (slotIso (boxThroughBraid d.TStar) (stg15_T d))).hom ≫ (tlWhisk A (slotBoxUpper d.TStar (stg15_T d))).hom ≫
        Obj.homMap (stg15_ρ d) (stg15_s d) ≫ (Obj.homComp (stg15_X₂ d) (stg15_C7 d) (stg15_s d)).hom) :=
  (stg15_step1 d).comp ((slotAcrossCrossW_box_isModif A (stg15_T d) d.TStar).comp
    ((IsModif.of_transport_natural (stg15_ρ d) (stg15_wX d)).comp
      (IsModif.of_transport_comp (stg15_X₂ d) (stg15_C7 d) (stg15_wX d))))

end Skeleton

section Assembly

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **The core of the stage square as a modification**: Steps 1–5 chained, the two sides' cells identified with the
openings by Step 6. -/
theorem stg15_core_modif :
    IsModif (slotAcrossCrossW A (stg15_Zc d) (stg15_T d)).symm
      (squarePaste (g1eBSrcWAcross1 d M N P).symm (sinkAcrossCrossAbove A d.dual d.coevDual A (stg15_T d))).symm
      (conjSlotOpen d.TStar (A ⊗ stg15_T d) ≪≫ tlComp₁₂ d.dual (d.upperTriangleOpen (A ⊗ stg15_T d))).hom
      (tlWhisk A (conjSlotOpen d.TStar (stg15_T d)) ≪≫
        tlComp₁₂ A (tlComp₁₂ d.dual (d.upperTriangleOpen (stg15_T d)))).hom := by
  have h := (stg15_steps1to4 d).comp (stg15_step5 d M N P)
  have eT : ((slotIso (boxThroughBraid d.TStar) (A ⊗ stg15_T d)).hom ≫
        ((slotBoxUpper d.TStar (A ⊗ stg15_T d)).hom ≫ (tlWhisk d.dual (tensorIdRight d.TStar A (stg15_T d))).inv) ≫
        Obj.homMap (stg15_ρ d) (stg15_t d) ≫ (Obj.homComp (stg15_X₂ d) (stg15_C7 d) (stg15_t d)).hom) ≫
      ((𝟙 d.dual ⊗ₘ stg15_Xp d) ◁ (stg15_back d).hom ≫ (α_ _ _ _).inv ≫ (stg15_χ d).hom ▷ (𝟙 d.dual ⊗ₘ stg15_C7c d)) =
      (conjSlotOpen d.TStar (A ⊗ stg15_T d) ≪≫ tlComp₁₂ d.dual (d.upperTriangleOpen (A ⊗ stg15_T d))).hom :=
    (assoc_T8 _ _ _ _ _ _ _ _).trans
      ((congrArg (fun X => (slotIso (boxThroughBraid d.TStar) (A ⊗ stg15_T d)).hom ≫
          (slotBoxUpper d.TStar (A ⊗ stg15_T d)).hom ≫ X) (stg15_T_side d)).trans (Category.assoc _ _ _).symm)
  have eS : ((tlWhisk A (slotIso (boxThroughBraid d.TStar) (stg15_T d))).hom ≫
        (tlWhisk A (slotBoxUpper d.TStar (stg15_T d))).hom ≫
        Obj.homMap (stg15_ρ d) (stg15_s d) ≫ (Obj.homComp (stg15_X₂ d) (stg15_C7 d) (stg15_s d)).hom) ≫
      ((stg15_φ₁ d).inv ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ stg15_Ct d)) ≫ (α_ _ _ _).hom ≫
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ stg15_E8t d)) ◁ (stg15_Φc d).inv) =
      (tlWhisk A (conjSlotOpen d.TStar (stg15_T d)) ≪≫
        tlComp₁₂ A (tlComp₁₂ d.dual (d.upperTriangleOpen (stg15_T d)))).hom :=
    (assoc_S7 _ _ _ _ _ _ _).trans
      ((congrArg (fun X => (tlWhisk A (slotIso (boxThroughBraid d.TStar) (stg15_T d))).hom ≫
          (tlWhisk A (slotBoxUpper d.TStar (stg15_T d))).hom ≫ X) (stg15_S_side d)).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (fun Y => Y ≫ (tlComp₁₂ A (tlComp₁₂ d.dual (d.upperTriangleOpen (stg15_T d)))).hom)
            (congrArg Iso.hom (tlWhisk_trans A (slotIso (boxThroughBraid d.TStar) (stg15_T d))
              (slotBoxUpper d.TStar (stg15_T d)))).symm)))
  rw [← eT, ← eS]
  exact h

end Assembly

end TwoDualizableData

end Cattrace
