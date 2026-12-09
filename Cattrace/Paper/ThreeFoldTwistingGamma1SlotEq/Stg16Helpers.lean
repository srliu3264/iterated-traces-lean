import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.Stg15Helpers
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpen
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossNat

/-!
# `lem_3_fold_twisting_gamma1_eq_slot`, side (B): the helpers of the stage square `g1eBStg16` (G3)

The cells of the side-B stage square of step 16 (`EqStepsB16.g1eBStg16`: the conjugated slot `T*_A ⊗ U_{A*}` on
`(A, A*)` cancelled against the crossing `G2b = ⟦A* ▷ A⟧` by the syllepsis (`slotConjCancel`), opened by `conjSlotOpen`
and `upperTriangleOpen` before the crossing and by `slotBoxLower`/`upperTriangleOpen` after it, against the bricks
`sinkAcrossCrossBottom` (`C*_7` across `G2b`) and `g1eBSrcWAcross2⁻¹` (`E*_8` back across the bare crossing)), as a chain
of modifications (`IsModif`), the twin of `Stg15Helpers` for the bottom crossing:

1. `slotConjCancel` at the box `T* ⊗ U` is `conjSlotOpen` followed by `boxAcrossCross` (`slotConjCancel_box`), and
   `boxAcrossCross` is the transport of `T*` along the three-letter crossing template `stg16_crossTemplateB`, conjugated by
   `slotBoxLower` (the mate `assocNat_hom_eq` of the naturality of `a` against that of `a•`) —
   `stg16_boxAcrossCross_eq_transport`, `stg16_boxAcrossCross_isModif`; the re-association `ρ : T* ⟶ E*-half ⊙ C*-half` and the split
   of the transport (`IsModif.of_transport_natural`, `IsModif.of_transport_comp`) — `stg16_steps1to4`;
2. the two bricks as the half-transports along `stg16_crossTemplateB` conjugated by their regroupings, pasted by `paste_dict` —
   `stg16_step5`;
3. the opened letters on either side identified with the openings — `stg16_T_side`, `stg16_S_side`; the whole as
   `stg16_core_modif`, from which `EqStepsB16.g1eBStg16` follows by `tlComp_lift_split` and `split_rest_of`.

The identification of the opening `g1eBOp16A` with `slotBoxLower ≪≫ upperTriangleOpen` is taken as the hypothesis
`hU` (`upperTriangleOpen_boxLower_unnest`, module `SlotUnitForms.UpperOpenUnnestAssembly`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option maxHeartbeats 1000000

section BoxTemplate

variable {y₁ y₂ : B} (f : y₂ ⟶ y₂) (T : B)

/-- The template of the bottom crossing `⟦y₁ ▷ ∘⟧` with the hole on the strand crossed, rest `T`, in the bracketing of
the generated words (`(a• ⊙ (b ⊗ U_T)) ⊙ a`). -/
abbrev stg16_crossTemplateB (y₁ T : B) :
    Word (Obj.tensor (Obj.atom (some y₁)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some T))))
      (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some y₁)) (Obj.atom (some T)))) :=
  Word.comp (Word.comp (Word.assocInv (Obj.atom (some y₁)) (Obj.atom none) (Obj.atom (some T)))
      (Word.whiskerR (Word.braid (Obj.atom (some y₁)) (Obj.atom none)) (Obj.atom (some T))))
    (Word.assoc (Obj.atom none) (Obj.atom (some y₁)) (Obj.atom (some T)))

/-- The source and target objects of the bottom crossing template. -/
abbrev stg16_s (y₁ T : B) : Obj (Option B) :=
  Obj.tensor (Obj.atom (some y₁)) (Obj.tensor (Obj.atom none) (Obj.atom (some T)))
abbrev stg16_t (y₁ T : B) : Obj (Option B) :=
  Obj.tensor (Obj.atom none) (Obj.tensor (Obj.atom (some y₁)) (Obj.atom (some T)))

/-- The transport along `stg16_crossTemplateB` as its explicit three-letter `compNat` chain. -/
theorem stg16_transport_crossTemplateB_eq {X X' : B} (g : X ⟶ X') :
    Word.transport g (stg16_crossTemplateB y₁ T) =
      compNat (compNat (assocInvNat (𝟙 y₁) g (𝟙 T)) (whiskerNatRight (braidNat (𝟙 y₁) g) (𝟙 T)))
        (assocNat g (𝟙 y₁) (𝟙 T)) := rfl

/-- The transport along `stg16_crossTemplateB` as its explicit three-letter `compNat` chain. -/
abbrev stg16_Tr (y₁ T : B) {X X' : B} (g : X ⟶ X') :=
  compNat (compNat (assocInvNat (𝟙 y₁) g (𝟙 T)) (whiskerNatRight (braidNat (𝟙 y₁) g) (𝟙 T))) (assocNat g (𝟙 y₁) (𝟙 T))

theorem stg16_Tr_eq {X X' : B} (g : X ⟶ X') : Word.transport g (stg16_crossTemplateB y₁ T) = stg16_Tr y₁ T g := rfl

/-- The naturality of `a` at `(f, U, U)` followed by the unit constraint and `slotBoxLower⁻¹` is the unit of `a` inserted
before the slot: `assocNat_hom_eq` (the mate of `(a•)_{(f,U,U)}⁻¹`), the exchange of the unit constraint with the
counit, the cancellations. The lower twin of `slotBoxUpper_front₀`. -/
theorem stg16_assocNat_tensorIdRight_slotBoxLower_inv :
    (assocNat f (𝟙 y₁) (𝟙 T)).hom ≫ assoc y₂ y₁ T ◁ ((tensorIdRight f y₁ T).hom ≫ (slotBoxLower f T).inv) =
      (λ_ _).inv ≫ (assocUnit y₂ y₁ T).hom ▷ (((f ⊗ₘ 𝟙 y₁) ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T) ≫ (α_ _ _ _).hom := by
  rw [assocNat_hom_eq]
  have w := whisker_exchange (tensorIdRight f y₁ T).hom (assocCounit y₂ y₁ T).hom
  calc _ = 𝟙 _ ⊗≫ (assocUnit y₂ y₁ T).hom ▷ (((f ⊗ₘ 𝟙 y₁) ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T) ⊗≫
          assoc y₂ y₁ T ◁ ((assocInvNat f (𝟙 y₁) (𝟙 T)).inv ▷ assoc y₂ y₁ T) ⊗≫
          assoc y₂ y₁ T ◁ (((f ⊗ₘ (𝟙 y₁ ⊗ₘ 𝟙 T)) ◁ (assocCounit y₂ y₁ T).hom ≫ (tensorIdRight f y₁ T).hom ▷ 𝟙 _) ≫
            (f ⊗ₘ 𝟙 (y₁ ⊗ T)) ◁ (assocCounit y₂ y₁ T).inv ≫
            (tensorIdRight f y₁ T).inv ▷ (assocInv y₂ y₁ T ≫ assoc y₂ y₁ T)) ⊗≫
          assoc y₂ y₁ T ◁ ((assocInvNat f (𝟙 y₁) (𝟙 T)).hom ▷ assoc y₂ y₁ T) ⊗≫ 𝟙 _ := by
        simp only [slotBoxLower, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv,
          whiskerRightIso_inv, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
          BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Category.comp_id, Category.assoc,
          comp_whiskerRight, whiskerLeft_comp]
        bicategory
    _ = 𝟙 _ ⊗≫ (assocUnit y₂ y₁ T).hom ▷ (((f ⊗ₘ 𝟙 y₁) ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T) ⊗≫
          assoc y₂ y₁ T ◁ ((assocInvNat f (𝟙 y₁) (𝟙 T)).inv ▷ assoc y₂ y₁ T ≫
            (assocInvNat f (𝟙 y₁) (𝟙 T)).hom ▷ assoc y₂ y₁ T) ⊗≫ 𝟙 _ := by
        simp only [w, Category.assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight]
        bicategory
    _ = _ := by
        rw [inv_hom_whiskerRight, whiskerLeft_id]
        bicategory

/-- `stg16_assocNat_tensorIdRight_slotBoxLower_inv` as isos. -/
theorem stg16_assocNat_slotBoxLower_mate :
    assocNat f (𝟙 y₁) (𝟙 T) ≪≫ whiskerLeftIso (assoc y₂ y₁ T) (tensorIdRight f y₁ T ≪≫ (slotBoxLower f T).symm) =
      (λ_ _).symm ≪≫ whiskerRightIso (assocUnit y₂ y₁ T) (((f ⊗ₘ 𝟙 y₁) ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T) ≪≫ α_ _ _ _ := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact stg16_assocNat_tensorIdRight_slotBoxLower_inv f T

/-- **Step 1 as isos**: `boxAcrossCross f T` (the box `U_{y₁} ⊗ (f ⊗ U_T)` carried across the crossing `⟦y₁ ▷ y₂⟧` into the
slot `(f ⊗ U_{y₁}) ⊗ U_T`) is the transport of `f` along `stg16_crossTemplateB` followed by the unit constraint and
`slotBoxLower⁻¹` after the crossing: the tensorator form of the braiding letter (`whiskerNatRight_id_hom`) and the mate
`stg16_assocNat_slotBoxLower_mate` of the last letter. -/
theorem stg16_boxAcrossCross_eq_transport :
    boxAcrossCross f T =
      stg16_Tr y₁ T f ≪≫
        whiskerLeftIso ((assocInv y₁ y₂ T ≫ (braid y₁ y₂ ⊗ₘ 𝟙 T)) ≫ assoc y₂ y₁ T)
          (tensorIdRight f y₁ T ≪≫ (slotBoxLower f T).symm) := by
  rw [stg16_Tr, ← compNat_conj_last, stg16_assocNat_slotBoxLower_mate]
  ext
  simp only [boxAcrossCross, compNat_hom, whiskerNatRight_id_hom, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tensorRightIso₁₁, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Category.id_comp, Category.comp_id,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- **Step 1 as a modification**: `slotConjCancel` at the box `f ⊗ U_{y₁}` (`slotConjCancel_box`) is a modification from
the conjugated-slot square to the transport of `f` along `stg16_crossTemplateB`, by `conjSlotOpen` before the crossing and
`slotBoxLower` with the unit constraint after it. -/
theorem stg16_boxAcrossCross_isModif :
    IsModif (slotConjCancel (f ⊗ₘ 𝟙 y₁) T).symm (stg16_Tr y₁ T f).symm
      ((slotBoxLower f T).hom ≫ (tensorIdRight f y₁ T).inv) (conjSlotOpen f T).hom := by
  refine IsModif.of_conj_eq (tensorIdRight f y₁ T ≪≫ (slotBoxLower f T).symm) (conjSlotOpen f T).symm ?_
  rw [slotConjCancel_box, stg16_boxAcrossCross_eq_transport]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Category.assoc]

end BoxTemplate

section Skeleton

variable (d : TwoDualizableData A) (T : B)

/-- Steps 1–4 of the core composed: from the conjugated-slot square at `Z₁ = T* ⊗ U` to the pasting of the two
half-transports along `stg16_crossTemplateB` (`stg16_boxAcrossCross_isModif`, `IsModif.of_transport_natural` at `stg15_ρ`,
`IsModif.of_transport_comp`). -/
theorem stg16_steps1to4 :
    IsModif (slotConjCancel (d.TStar ⊗ₘ 𝟙 d.dual) T).symm
      (squarePaste (Word.transport (stg15_X₂ d) (stg16_crossTemplateB d.dual T))
        (Word.transport (stg15_C7 d) (stg16_crossTemplateB d.dual T))).symm
      (((slotBoxLower d.TStar T).hom ≫ (tensorIdRight d.TStar d.dual T).inv) ≫
        Obj.homMap (stg15_ρ d) (stg16_t d.dual T) ≫ (Obj.homComp (stg15_X₂ d) (stg15_C7 d) (stg16_t d.dual T)).hom)
      ((conjSlotOpen d.TStar T).hom ≫
        Obj.homMap (stg15_ρ d) (stg16_s d.dual T) ≫ (Obj.homComp (stg15_X₂ d) (stg15_C7 d) (stg16_s d.dual T)).hom) :=
  (stg16_boxAcrossCross_isModif d.TStar T).comp
    ((IsModif.of_transport_natural (stg15_ρ d) (stg16_crossTemplateB d.dual T)).comp
      (IsModif.of_transport_comp (stg15_X₂ d) (stg15_C7 d) (stg16_crossTemplateB d.dual T)))

end Skeleton

section Rest

variable (d : TwoDualizableData A)

/-- The rest strand of step 16: the four strands `A ⊗ (A* ⊗ (A* ⊗ A))` to the right of the crossing `G2b`. -/
abbrev stg16_T (d : TwoDualizableData A) : B := A ⊗ (d.dual ⊗ (d.dual ⊗ A))

/-- The letters of the grown crossing `⟦A* ▷ (A A* A)⟧` and the regroupings around it. -/
abbrev stg16_regA (d : TwoDualizableData A) := 𝟙 d.dual ⊗ₘ srcNestInv A d.dual A (stg16_T d)
abbrev stg16_reg' (d : TwoDualizableData A) := srcNest A d.dual A (d.dual ⊗ stg16_T d)
abbrev stg16_aI₁ (d : TwoDualizableData A) := assocInv d.dual (A ⊗ (d.dual ⊗ A)) (stg16_T d)
abbrev stg16_bT₁ (d : TwoDualizableData A) := braid d.dual (A ⊗ (d.dual ⊗ A)) ⊗ₘ 𝟙 (stg16_T d)
abbrev stg16_a₁ (d : TwoDualizableData A) := assoc (A ⊗ (d.dual ⊗ A)) d.dual (stg16_T d)
/-- The grown crossing in the bracketing of the transports. -/
abbrev stg16_Xa (d : TwoDualizableData A) := (stg16_aI₁ d ≫ stg16_bT₁ d) ≫ stg16_a₁ d

/-- The events `E*_8` and `C*_7` before the crossing (rest `T`) and after it (rest `A* ⊗ T`). -/
abbrev stg16_E8t (d : TwoDualizableData A) := 𝟙 A ⊗ₘ srcAt d.evDual (stg16_T d)
abbrev stg16_C7t (d : TwoDualizableData A) :=
  assocInv A d.dual (A ⊗ stg16_T d) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ stg16_T d)) ≫ lunit (A ⊗ stg16_T d)
abbrev stg16_E8c (d : TwoDualizableData A) := 𝟙 A ⊗ₘ srcAt d.evDual (d.dual ⊗ stg16_T d)
abbrev stg16_C7c (d : TwoDualizableData A) :=
  assocInv A d.dual (A ⊗ (d.dual ⊗ stg16_T d)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ stg16_T d))) ≫
    lunit (A ⊗ (d.dual ⊗ stg16_T d))

/-- The grown crossing with the regroupings merged into its first and last letters (`X₁`, the crossing of both bricks
after the carry), unmerged: associators only. -/
noncomputable def stg16_Unmerge :
    ((stg16_regA d ≫ stg16_aI₁ d) ≫ stg16_bT₁ d) ≫ (stg16_a₁ d ≫ stg16_reg' d) ≅
      stg16_regA d ≫ (stg16_Xa d ≫ stg16_reg' d) :=
  whiskerRightIso (α_ (stg16_regA d) (stg16_aI₁ d) (stg16_bT₁ d)) (stg16_a₁ d ≫ stg16_reg' d) ≪≫
    α_ (stg16_regA d) (stg16_aI₁ d ≫ stg16_bT₁ d) (stg16_a₁ d ≫ stg16_reg' d) ≪≫
    whiskerLeftIso (stg16_regA d) (α_ (stg16_aI₁ d ≫ stg16_bT₁ d) (stg16_a₁ d) (stg16_reg' d)).symm

/-- The letter isos of Step 5: the regroupings of the two bricks against the half-boxes (`φ`, `χ` are the end cells of
`g1eBSrcWAcross2`; `Φ`, `bk` the regroupings of `sinkAcrossCrossBottom`). -/
abbrev stg16_φ (d : TwoDualizableData A) := srcAcrossWBare1 d d.dual A (stg16_T d)
noncomputable def stg16_Φc (d : TwoDualizableData A) :=
  tlWhisk d.dual (sinkRegroup d.coevDual A (stg16_T d)) ≪≫
    (tensorLeftComp d.dual (srcNestInv A d.dual A (stg16_T d)) (stg15_C7 d ⊗ₘ 𝟙 (stg16_T d))).symm
noncomputable def stg16_back (d : TwoDualizableData A) :=
  tensorIdRight (stg15_C7 d) d.dual (stg16_T d) ≪≫ sinkUnregroup d.coevDual A (d.dual ⊗ stg16_T d)
abbrev stg16_χ (d : TwoDualizableData A) := srcAcrossWBare7 d d.dual A (stg16_T d)

/-- The transport of the brick `sinkAcrossCrossBottom` as the three-letter chain (right-nested). -/
theorem stg16_sinkTr_eq :
    sinkAcrossCrossBottomTr d.dual d.coevDual A (stg16_T d) =
      compNat (assocInvNat (𝟙 d.dual) (stg15_C7 d) (𝟙 (stg16_T d)))
        (compNat (whiskerNatRight (braidNat (𝟙 d.dual) (stg15_C7 d)) (𝟙 (stg16_T d)))
          (assocNat (stg15_C7 d) (𝟙 d.dual) (𝟙 (stg16_T d)))) := rfl

/-- The `.hom` of the brick's bookkeeping `rebr` (`sinkAcrossCrossBottomRebr_eq_cell`, `Cell.eval`): the re-association
of the grown crossing from the right-nested bracketing to the bracketing of the bricks. -/
theorem stg16_rebr_hom :
    (sinkAcrossCrossBottomRebr d.dual A d.dual A (stg16_T d)).hom =
      stg16_regA d ◁ (α_ (stg16_aI₁ d) (stg16_bT₁ d ≫ stg16_a₁ d) (stg16_reg' d)).hom ≫
        stg16_regA d ◁ (stg16_aI₁ d ◁ (α_ (stg16_bT₁ d) (stg16_a₁ d) (stg16_reg' d)).hom) ≫
        (α_ (stg16_regA d) (stg16_aI₁ d) (stg16_bT₁ d ≫ (stg16_a₁ d ≫ stg16_reg' d))).inv ≫
        (α_ (stg16_regA d ≫ stg16_aI₁ d) (stg16_bT₁ d) (stg16_a₁ d ≫ stg16_reg' d)).inv := by
  rw [sinkAcrossCrossBottomRebr_eq_cell]; rfl

/-- **The sink brick in the shape of `paste_dict`'s `c₀`**: `sinkAcrossCrossBottom` is the regrouping `Φ`, the transport of
`C*_7` along `stg16_crossTemplateB` (its own transport re-bracketed), the unit constraint with `sinkUnregroup` behind, and the
unmerge of the grown crossing (the bookkeeping `rebr` by `stg16_rebr_hom`). -/
theorem stg16_sinkBottom_eq' :
    sinkAcrossCrossBottom d.dual d.coevDual A (stg16_T d) =
      whiskerRightIso (stg16_Φc d) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (stg16_regA d) (stg16_Tr d.dual (stg16_T d) (stg15_C7 d)) ≪≫
        whiskerLeftIso (stg16_regA d) (whiskerLeftIso (stg16_Xa d) (stg16_back d)) ≪≫
        whiskerLeftIso (stg16_regA d) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (stg16_Unmerge d).symm _ := by
  unfold sinkAcrossCrossBottom
  rw [stg16_sinkTr_eq]
  ext
  simp only [stg16_Φc, stg16_back, stg16_Unmerge, stg16_Tr, compNat_hom, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [stg16_rebr_hom]
  dsimp only [stg16_regA, stg16_reg', stg16_Xa, stg16_aI₁, stg16_bT₁, stg16_a₁, stg15_C7, srcNestInv, srcNest]
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.assoc, comp_whiskerRight]
  bicategory

/-- **The source brick as a conjugate of the transport of `E*_8`**: `g1eBSrcWAcross2⁻¹` is the unmerge of the grown
crossing, the end cell `φ`, the transport of `E*` along `stg16_crossTemplateB` and the end cell `χ`
(`srcAcrossCoreBare` re-bracketed). -/
theorem stg16_srcW_eq' :
    (srcAcrossWBare d d.dual A (stg16_T d)).symm =
      whiskerLeftIso (𝟙 d.dual ⊗ₘ stg16_E8t d) (stg16_Unmerge d) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (stg16_φ d) _ ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (stg16_Tr d.dual (stg16_T d) (stg15_X₂ d)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (stg16_χ d) := by
  ext
  simp only [srcAcrossWBare, srcAcrossCoreBare, stg16_Unmerge, stg16_Tr, compNat_hom, Iso.trans_hom, Iso.symm_hom,
    Iso.symm_inv, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  dsimp only [stg16_regA, stg16_reg', stg16_Xa, stg16_aI₁, stg16_bT₁, stg16_a₁, stg15_X₂, stg16_E8t, srcNestInv, srcNest]
  bicategory

/-- **Step 5**: the opened letters are a modification from the pasting of the two half-transports to the pasting of the
two bricks (`paste_dict` at the dictionaries of the two bricks). -/
theorem stg16_step5 :
    IsModif (squarePaste (stg16_Tr d.dual (stg16_T d) (stg15_X₂ d)) (stg16_Tr d.dual (stg16_T d) (stg15_C7 d))).symm
      (squarePaste (srcAcrossWBare d d.dual A (stg16_T d)).symm
        (sinkAcrossCrossBottom d.dual d.coevDual A (stg16_T d))).symm
      (_ ◁ (stg16_back d).hom ≫ (α_ _ _ _).inv ≫ (stg16_χ d).hom ▷ _)
      ((stg16_φ d).inv ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (stg16_Φc d).inv) := by
  apply IsModif.of_inv_square
  simp only [Iso.symm_inv]
  rw [stg16_srcW_eq', stg16_sinkBottom_eq']
  exact paste_dict (stg16_φ d) (stg16_Φc d) (stg16_Tr d.dual (stg16_T d) (stg15_C7 d))
    (stg16_Tr d.dual (stg16_T d) (stg15_X₂ d)) (stg16_back d) (stg16_χ d) (stg16_Unmerge d)

end Rest

section Step6

variable (d : TwoDualizableData A)

/-- **Step 6, target side, bare form** (generic in the pair `(Y, R)` of the rest): the unit constraints, the
re-association, the split and the two regroups are the opening `upperTriangleOpen` at the rest `Y ⊗ R`
(`upperTriangleOpen_eq_regroup`, `sinkUnregroup_eq_srcNestCounit`, `homCompPair_tensorIdRight`, `tensorIdRight_natural`,
two interchanges); `stg15_T_bare` at `(A, T)`. -/
theorem stg16_T_bare (Y R : B) :
    (tensorIdRight d.TStar Y R).inv ≫
        (tensorFun B).map₂ (a := (A, Y ⊗ R)) (b := (A, Y ⊗ R)) (stg15_ρ d ×ₘ 𝟙 (𝟙 Y ⊗ₘ 𝟙 R)) ≫
        homCompPair (stg15_X₂ d) (stg15_C7 d) Y R ≫
        (stg15_X₂ d ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 R)) ◁ (tensorIdRight (stg15_C7 d) Y R ≪≫ sinkUnregroup d.coevDual A (Y ⊗ R)).hom ≫
        (α_ (stg15_X₂ d ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 R)) (srcNest A d.dual A (Y ⊗ R))
          (assocInv A d.dual (A ⊗ (Y ⊗ R)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ R))) ≫ lunit (A ⊗ (Y ⊗ R)))).inv ≫
        ((tensorIdRight (stg15_X₂ d) Y R).hom ▷ srcNest A d.dual A (Y ⊗ R) ≫ (srcRegroupR d.evDual A (Y ⊗ R)).inv) ▷
          (assocInv A d.dual (A ⊗ (Y ⊗ R)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ R))) ≫ lunit (A ⊗ (Y ⊗ R))) =
      (d.upperTriangleOpen (Y ⊗ R)).hom := by
  rw [upperTriangleOpen_eq_regroup, sinkUnregroup_eq_srcNestCounit]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Category.assoc]
  conv_lhs => rw [whiskerLeft_comp]
  simp only [Category.assoc]
  rw [whisker_exchange_assocInv_left, reassoc_of% (homCompPair_tensorIdRight (stg15_X₂ d) (stg15_C7 d) Y R),
    reassoc_of% (tensorIdRight_natural (stg15_ρ d) Y R), Iso.inv_hom_id_assoc]
  congr 2
  simp only [whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assocInv_right]

/-- **Step 6, target side**: the opened letters of Steps 1–5 after `slotBoxLower` are the opening `upperTriangleOpen` at
the rest `A* ⊗ T` (`homMap_hole_pair`, `homComp_hole_pair_hom`, `stg16_T_bare`). -/
theorem stg16_T_side :
    (tensorIdRight d.TStar d.dual (stg16_T d)).inv ≫ Obj.homMap (stg15_ρ d) (stg16_t d.dual (stg16_T d)) ≫
        (Obj.homComp (stg15_X₂ d) (stg15_C7 d) (stg16_t d.dual (stg16_T d))).hom ≫
        (stg15_X₂ d ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 (stg16_T d))) ◁ (stg16_back d).hom ≫ (α_ _ _ _).inv ≫
        (stg16_χ d).hom ▷ stg16_C7c d =
      (d.upperTriangleOpen (d.dual ⊗ stg16_T d)).hom := by
  rw [homMap_hole_pair, homComp_hole_pair_hom]
  exact stg16_T_bare d d.dual (stg16_T d)

/-- **Step 6, source side, bare form** (generic in the rest `R`): the re-association, the split, `srcRegroupRInv` and
`sinkRegroup⁻¹` are the opening (`upperTriangleOpen_eq_regroup`; the rest is coherence); `stg15_S_bare` at `T`. -/
theorem stg16_S_bare (R : B) :
    (tensorFun B).map₂ (a := (A, R)) (b := (A, R)) (stg15_ρ d ×ₘ 𝟙 (𝟙 R)) ≫
        (tensorRightComp (stg15_X₂ d) (stg15_C7 d) R).inv ≫
        (srcRegroupRInv d.evDual A R).hom ▷ (stg15_C7 d ⊗ₘ 𝟙 R) ≫
        (α_ (𝟙 A ⊗ₘ srcAt d.evDual R) (srcNestInv A d.dual A R) (stg15_C7 d ⊗ₘ 𝟙 R)).hom ≫
        (𝟙 A ⊗ₘ srcAt d.evDual R) ◁ (sinkRegroup d.coevDual A R).inv =
      (d.upperTriangleOpen R).hom := by
  rw [upperTriangleOpen_eq_regroup]
  unfold srcRegroupRInv
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  congr 2
  bicategory

theorem stg16_hmapS :
    Obj.homMap (stg15_ρ d) (stg16_s d.dual (stg16_T d)) =
      (tensorLeft d.dual).map₂ ((tensorFun B).map₂ (a := (A, stg16_T d)) (b := (A, stg16_T d))
        (stg15_ρ d ×ₘ 𝟙 (𝟙 (stg16_T d)))) := rfl

theorem stg16_hcompS :
    (Obj.homComp (stg15_X₂ d) (stg15_C7 d) (stg16_s d.dual (stg16_T d))).hom =
      (tensorLeft d.dual).map₂ (tensorRightComp (stg15_X₂ d) (stg15_C7 d) (stg16_T d)).inv ≫
        ((tensorLeft d.dual).mapComp (stg15_X₂ d ⊗ₘ 𝟙 (stg16_T d)) (stg15_C7 d ⊗ₘ 𝟙 (stg16_T d))).hom := by
  have h1 := congrArg Iso.hom (homComp_strand (stg15_X₂ d) (stg15_C7 d) d.dual
    (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some (stg16_T d)))))
  rw [tlComp₁₂_hom_eq, homComp_hole_rest] at h1
  exact h1.symm

theorem stg16_φ_inv :
    (stg16_φ d).inv =
      (tensorLeft d.dual).map₂ (srcRegroupRInv d.evDual A (stg16_T d)).hom ≫
        ((tensorLeft d.dual).mapComp (stg16_E8t d) (srcNestInv A d.dual A (stg16_T d))).hom := by
  rw [tensorLeft_mapComp_eq]; rfl

theorem stg16_Φc_inv :
    (stg16_Φc d).inv =
      ((tensorLeft d.dual).mapComp (srcNestInv A d.dual A (stg16_T d)) (stg15_C7 d ⊗ₘ 𝟙 (stg16_T d))).inv ≫
        (tensorLeft d.dual).map₂ (sinkRegroup d.coevDual A (stg16_T d)).inv := by
  rw [tensorLeft_mapComp_eq]; rfl

/-- Step 6, source side, through the pseudofunctor `U_{A*} ⊗ −` (`pf_unnest_S`, `stg16_S_bare`). -/
theorem stg16_S_F :
    (tensorLeft d.dual).map₂ ((tensorFun B).map₂ (a := (A, stg16_T d)) (b := (A, stg16_T d))
        (stg15_ρ d ×ₘ 𝟙 (𝟙 (stg16_T d)))) ≫
      ((tensorLeft d.dual).map₂ (tensorRightComp (stg15_X₂ d) (stg15_C7 d) (stg16_T d)).inv ≫
        ((tensorLeft d.dual).mapComp (stg15_X₂ d ⊗ₘ 𝟙 (stg16_T d)) (stg15_C7 d ⊗ₘ 𝟙 (stg16_T d))).hom) ≫
      ((tensorLeft d.dual).map₂ (srcRegroupRInv d.evDual A (stg16_T d)).hom ≫
        ((tensorLeft d.dual).mapComp (stg16_E8t d) (srcNestInv A d.dual A (stg16_T d))).hom) ▷
        (tensorLeft d.dual).map (stg15_C7 d ⊗ₘ 𝟙 (stg16_T d)) ≫
      (α_ _ _ _).hom ≫
      (tensorLeft d.dual).map (stg16_E8t d) ◁
        (((tensorLeft d.dual).mapComp (srcNestInv A d.dual A (stg16_T d)) (stg15_C7 d ⊗ₘ 𝟙 (stg16_T d))).inv ≫
          (tensorLeft d.dual).map₂ (sinkRegroup d.coevDual A (stg16_T d)).inv) =
    (tensorLeft d.dual).map₂ (d.upperTriangleOpen (stg16_T d)).hom ≫
      ((tensorLeft d.dual).mapComp (stg16_E8t d) (stg16_C7t d)).hom := by
  simp only [Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, pf_unnest_S, ← stg16_S_bare]
  simp only [Category.assoc]

/-- **Step 6, source side**: the opened letters of Steps 1–5 on the `T` side are the opening
`tlComp₁₂ A* (upperTriangleOpen T)`. -/
theorem stg16_S_side :
    Obj.homMap (stg15_ρ d) (stg16_s d.dual (stg16_T d)) ≫
        (Obj.homComp (stg15_X₂ d) (stg15_C7 d) (stg16_s d.dual (stg16_T d))).hom ≫
        (stg16_φ d).inv ▷ (𝟙 d.dual ⊗ₘ (stg15_C7 d ⊗ₘ 𝟙 (stg16_T d))) ≫ (α_ _ _ _).hom ≫
        (𝟙 d.dual ⊗ₘ stg16_E8t d) ◁ (stg16_Φc d).inv =
      (tlComp₁₂ d.dual (d.upperTriangleOpen (stg16_T d))).hom := by
  rw [stg16_hmapS, stg16_hcompS, stg16_φ_inv, stg16_Φc_inv, tlComp₁₂_hom_eq]
  exact stg16_S_F d

end Step6

section Assembly

variable (d : TwoDualizableData A)

/-- The slot cell of `g1sBStep16` with its `≪⊗≫` padding is `slotConjCancel` itself. -/
theorem stg16_σ₀_eq :
    (Iso.refl _ ≪⊗≫ slotConjCancel (gamma1SlotZ1 d) (stg16_T d) ≪⊗≫ Iso.refl _ :
      (assocInv d.dual A (stg16_T d) ≫ ((braid d.dual A ≫ gamma1SlotZ1 d ≫ braid A d.dual) ⊗ₘ 𝟙 (stg16_T d)) ≫
          assoc d.dual A (stg16_T d)) ≫
        ((assocInv d.dual A (stg16_T d) ≫ (braid d.dual A ⊗ₘ 𝟙 (stg16_T d))) ≫ assoc A d.dual (stg16_T d)) ≅
      ((assocInv d.dual A (stg16_T d) ≫ (braid d.dual A ⊗ₘ 𝟙 (stg16_T d))) ≫ assoc A d.dual (stg16_T d)) ≫
        (assocInv A d.dual (stg16_T d) ≫ (gamma1SlotZ1 d ⊗ₘ 𝟙 (stg16_T d)) ≫ assoc A d.dual (stg16_T d))) =
    slotConjCancel (gamma1SlotZ1 d) (stg16_T d) := by
  ext; simp [bicategoricalIsoComp]

/-- Re-association of the target-side chain (generic). -/
theorem stg16_assoc7 {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : C} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃)
    (d : X₃ ⟶ X₄) (e : X₄ ⟶ X₅) (f : X₅ ⟶ X₆) (g : X₆ ⟶ X₇) :
    ((a ≫ b) ≫ c ≫ d) ≫ (e ≫ f ≫ g) = a ≫ b ≫ c ≫ d ≫ e ≫ f ≫ g := by
  simp only [Category.assoc]

/-- Re-association of the source-side chain (generic). -/
theorem stg16_assoc6 {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ : C} (a : X₀ ⟶ X₁) (c : X₁ ⟶ X₂) (d : X₂ ⟶ X₃)
    (e : X₃ ⟶ X₄) (f : X₄ ⟶ X₅) (g : X₅ ⟶ X₆) :
    (a ≫ c ≫ d) ≫ (e ≫ f ≫ g) = a ≫ c ≫ d ≫ e ≫ f ≫ g := by
  simp only [Category.assoc]

/-- **The core of the stage square as a modification**: Steps 1–5 chained, the two sides' cells identified with the
openings by Step 6; the opening after the crossing (`g1eBOp16A`'s cell, `slotIso (upperTriangleOpen A*) ≪≫
slotEventsUnnest`) is `slotBoxLower ≪≫ upperTriangleOpen (A* ⊗ T)` by the hypothesis `hU`
(`upperTriangleOpen_boxLower_unnest d`). -/
theorem stg16_core_modif
    (hU : ∀ R : B, slotBoxLower d.TStar R ≪≫ d.upperTriangleOpen (d.dual ⊗ R) =
      slotIso (d.upperTriangleOpen d.dual) R ≪≫ d.slotEventsUnnest R) :
    IsModif (slotConjCancel (d.TStar ⊗ₘ 𝟙 d.dual) (stg16_T d)).symm
      (squarePaste (srcAcrossWBare d d.dual A (stg16_T d)).symm
        (sinkAcrossCrossBottom d.dual d.coevDual A (stg16_T d))).symm
      (slotIso (d.upperTriangleOpen d.dual) (stg16_T d) ≪≫ d.slotEventsUnnest (stg16_T d)).hom
      (conjSlotOpen d.TStar (stg16_T d) ≪≫ tlComp₁₂ d.dual (d.upperTriangleOpen (stg16_T d))).hom := by
  have h := (stg16_steps1to4 d (stg16_T d)).comp (stg16_step5 d)
  refine IsModif.congr_cell h ?_ ?_
  · exact (stg16_assoc7 _ _ _ _ _ _ _).trans
      ((congrArg (fun X => (slotBoxLower d.TStar (stg16_T d)).hom ≫ X) (stg16_T_side d)).trans
        (congrArg Iso.hom (hU (stg16_T d))))
  · exact (stg16_assoc6 _ _ _ _ _ _).trans
      (congrArg (fun X => (conjSlotOpen d.TStar (stg16_T d)).hom ≫ X) (stg16_S_side d))

end Assembly

end TwoDualizableData

end Cattrace
