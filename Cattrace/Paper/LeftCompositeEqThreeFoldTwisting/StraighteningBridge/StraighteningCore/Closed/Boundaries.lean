import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Paper.CompareThreeShadowsPentagonBraid
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Inserts

/-!
# `lem_left_composite_closed_core`, part: the two boundaries of the closed core

The junction ends of the closed core (CC) (PLAN.md §2.2-2.3, §7): at the start, the generated side's opening of the hand frame at the
unit slot (`lcrStartGen`: `conn`, the frame conversion, `pentLFrameAOpen 𝟙`) followed by the removal of the unit slot `Zs = 𝟙 X` is
`conn` followed by the unit law of the top insertion `topInsertUnnest⁻¹` (`lcr_start_boundary`, P-CS), landing on the slot-free start
word `S₀ = lcrS0` (`pentLnAWord0 (𝟙 X)` without the unit slot: `E8, bp, P, C1, M, E6, Eb, Ca, N, Cc, Ed, b, Ex`); at the end, the
hand side's reading `Y5 ≅ A6` (`pentLEshT`) followed by the generated side's last cell read backwards (`gamma2SlotOpen`) is the box
splits (`lcrEshSplit`) followed by the two open-pair insertions `T*_A` after `Y_P` (`lcrInsertOpenTStar`) and `T_A` after `Y_N`
(`lcrInsertOpenT`), ending on `gamma2SlotS2Word0` (`lcr_end_boundary`, P-CE). The unit-slot law is `slotAssemble` at `𝟙`
(`lcr_slotAssemble_id`: `runitInvNaturality_id_unit`, `blockUnitMerge (𝟙 X) C_1 = ι ▷ _ ; l°` (`lcr_blockUnitMerge_id_left`), the
cancellation `lcr_iso_through_glue`). The designer's emitter reads these two statements as the junction ends of the two normalizations.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section UnitSlot
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `blockUnitMerge (U_X) g = (ι_{X,Y} ▷ (U_X ⊗ g)) ; l°_{U_X ⊗ g}`: the mirror of `rightUnitor_inv_mapId_blockUnitMerge_id`, the
first block the identity (`unitors_equal` on `U_X`, `map₂_left_unitor` of `⊗` at `(U_X, g)`). -/
theorem lcr_blockUnitMerge_id_left {X Y Y' : B} (g : Y ⟶ Y') :
    (blockUnitMerge (𝟙 X) g).hom = ((tensorFun B).mapId (X, Y)).hom ▷ (𝟙 X ⊗ₘ g) ≫ (λ_ (𝟙 X ⊗ₘ g)).hom := by
  have h : (tensorFun B).map₂ ((λ_ (𝟙 X)).hom ×ₘ (λ_ g).hom) =
      ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (𝟙 X ×ₘ g)).hom ≫
        ((tensorFun B).mapId (X, Y)).hom ▷ (𝟙 X ⊗ₘ g) ≫ (λ_ (𝟙 X ⊗ₘ g)).hom :=
    (tensorFun B).map₂_left_unitor (𝟙 X ×ₘ g)
  simp only [blockUnitMerge, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  rw [← unitors_equal, h, Iso.inv_hom_id_assoc]

end UnitSlot

section Plain
variable {B : Type u} [Bicategory.{w, v} B]

/-- An iso on a middle factor and its inverse, separated by re-bracketing glue, cancel. -/
theorem lcr_iso_through_glue {a b c d : B} (g : a ⟶ b) {f f' : b ⟶ b} (ι : f ≅ f') (h : b ⟶ c) (k : c ⟶ d) :
    (g ◁ ι.inv) ▷ (h ≫ k) ≫ (⊗𝟙 : (g ≫ f) ≫ (h ≫ k) ≅ g ≫ ((f ≫ h) ≫ k)).hom ≫ g ◁ ((ι.hom ▷ h) ▷ k) =
      (⊗𝟙 : (g ≫ f') ≫ (h ≫ k) ≅ g ≫ ((f' ≫ h) ≫ k)).hom := by
  have h1 : (g ◁ ι.inv) ▷ (h ≫ k) ≫ (⊗𝟙 : (g ≫ f) ≫ (h ≫ k) ≅ g ≫ ((f ≫ h) ≫ k)).hom =
      (⊗𝟙 : (g ≫ f') ≫ (h ≫ k) ≅ g ≫ ((f' ≫ h) ≫ k)).hom ≫ g ◁ ((ι.inv ▷ h) ▷ k) := by
    bicategory
  rw [reassoc_of% h1, ← whiskerLeft_comp, ← comp_whiskerRight, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
    id_whiskerRight, whiskerLeft_id, Category.comp_id]

/-- The interchange law two whiskers deep: a cell `θ` on the segment after `n` and a cell `η` on the factor before `n` pass each
other (used for the `T`-insertion past the `T*`-opening at the end boundary). -/
@[reassoc]
theorem lcr_exchange_deep {a b c e e' z : B} (g : a ⟶ b) (p : b ⟶ c) {f f' : c ⟶ e} (η : f ⟶ f') (n : e ⟶ e')
    {h h' : e' ⟶ z} (θ : h ⟶ h') :
    g ◁ (p ◁ (f ◁ (n ◁ θ))) ≫ g ◁ (p ◁ (η ▷ (n ≫ h'))) = g ◁ (p ◁ (η ▷ (n ≫ h))) ≫ g ◁ (p ◁ (f' ◁ (n ◁ θ))) := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange, whiskerLeft_comp, whiskerLeft_comp]

end Plain

end Cattrace.MonoidalBicategory

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section SlotAssembleId
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **`slotAssemble` at the unit slot**: `l°⁻¹ ; slotAssemble (U_{z₁⊗z₂}) S' = topInsertUnnest z₁ z₂ S'` — the unit slot `Zs = 𝟙` read
in the block `R• ⊙ (Zs ⊗ S') ⊙ a` is removed by `l°` (GEN_SIDE §4's first identity-box removal: `runitInvNaturality (𝟙)` is the unit
swap through `ι_{X,I}` (`runitInvNaturality_id_unit`), `blockUnitMerge (𝟙 X) S'` is `ι ▷ _ ; l°` (`lcr_blockUnitMerge_id_left`), and
the two `ι`s cancel (`lcr_iso_through_glue`)). -/
theorem lcr_slotAssemble_id {z₁ z₂ w : B} (S' : unitObj B ⟶ w) :
    (λ_ (𝟙 z₁ ⊗ₘ (runitInv z₂ ≫ (𝟙 z₂ ⊗ₘ S')))).inv ≫ (slotAssemble (𝟙 (z₁ ⊗ z₂)) S').hom =
      (topInsertUnnest z₁ z₂ S').hom := by
  simp only [slotAssemble, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom,
    runitInvNaturality_id_unit, unitSwapIso_hom, lcr_blockUnitMerge_id_left, tensorIdIso,
    comp_whiskerRight, whiskerLeft_comp, id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc]
  erw [reassoc_of% lcr_iso_through_glue]
  generalize (topInsertUnnest z₁ z₂ S').hom = t
  bicategory

/-- The inverse form: `slotAssemble (U) S'⁻¹ ; l° = topInsertUnnest⁻¹`. -/
theorem lcr_slotAssemble_id_inv {z₁ z₂ w : B} (S' : unitObj B ⟶ w) :
    (slotAssemble (𝟙 (z₁ ⊗ z₂)) S').inv ≫ (λ_ (𝟙 z₁ ⊗ₘ (runitInv z₂ ≫ (𝟙 z₂ ⊗ₘ S')))).hom =
      (topInsertUnnest z₁ z₂ S').inv := by
  rw [← cancel_mono (topInsertUnnest z₁ z₂ S').hom, Iso.inv_hom_id, ← lcr_slotAssemble_id, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id]

/-- `slotAssemble (U) S'⁻¹ = topInsertUnnest⁻¹ ; l°⁻¹`. -/
theorem lcr_slotAssemble_id_inv_eq {z₁ z₂ w : B} (S' : unitObj B ⟶ w) :
    (slotAssemble (𝟙 (z₁ ⊗ z₂)) S').inv =
      (topInsertUnnest z₁ z₂ S').inv ≫ (λ_ (𝟙 z₁ ⊗ₘ (runitInv z₂ ≫ (𝟙 z₂ ⊗ₘ S')))).inv := by
  rw [Iso.eq_comp_inv, lcr_slotAssemble_id_inv]

end SlotAssembleId

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-! ### Start -/

/-- `W'` without its first factor `a`: the rest of the generated frame after the top insertion of `C_1`. -/
abbrev lcrWprimeRest : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) ⟶ unitObj B :=
  (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev

/-- The slot-free start word `S₀` of the generated side (`pentLnAWord0 (𝟙 X)` without the unit slot): events
`E8, bp, P, C1, M, E6, Eb, Ca, N, Cc, Ed, b, Ex`. -/
abbrev lcrS0 : unitObj B ⟶ unitObj B :=
  d.evDual ≫ braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ lcrWprimeRest d M N

/-- The generated side's opening of the hand frame at the unit slot: `conn`, the frame conversion, `pentLFrameAOpen 𝟙`. -/
noncomputable def lcrStartGen : openFrameG1 d M N P (𝟙 (A ⊗ d.dual)) ⟶ pentLnAWord0 d M N P (𝟙 (A ⊗ d.dual)) :=
  (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ◁ (conn d M N P).hom))) ≫
    (eqToIso (pentLFrameA_obj d M N P (𝟙 (A ⊗ d.dual)))).inv ≫ (pentLFrameAOpen d M N P (𝟙 (A ⊗ d.dual))).hom

/-- (P-CS) **start boundary**: the generated opening followed by the removal of the unit slot `Zs = 𝟙 X` (`λ_`) is `conn` followed by
the unit law of the top insertion (`topInsertUnnest⁻¹`: `R•_X ⊙ (U_X ⊗ C_1) ⊙ a ≅ U_A ⊗ (R•_{A*} ⊙ (U ⊗ C_1))`); the first step of
GEN_SIDE §4's identity-box removal (`slotAssemble` at `𝟙`, `runitInvNaturality (𝟙)`, `blockUnitMerge (𝟙 X) C_1`). -/
theorem lcr_start_boundary :
    lcrStartGen d M N P ≫
        (d.evDual ◁ (braid d.dual A ◁ ((P ⊗ₘ 𝟙 d.dual) ◁
          (λ_ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ lcrWprimeRest d M N)).hom))) =
      (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ◁ (conn d M N P).hom))) ⊗≫
        (pentLWplus d M N P ◁ ((topInsertUnnest A d.dual d.coev).inv ▷ lcrWprimeRest d M N)) ⊗≫
        𝟙 (lcrS0 d M N P) := by
  simp only [lcrStartGen, pentLFrameAOpen, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Iso.refl_hom, bicategoricalComp, Category.assoc, Iso.inv_hom_id_assoc, lcr_slotAssemble_id_inv_eq,
    comp_whiskerRight, whiskerLeft_comp]
  generalize (conn d M N P).hom = c
  generalize (topInsertUnnest A d.dual d.coev).inv = t
  bicategory

/-! ### End -/

/-- The esh word split into its boxes: `eqToIso esh_obj` and the three `tensorLeftComp⁻¹` of `pentLEshT`. -/
noncomputable def lcrEshSplit :
    d.esh.obj (P ≫ (N ≫ (d.T ≫ M))) ≅
      d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev :=
  eqToIso (d.esh_obj _) ≪≫
    whiskerLeftIso d.evDual (whiskerRightIso
      ((tensorLeftComp d.dual P (N ≫ (d.T ≫ M))).symm ≪≫
        whiskerLeftIso (𝟙 d.dual ⊗ₘ P) ((tensorLeftComp d.dual N (d.T ≫ M)).symm ≪≫
          whiskerLeftIso (𝟙 d.dual ⊗ₘ N) (tensorLeftComp d.dual d.T M).symm))
      d.ev) ≪⊗≫ Iso.refl _

/-- The insertion of `T*_A` after `Y_P` as the OPEN pair `(E*_b, C*_a)` in the `U ⊗ −` frame: `pentLEshT`'s `twistTStarRemove⁻¹`
followed by `gamma2SlotOpen`'s splitting of `Y_{T*}` (`tlComp₁₂`). -/
noncomputable def lcrInsertOpenTStar :
    d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev ⟶
      d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫
        (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫
        (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev :=
  d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ (((λ_ (𝟙 d.dual ⊗ₘ N)).inv ≫ (twistTStarRemove d).inv ▷ (𝟙 d.dual ⊗ₘ N)) ▷
    ((𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))) ⊗≫
  d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((tlComp₁₂ d.dual (α_ _ _ _ ≪≫ α_ _ _ _ :
      d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A))).hom ▷
    ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))) ⊗≫
  𝟙 _

/-- The insertion of `T_A` after `Y_N` as the OPEN pair `(C_c, E_d)`, before the carried `Y_T` (the hand's `T_A`): `pentLEshT`'s
`twistTRemove⁻¹` followed by `gamma2SlotOpen`'s splitting of `Y_T`. -/
noncomputable def lcrInsertOpenT :
    d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫
        (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫
        (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev ⟶
      gamma2SlotS2Word0 d M N P d.T :=
  d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ◁
    ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ◁ ((𝟙 d.dual ⊗ₘ N) ◁
      (((λ_ ((𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev)).inv ≫
        (twistTRemove d).inv ▷ ((𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))))))) ⊗≫
  d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ◁
    ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ◁ ((𝟙 d.dual ⊗ₘ N) ◁
      ((tlComp₁₂ d.dual (whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm :
          d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A))).hom ▷
        ((𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev)))))) ⊗≫
  𝟙 _

/-- (P-CE) **end boundary**: the hand side's reading `Y5 ≅ A6` followed by `gamma2SlotOpen` (the generated side's last cell, read
backwards) is the box splits followed by the two open-pair insertions, `T*_A` after `Y_P` then `T_A` after `Y_N` — the two
insertions are on disjoint segments (the interchange law), the openings commute with the other insertion likewise. -/
theorem lcr_end_boundary :
    (pentLEshT d M N P).hom ≫ (gamma2SlotOpen d M N P d.T).hom =
      (lcrEshSplit d M N P).hom ≫ lcrInsertOpenTStar d M N P ≫ lcrInsertOpenT d M N P := by
  simp only [pentLEshT, gamma2SlotOpen, lcrEshSplit, lcrInsertOpenTStar, lcrInsertOpenT, bicategoricalIsoComp, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom, bicategoricalComp, Category.assoc, comp_whiskerRight,
    whiskerLeft_comp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    whiskerLeft_id, id_whiskerRight, Category.id_comp]
  generalize (eqToIso (d.esh_obj (P ≫ (N ≫ (d.T ≫ M))))).hom = e0
  generalize (tensorLeftComp d.dual P (N ≫ (d.T ≫ M))).inv = s1
  generalize (tensorLeftComp d.dual N (d.T ≫ M)).inv = s2
  generalize (tensorLeftComp d.dual d.T M).inv = s3
  generalize (twistTStarRemove d).inv = r1
  generalize (twistTRemove d).inv = r2
  generalize (tlComp₁₂ d.dual (α_ _ _ _ ≪≫ α_ _ _ _ :
    d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A))).hom = o1
  generalize (tlComp₁₂ d.dual (whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm :
    d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A))).hom = o2
  rw [lcr_exchange_deep_assoc, lcr_exchange_deep_assoc]
  bicategory


end TwoDualizableData
end Cattrace
