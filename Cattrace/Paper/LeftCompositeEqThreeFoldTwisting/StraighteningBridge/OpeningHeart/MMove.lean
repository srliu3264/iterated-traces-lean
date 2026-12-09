import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningHeart
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex

/-!
# `lem_left_opening_m_move`

The M-move: G1's cells `(k2a)`, `(k2b)`, `lunitInvTensor`, `k6` on `X_M ⊙ X_T` against `lto₁` and the carrying of `X_M` past `L•_R`, `C_5 ⊗ U_R` and `a•`; proved. Its cells are in `OpeningHeart`; the two halves are G3's modification axioms of `Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif`:
half (a), `(k2a) ; lunitInvTensor` against `lunitInvTensor ; lunitInvNaturality X_M ; assocInvNat`, is `lunitInvTensor_block_isModif M A*`
(Stay's `λ` for `L•` is natural in the strand being unitored); half (b), `(k2b) ; k6` against `k6 ; blockInterchange C_5 X_M ; assocInvNat`,
is `assocInvNat_mid_isModif C_5 M A*` composed with `tensorIdRight_isModif_mid C_5 M A*` (`k6` is natural in the middle strand); `(k2a)`
and `(k2b)` are `whiskerNatRight` of the naturality of `L•` and of `blockInterchange C_5 M` (`whiskerNatRight_id_hom`). The assembly is
two interchanges with `bicategory` at the junctions. One of the three pieces of the heart `openingPref_eq` of
`lem_left_composite_opening_bridge` (`OpeningBridge`), which is proved from the three.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M : A ⟶ A)

/-- `(k2a)` is the naturality of `L•` at `M` under `− ⊗ U`, `whiskerNatRight` (`whiskerNatRight_id_hom`). -/
theorem kA2_hom_eq : (kA2 d M).hom = (whiskerNatRight (lunitInvNaturality M) (𝟙 d.dual)).hom := by
  rw [whiskerNatRight_id_hom]; rfl

/-- Half (a) of the M-move: `(k2a) ; (lunitInvTensor ▷ _) = (X_M ◁ lunitInvTensor) ; (lunitInvNaturality X_M ▷ a•) ;
(L•_R ◁ assocInvNat (𝟙 I) M (𝟙 A*))`, the modification axiom of Stay's `λ` for `L•` in its first variable
(`lunitInvTensor_block_isModif`). -/
theorem kA2_lunitInvTensor :
    (kA2 d M).hom ≫ (lunitInvTensor A d.dual).hom ▷ ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) =
      (M ⊗ₘ 𝟙 d.dual) ◁ (lunitInvTensor A d.dual).hom ⊗≫
        (lunitInvNaturality (M ⊗ₘ 𝟙 d.dual)).hom ▷ assocInv (unitObj B) A d.dual ⊗≫
        lunitInv (A ⊗ d.dual) ◁ (assocInvNat (𝟙 (unitObj B)) M (𝟙 d.dual)).hom ⊗≫
        𝟙 ((lunitInv (A ⊗ d.dual) ≫ assocInv (unitObj B) A d.dual) ≫ ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 d.dual)) := by
  have h := lunitInvTensor_block_isModif M d.dual
  unfold IsModif at h
  rw [kA2_hom_eq, ← h]
  simp only [compNat, bicategoricalComp, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id]
  bicategory

/-- `(k2b)` is the interchange of the blocks `C_5` and `M` under `− ⊗ U`, `whiskerNatRight` (`whiskerNatRight_id_hom`). -/
theorem kA3_hom_eq : (kA3 d M).hom = (whiskerNatRight (blockInterchange d.coev M) (𝟙 d.dual)).hom := by
  rw [whiskerNatRight_id_hom]; rfl

/-- `k6` is natural in `M`: the modification axiom from `aIN₀ ; (k2b)` to `blockInterchange C_5 X_M ; aIN_R`, from the naturality
of `a•_{(C_5, U, U)}` in the middle strand (`assocInvNat_mid_isModif`) and that of the unit constraint `tensorIdRight`
(`tensorIdRight_isModif_mid`), whiskered by `a•_{R,A,A*}`. -/
theorem kA6_isModif :
    IsModif
      (compNat (assocInvNat (𝟙 (unitObj B)) M (𝟙 d.dual)) (whiskerNatRight (blockInterchange d.coev M) (𝟙 d.dual)))
      (compNat (blockInterchange d.coev (M ⊗ₘ 𝟙 d.dual)) (assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)))
      (kA6 d).hom (kA6 d).hom :=
  (assocInvNat_mid_isModif d.coev M d.dual).symm.comp
    ((tensorIdRight_isModif_mid d.coev M d.dual).whiskerRight (assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)))

/-- Half (b) of the M-move: `(aIN₀ ▷ ((C_5 ⊗ U_A) ⊗ U)) ; (a• ◁ (k2b)) ; (k6 ▷ ((U_R ⊗ M) ⊗ U)) = ((U_I ⊗ X_M) ◁ k6) ;
(blockInterchange C_5 X_M ▷ a•) ; ((C_5 ⊗ U_R) ◁ aIN_R)`: `k6` is natural in `M` (`kA6_isModif`). -/
theorem kA3_kA6_interchange :
    𝟙 ((𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ assocInv (unitObj B) A d.dual ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual)) ⊗≫
        (assocInvNat (𝟙 (unitObj B)) M (𝟙 d.dual)).hom ▷ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ⊗≫
        assocInv (unitObj B) A d.dual ◁ (kA3 d M).hom ⊗≫
        (kA6 d).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ⊗≫
        𝟙 ((d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual)) =
      𝟙 ((𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ assocInv (unitObj B) A d.dual ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual)) ⊗≫
        (𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (kA6 d).hom ⊗≫
        (blockInterchange d.coev (M ⊗ₘ 𝟙 d.dual)).hom ▷ assocInv (A ⊗ d.dual) A d.dual ⊗≫
        (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ (assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)).hom ⊗≫
        𝟙 ((d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual)) := by
  have h := kA6_isModif d M
  unfold IsModif at h
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at h
  rw [← kA3_hom_eq] at h
  have h2 := congrArg (fun z => z ≫ (α_ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) (assocInv (A ⊗ d.dual) A d.dual)
    ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual)).hom) h.symm
  simp only [bicategoricalComp, Category.id_comp, Category.comp_id]
  calc _ = _ := ?_
    _ = _ := h2
    _ = _ := ?_
  · bicategory
  · bicategory

/-- (heart, piece M) **`lem_left_opening_m_move`**: G1 moves `M` first (`(k2a)`, `(k2b)`) and then converts
`L•_A ⊗ U` (`lunitInvTensor`, `k6`); the generator converts first (`lto₁`) and then carries `X_M` past `L•_R`
(`lunitInvNaturality`), past `C_5 ⊗ U_R` (`blockInterchange`) and past `a•_{R,A,A*}` (the naturality of `a•`). They agree by the
modification axiom of Stay's `λ` for `L•` (`lunitInvTensor` is a modification in its first variable) and the pseudofunctor axioms
of `⊗` against the naturality of `a•`. -/
theorem g1M_eq : g1M d M =
    whiskerLeftIso (M ⊗ₘ 𝟙 d.dual) (lto₁ d) ≪⊗≫
    whiskerRightIso (lunitInvNaturality (M ⊗ₘ 𝟙 d.dual))
      ((d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ blk d) ≪⊗≫
    whiskerLeftIso (lunitInv (A ⊗ d.dual)) (whiskerRightIso (blockInterchange d.coev (M ⊗ₘ 𝟙 d.dual))
      (assocInv (A ⊗ d.dual) A d.dual ≫ blk d)) ≪⊗≫
    whiskerLeftIso (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)))
      (whiskerRightIso (assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)) (blk d)) ≪⊗≫
    Iso.refl _ := by
  ext
  simp only [g1M, lto₁, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, Category.comp_id, whiskerLeft_comp]
  -- S1: `(k2b)` next to `lunitInvTensor`
  calc _ = 𝟙 ((M ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual)) ⊗≫
        (M ⊗ₘ 𝟙 d.dual) ◁ (triangleFivefold d).hom ⊗≫
        (kA2 d M).hom ▷ (((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ blk d) ⊗≫
        ((lunitInv A ⊗ₘ 𝟙 d.dual) ◁ ((kA3 d M).hom ▷ blk d) ≫
          (lunitInvTensor A d.dual).hom ▷
            ((((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual)) ≫ blk d)) ⊗≫
        lunitInv (A ⊗ d.dual) ◁ ((kA6 d).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d)) ⊗≫
        𝟙 (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫
          ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d) := by
        simp only [bicategoricalComp, Category.assoc, Category.id_comp, Category.comp_id]
        bicategory
    _ = 𝟙 ((M ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual)) ⊗≫
        (M ⊗ₘ 𝟙 d.dual) ◁ (triangleFivefold d).hom ⊗≫
        (kA2 d M).hom ▷ (((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ blk d) ⊗≫
        ((lunitInvTensor A d.dual).hom ▷
            ((((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual)) ≫ blk d) ≫
          (lunitInv (A ⊗ d.dual) ≫ assocInv (unitObj B) A d.dual) ◁ ((kA3 d M).hom ▷ blk d)) ⊗≫
        lunitInv (A ⊗ d.dual) ◁ ((kA6 d).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d)) ⊗≫
        𝟙 (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫
          ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d) := by
        rw [whisker_exchange]
    -- S3: half (a)
    _ = 𝟙 ((M ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual)) ⊗≫
        (M ⊗ₘ 𝟙 d.dual) ◁ (triangleFivefold d).hom ⊗≫
        ((kA2 d M).hom ≫ (lunitInvTensor A d.dual).hom ▷ ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 d.dual)) ▷
          (((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ blk d) ⊗≫
        (lunitInv (A ⊗ d.dual) ≫ assocInv (unitObj B) A d.dual) ◁ ((kA3 d M).hom ▷ blk d) ⊗≫
        lunitInv (A ⊗ d.dual) ◁ ((kA6 d).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d)) ⊗≫
        𝟙 (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫
          ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d) := by
        simp only [bicategoricalComp, Category.assoc, Category.id_comp, Category.comp_id,
          comp_whiskerRight]
        bicategory
    _ = 𝟙 ((M ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual)) ⊗≫
        (M ⊗ₘ 𝟙 d.dual) ◁ (triangleFivefold d).hom ⊗≫
        ((M ⊗ₘ 𝟙 d.dual) ◁ (lunitInvTensor A d.dual).hom ⊗≫
          (lunitInvNaturality (M ⊗ₘ 𝟙 d.dual)).hom ▷ assocInv (unitObj B) A d.dual ⊗≫
          lunitInv (A ⊗ d.dual) ◁ (assocInvNat (𝟙 (unitObj B)) M (𝟙 d.dual)).hom ⊗≫
          𝟙 ((lunitInv (A ⊗ d.dual) ≫ assocInv (unitObj B) A d.dual) ≫ ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 d.dual))) ▷
          (((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ blk d) ⊗≫
        (lunitInv (A ⊗ d.dual) ≫ assocInv (unitObj B) A d.dual) ◁ ((kA3 d M).hom ▷ blk d) ⊗≫
        lunitInv (A ⊗ d.dual) ◁ ((kA6 d).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d)) ⊗≫
        𝟙 (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫
          ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d) := by
        rw [kA2_lunitInvTensor]
    -- S5: half (b)
    _ = 𝟙 ((M ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual)) ⊗≫
        (M ⊗ₘ 𝟙 d.dual) ◁ (triangleFivefold d).hom ⊗≫
        (M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInvTensor A d.dual).hom ▷ (((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ blk d)) ⊗≫
        (lunitInvNaturality (M ⊗ₘ 𝟙 d.dual)).hom ▷
          (assocInv (unitObj B) A d.dual ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ blk d) ⊗≫
        lunitInv (A ⊗ d.dual) ◁
          ((𝟙 ((𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ assocInv (unitObj B) A d.dual ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual)) ⊗≫
            (assocInvNat (𝟙 (unitObj B)) M (𝟙 d.dual)).hom ▷ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ⊗≫
            assocInv (unitObj B) A d.dual ◁ (kA3 d M).hom ⊗≫
            (kA6 d).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ⊗≫
            𝟙 ((d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫
              ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual))) ▷ blk d) ⊗≫
        𝟙 (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫
          ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d) := by
        simp only [bicategoricalComp, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
          comp_whiskerRight]
        bicategory
    _ = 𝟙 ((M ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual)) ⊗≫
        (M ⊗ₘ 𝟙 d.dual) ◁ (triangleFivefold d).hom ⊗≫
        (M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInvTensor A d.dual).hom ▷ (((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ blk d)) ⊗≫
        (lunitInvNaturality (M ⊗ₘ 𝟙 d.dual)).hom ▷
          (assocInv (unitObj B) A d.dual ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ blk d) ⊗≫
        lunitInv (A ⊗ d.dual) ◁
          ((𝟙 ((𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ assocInv (unitObj B) A d.dual ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual)) ⊗≫
            (𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (kA6 d).hom ⊗≫
            (blockInterchange d.coev (M ⊗ₘ 𝟙 d.dual)).hom ▷ assocInv (A ⊗ d.dual) A d.dual ⊗≫
            (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ (assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)).hom ⊗≫
            𝟙 ((d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫
              ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual))) ▷ blk d) ⊗≫
        𝟙 (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫
          ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d) := by
        rw [kA3_kA6_interchange]
    -- S7: `k6` before the naturality of `L•`
    _ = 𝟙 ((M ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual)) ⊗≫
        (M ⊗ₘ 𝟙 d.dual) ◁ (triangleFivefold d).hom ⊗≫
        (M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInvTensor A d.dual).hom ▷ (((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ blk d)) ⊗≫
        ((lunitInvNaturality (M ⊗ₘ 𝟙 d.dual)).hom ▷
            ((assocInv (unitObj B) A d.dual ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual)) ≫ blk d) ≫
          (lunitInv (A ⊗ d.dual) ≫ (𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((kA6 d).hom ▷ blk d)) ⊗≫
        lunitInv (A ⊗ d.dual) ◁ ((blockInterchange d.coev (M ⊗ₘ 𝟙 d.dual)).hom ▷
          (assocInv (A ⊗ d.dual) A d.dual ≫ blk d)) ⊗≫
        (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))) ◁
          ((assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)).hom ▷ blk d) ⊗≫
        𝟙 (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫
          ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d) := by
        simp only [bicategoricalComp, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
          comp_whiskerRight]
        bicategory
    _ = 𝟙 ((M ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual)) ⊗≫
        (M ⊗ₘ 𝟙 d.dual) ◁ (triangleFivefold d).hom ⊗≫
        (M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInvTensor A d.dual).hom ▷ (((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ blk d)) ⊗≫
        (((M ⊗ₘ 𝟙 d.dual) ≫ lunitInv (A ⊗ d.dual)) ◁ ((kA6 d).hom ▷ blk d) ≫
          (lunitInvNaturality (M ⊗ₘ 𝟙 d.dual)).hom ▷
            (((d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual) ≫ blk d)) ⊗≫
        lunitInv (A ⊗ d.dual) ◁ ((blockInterchange d.coev (M ⊗ₘ 𝟙 d.dual)).hom ▷
          (assocInv (A ⊗ d.dual) A d.dual ≫ blk d)) ⊗≫
        (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))) ◁
          ((assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)).hom ▷ blk d) ⊗≫
        𝟙 (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫
          ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d) := by
        rw [← whisker_exchange]
    _ = _ := by
        simp only [bicategoricalComp, Category.assoc, Category.id_comp, Category.comp_id]
        bicategory

end TwoDualizableData

end Cattrace
