import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkRegroupTensorCore
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkRegroupTensorNest

/-! # The sink block law, generic in the sink (`SinkRegroupTensor`)

Node `lem_sink_regroup_tensor` (G1, under G3's text protocol for af404's `lowerOpen_sinkBlock`). `sinkRegroupR_tensor`: the
two 2-isomorphisms `(Φ_T• ⊗ U_R) ⊙ ((Q ⊗ U_T) ⊗ U_R) ⊙ a_{W,T,R} ≅ Φ ⊙ (U_W ⊗ E_{T⊗R})` of the frozen file's (SinkH) agree,
generic in the sink `F : y₁ ⊗ y₂ ⟶ I`; `lowerOpen_sinkBlock` (LowerOpenUnnest) is `sinkRegroupR_tensor A d.dual A d.dual R d.ev`.
Proof: `sinkBlock_lhs_reduced` (the left side through (A-L1), `assocNat_mid_split`, (A-L2)), `sinkBlock_rhs_reduced` (the
right side through `assocUnit_boxLower`, `sinkRegroupR_eq_sinkPass`, the core law `sinkPass_tensor` read backwards and
`nestAssocInv_demate`), `sinkBlock_reduced_sides_eq` (the two reduced sides: whisker exchanges of blocks on disjoint strands and
`assocNat_assocInv_mid_demate` read backwards). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

section LhsReduced

section AL
variable (W y₁ y₂ T R : B) (F : y₁ ⊗ y₂ ⟶ unitObj B)

set_option hygiene false in
local notation "E_" X => (assocInv y₁ y₂ X ≫ (F ⊗ₘ 𝟙 X) ≫ lunit X)
set_option hygiene false in
local notation "E'_" X => ((F ⊗ₘ 𝟙 X) ≫ lunit X)
set_option hygiene false in
local notation "Q" => ((𝟙 W ⊗ₘ F) ≫ runit W)
set_option hygiene false in
local notation "M" => (W ⊗ (y₁ ⊗ y₂))
set_option hygiene false in
local notation "n_" X => srcNestInv W y₁ y₂ X
set_option hygiene false in
local notation "Φ" => (assoc W (y₁ ⊗ (y₂ ⊗ T)) R ≫ (𝟙 W ⊗ₘ assoc y₁ (y₂ ⊗ T) R) ≫ (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ assoc y₂ T R)))
set_option hygiene false in
local notation "S1BLOCK" =>
  ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit y₁ (y₂ ⊗ T) R) ((E_ T) ⊗ₘ 𝟙 R) ≪⊗≫
        whiskerLeftIso (assoc y₁ (y₂ ⊗ T) R)
          (whiskerRightIso (whiskerLeftEquivUnit y₁ (assocUnit y₂ T R))
            (assocInv y₁ (y₂ ⊗ T) R ≫ ((E_ T) ⊗ₘ 𝟙 R))) ≪⊗≫
        whiskerLeftIso (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R)) (sinkRegroup F T R).symm ≪⊗≫ Iso.refl _ :
        (E_ T) ⊗ₘ 𝟙 R ≅ assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R) ≫ (E_ (T ⊗ R)))
set_option hygiene false in
local notation "a•T" => assocInv y₁ y₂ T
set_option hygiene false in
local notation "aT" => assoc y₁ y₂ T
set_option hygiene false in
local notation "aY" => assoc (y₁ ⊗ y₂) T R
set_option hygiene false in
local notation "aTR" => assoc y₁ y₂ (T ⊗ R)
set_option hygiene false in
local notation "a•TR" => assocInv y₁ y₂ (T ⊗ R)
set_option hygiene false in
local notation "p̃" => (𝟙 W ⊗ₘ assocInv y₁ y₂ (T ⊗ R))
set_option hygiene false in
local notation "φ₁" => assoc W (y₁ ⊗ (y₂ ⊗ T)) R
set_option hygiene false in
local notation "φ₂" => (𝟙 W ⊗ₘ assoc y₁ (y₂ ⊗ T) R)
set_option hygiene false in
local notation "φ₃" => (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ assoc y₂ T R))
set_option hygiene false in
local notation "D̃" => (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 (T ⊗ R)) ≫ lunit (T ⊗ R)))
set_option hygiene false in
local notation "D" => (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T))
set_option hygiene false in
local notation "p" => (𝟙 W ⊗ₘ assocInv y₁ y₂ T)
set_option hygiene false in
local notation "q" => assocInv W (y₁ ⊗ y₂) T
set_option hygiene false in
local notation "q'" => assoc W (y₁ ⊗ y₂) T
set_option hygiene false in
local notation "aW" => assoc W T R
set_option hygiene false in
local notation "B₀" => ((Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "sPT" => sinkPass W F T
set_option hygiene false in
local notation "X₀" => ((((n_ T) ⊗ₘ 𝟙 R) ≫ B₀) ≫ aW)
set_option hygiene false in
local notation "Y₀" => (Φ ≫ (𝟙 W ⊗ₘ (E_ (T ⊗ R))))
set_option hygiene false in
local notation "sN" => (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R))
set_option hygiene false in
local notation "Ku" => ((ρ_ (𝟙 W ⊗ₘ aY)).inv ≫ (𝟙 W ⊗ₘ aY) ◁ (whiskerLeftEquivUnit W (assocUnit y₁ y₂ (T ⊗ R))).hom ≫
  (α_ _ _ _).inv ≫ ((tensorLeftComp W aY aTR).hom ≫ (tlWhisk W (pentagonator y₁ y₂ T R)).inv ≫
    (tensorLeftComp W (aT ⊗ₘ 𝟙 R) sN).inv) ▷ p̃ ≫ (α_ _ _ _).hom ≫
  (𝟙 W ⊗ₘ (aT ⊗ₘ 𝟙 R)) ◁ (tensorLeftComp W sN a•TR).hom)
set_option hygiene false in
local notation "cR" => ((tensorLeftComp W (a•T ⊗ₘ 𝟙 R) (aT ⊗ₘ 𝟙 R)).hom ≫
  (tlWhisk W (whiskerRightEquivCounit (assocCounit y₁ y₂ T) R)).hom ≫ ((tensorFun B).mapId (W, (y₁ ⊗ (y₂ ⊗ T)) ⊗ R)).hom)


set_option maxHeartbeats 4000000 in
/-- (A-L) The left side of the generic sink block law, reduced: (A-L1) for the `⊗ U_R` part, `assocNat_mid_split` at
`E_T = a• ⊙ E'_T`, (A-L2) for the `U_W ⊗ −` part; the tensorators of the split cancel against those of (A-L2). -/
theorem sinkBlock_lhs_reduced :
    (whiskerRightIso (tensorRightComp (n_ T) (Q ⊗ₘ 𝟙 T) R ≪≫ trWhisk (sinkRegroupR F W T).symm R) (assoc W T R) ≪≫
      (assocNat (𝟙 W) (E_ T) (𝟙 R) ≪⊗≫
        whiskerLeftIso (assoc W (y₁ ⊗ (y₂ ⊗ T)) R)
          (tlWhisk W (((λ_ _).symm ≪≫
              whiskerRightIso (assocUnit y₁ (y₂ ⊗ T) R) ((E_ T) ⊗ₘ 𝟙 R) ≪⊗≫
              whiskerLeftIso (assoc y₁ (y₂ ⊗ T) R)
                (whiskerRightIso (whiskerLeftEquivUnit y₁ (assocUnit y₂ T R))
                  (assocInv y₁ (y₂ ⊗ T) R ≫ ((E_ T) ⊗ₘ 𝟙 R))) ≪⊗≫
              whiskerLeftIso (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R)) (sinkRegroup F T R).symm ≪⊗≫ Iso.refl _ :
              (E_ T) ⊗ₘ 𝟙 R ≅ assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R) ≫ (E_ (T ⊗ R)))) ≪≫
            (tensorLeftComp₃ W _ _ _).symm) ≪⊗≫ Iso.refl _ :
        ((𝟙 W ⊗ₘ (E_ T)) ⊗ₘ 𝟙 R) ≫ assoc W T R ≅ Φ ≫ (𝟙 W ⊗ₘ (E_ (T ⊗ R)))) : X₀ ≅ Y₀).hom =
    𝟙 X₀ ⊗≫ ((n_ T) ⊗ₘ 𝟙 R) ◁ ((trWhisk sPT R).inv ▷ aW) ⊗≫
      (tensorRightComp p q R).inv ▷ (((q' ≫ D) ⊗ₘ 𝟙 R) ≫ aW) ⊗≫
      (p ⊗ₘ 𝟙 R) ◁ ((q ⊗ₘ 𝟙 R) ◁ ((tensorRightComp q' D R).inv ▷ aW)) ⊗≫
      (p ⊗ₘ 𝟙 R) ◁ ((whiskerRightEquivCounit (assocCounit W (y₁ ⊗ y₂) T) R).hom ▷ ((D ⊗ₘ 𝟙 R) ≫ aW)) ⊗≫
      (p ⊗ₘ 𝟙 R) ◁ (assocNat (𝟙 W) (E'_ T) (𝟙 R)).hom ⊗≫
      (assocNat (𝟙 W) a•T (𝟙 R)).hom ▷ (𝟙 W ⊗ₘ ((E'_ T) ⊗ₘ 𝟙 R)) ⊗≫
      φ₁ ◁ ((𝟙 W ⊗ₘ (a•T ⊗ₘ 𝟙 R)) ◁
        ((tlWhisk W (sinkLettersReg F T R)).hom ≫ (tensorLeftComp W aY (E'_ (T ⊗ R))).inv)) ⊗≫
      φ₁ ◁ ((𝟙 W ⊗ₘ (a•T ⊗ₘ 𝟙 R)) ◁ (Ku ▷ D̃)) ⊗≫
      φ₁ ◁ (cR ▷ ((𝟙 W ⊗ₘ (sN ≫ a•TR)) ≫ D̃)) ⊗≫
      φ₁ ◁ ((tensorLeftComp W sN a•TR).inv ▷ D̃) ⊗≫
      φ₁ ◁ ((𝟙 W ⊗ₘ sN) ◁ (tensorLeftComp W a•TR (E'_ (T ⊗ R))).hom) ⊗≫
      φ₁ ◁ ((tensorLeftComp W (assoc y₁ (y₂ ⊗ T) R) (𝟙 y₁ ⊗ₘ assoc y₂ T R)).inv ▷ (𝟙 W ⊗ₘ (E_ (T ⊗ R)))) ⊗≫
      𝟙 Y₀ := by
  rw [assocNat_mid_split]
  trans ((tensorRightComp (n_ T) (Q ⊗ₘ 𝟙 T) R ≪≫ trWhisk (sinkRegroupR F W T).symm R).hom ▷ aW ≫
      (trWhisk (tensorLeftComp W (assocInv y₁ y₂ T) ((F ⊗ₘ 𝟙 T) ≫ lunit T)).symm R ≪≫
        (tensorRightComp (𝟙 W ⊗ₘ assocInv y₁ y₂ T) (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T)) R).symm).hom ▷ aW) ≫
      (squarePaste (assocNat (𝟙 W) a•T (𝟙 R)) (assocNat (𝟙 W) (E'_ T) (𝟙 R))).hom ≫
      φ₁ ◁ ((tensorLeftComp W (a•T ⊗ₘ 𝟙 R) ((E'_ T) ⊗ₘ 𝟙 R)).hom ≫ (tlWhisk W (tensorRightComp a•T (E'_ T) R)).hom) ≫
      φ₁ ◁ ((tlWhisk W (S1BLOCK)).hom ≫
        (tensorLeftComp₃ W (assoc y₁ (y₂ ⊗ T) R) (𝟙 y₁ ⊗ₘ assoc y₂ T R) (E_ (T ⊗ R))).inv) ⊗≫ 𝟙 Y₀
  · simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.refl_hom,
      bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
      BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso,
      BicategoricalCoherence.tensorRight'_iso, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
    bicategory
  · rw [sinkBlock_lhs_tensor_part, sinkBlock_lhs_whisker_part, squarePaste_hom]
    dsimp only [srcNestInv]
    simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
      BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso,
      BicategoricalCoherence.tensorRight'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv,
      Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
      Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight,
      whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
    bicategory

end AL

end LhsReduced

section RhsReduced

section AR
variable (W y₁ y₂ T R : B) (F : y₁ ⊗ y₂ ⟶ unitObj B)

set_option hygiene false in
local notation "E_" X => (assocInv y₁ y₂ X ≫ (F ⊗ₘ 𝟙 X) ≫ lunit X)
set_option hygiene false in
local notation "E'_" X => ((F ⊗ₘ 𝟙 X) ≫ lunit X)
set_option hygiene false in
local notation "Q" => ((𝟙 W ⊗ₘ F) ≫ runit W)
set_option hygiene false in
local notation "M" => (W ⊗ (y₁ ⊗ y₂))
set_option hygiene false in
local notation "n_" X => srcNestInv W y₁ y₂ X
set_option hygiene false in
local notation "Φ" => (assoc W (y₁ ⊗ (y₂ ⊗ T)) R ≫ (𝟙 W ⊗ₘ assoc y₁ (y₂ ⊗ T) R) ≫ (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ assoc y₂ T R)))
set_option hygiene false in
local notation "NAI" =>
          (Iso.refl _ ≪⊗≫
            whiskerLeftIso (((n_ T) ⊗ₘ 𝟙 R) ≫ assoc M T R) (srcNestCounit W y₁ y₂ (T ⊗ R)).symm ≪⊗≫
            whiskerLeftIso ((n_ T) ⊗ₘ 𝟙 R)
              (whiskerRightIso
                (whiskerRightIso (tensorRightComp (assoc W (y₁ ⊗ y₂) T) (𝟙 W ⊗ₘ assoc y₁ y₂ T) R).symm _ ≪⊗≫
                  whiskerLeftIso (assoc W (y₁ ⊗ y₂) T ⊗ₘ 𝟙 R)
                    (whiskerRightIso (assocNat (𝟙 W) (assoc y₁ y₂ T) (𝟙 R))
                      ((𝟙 W ⊗ₘ assoc y₁ (y₂ ⊗ T) R) ≫ (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ assoc y₂ T R)))) ≪⊗≫
                  whiskerLeftIso ((assoc W (y₁ ⊗ y₂) T ⊗ₘ 𝟙 R) ≫ assoc W ((y₁ ⊗ y₂) ⊗ T) R)
                    (tensorLeftComp₃ W (assoc y₁ y₂ T ⊗ₘ 𝟙 R) (assoc y₁ (y₂ ⊗ T) R) (𝟙 y₁ ⊗ₘ assoc y₂ T R) ≪≫
                      tlWhisk W (pentagonator y₁ y₂ T R) ≪≫
                      (tensorLeftComp W (assoc (y₁ ⊗ y₂) T R) (assoc y₁ y₂ (T ⊗ R))).symm) ≪⊗≫
                  whiskerRightIso (pentagonator W (y₁ ⊗ y₂) T R) (𝟙 W ⊗ₘ assoc y₁ y₂ (T ⊗ R)) ≪⊗≫ Iso.refl _ :
                  (srcNest W y₁ y₂ T ⊗ₘ 𝟙 R) ≫ Φ ≅ assoc M T R ≫ srcNest W y₁ y₂ (T ⊗ R)).symm
                (n_ (T ⊗ R))) ≪⊗≫
            whiskerRightIso
              (tensorRightComp (n_ T) (srcNest W y₁ y₂ T) R ≪≫ trWhisk (srcNestUnit W y₁ y₂ T).symm R ≪≫
                (tensorFun B).mapId (W ⊗ (y₁ ⊗ (y₂ ⊗ T)), R))
              (Φ ≫ (n_ (T ⊗ R))) ≪⊗≫ Iso.refl _ :
            ((n_ T) ⊗ₘ 𝟙 R) ≫ assoc M T R ≅ Φ ≫ (n_ (T ⊗ R)))
set_option hygiene false in
local notation "BL" =>
          (Iso.refl _ ≪⊗≫ whiskerRightIso ((assocInvNat Q (𝟙 T) (𝟙 R)).symm ≪≫
              whiskerRightIso (tensorIdRight Q T R) (assocInv W T R)) (assoc W T R) ≪⊗≫
            whiskerLeftIso (Q ⊗ₘ 𝟙 (T ⊗ R)) (assocCounit W T R) ≪⊗≫ Iso.refl _ :
            assocInv M T R ≫ ((Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R) ≫ assoc W T R ≅ Q ⊗ₘ 𝟙 (T ⊗ R))
set_option hygiene false in
local notation "A2R" =>
  (tensorRightComp (𝟙 W ⊗ₘ assocInv y₁ y₂ T) (assocInv W (y₁ ⊗ y₂) T) R).inv ▷
          ((assoc W (y₁ ⊗ y₂) T ⊗ₘ 𝟙 R) ≫ assoc W ((y₁ ⊗ y₂) ⊗ T) R ≫ (𝟙 W ⊗ₘ assoc (y₁ ⊗ y₂) T R)) ⊗≫
        ((𝟙 W ⊗ₘ assocInv y₁ y₂ T) ⊗ₘ 𝟙 R) ◁
          ((whiskerRightEquivCounit (assocCounit W (y₁ ⊗ y₂) T) R).hom ▷
            (assoc W ((y₁ ⊗ y₂) ⊗ T) R ≫ (𝟙 W ⊗ₘ assoc (y₁ ⊗ y₂) T R))) ⊗≫
        (((𝟙 W ⊗ₘ assocInv y₁ y₂ T) ⊗ₘ 𝟙 R) ≫ assoc W ((y₁ ⊗ y₂) ⊗ T) R ≫ (𝟙 W ⊗ₘ assoc (y₁ ⊗ y₂) T R)) ◁
          (whiskerLeftEquivUnit W (assocUnit y₁ y₂ (T ⊗ R))).hom ⊗≫
        (((𝟙 W ⊗ₘ assocInv y₁ y₂ T) ⊗ₘ 𝟙 R) ≫ assoc W ((y₁ ⊗ y₂) ⊗ T) R) ◁
          (((tensorLeftComp W (assoc (y₁ ⊗ y₂) T R) (assoc y₁ y₂ (T ⊗ R))).hom ≫
            (tlWhisk W (pentagonator y₁ y₂ T R)).inv ≫
            (tensorLeftComp₃ W (assoc y₁ y₂ T ⊗ₘ 𝟙 R) (assoc y₁ (y₂ ⊗ T) R) (𝟙 y₁ ⊗ₘ assoc y₂ T R)).inv) ▷
            (𝟙 W ⊗ₘ assocInv y₁ y₂ (T ⊗ R))) ⊗≫
        ((𝟙 W ⊗ₘ assocInv y₁ y₂ T) ⊗ₘ 𝟙 R) ◁
          ((assocNat (𝟙 W) (assoc y₁ y₂ T) (𝟙 R)).inv ▷
            ((𝟙 W ⊗ₘ assoc y₁ (y₂ ⊗ T) R) ≫ (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ assoc y₂ T R)) ≫ (𝟙 W ⊗ₘ assocInv y₁ y₂ (T ⊗ R)))) ⊗≫
        ((tensorRightComp (𝟙 W ⊗ₘ assocInv y₁ y₂ T) (𝟙 W ⊗ₘ assoc y₁ y₂ T) R).hom ≫
          (trWhisk (whiskerLeftEquivCounit W (assocCounit y₁ y₂ T)) R).hom ≫
          ((tensorFun B).mapId (W ⊗ (y₁ ⊗ (y₂ ⊗ T)), R)).hom) ▷ (Φ ≫ (𝟙 W ⊗ₘ assocInv y₁ y₂ (T ⊗ R))) ⊗≫
        𝟙 (Φ ≫ (𝟙 W ⊗ₘ assocInv y₁ y₂ (T ⊗ R)))
set_option hygiene false in
local notation "q'" => assoc W (y₁ ⊗ y₂) T
set_option hygiene false in
local notation "p̃" => (𝟙 W ⊗ₘ assocInv y₁ y₂ (T ⊗ R))
set_option hygiene false in
local notation "q̃'" => assoc W (y₁ ⊗ y₂) (T ⊗ R)
set_option hygiene false in
local notation "r" => assoc W ((y₁ ⊗ y₂) ⊗ T) R
set_option hygiene false in
local notation "aW" => assoc W T R
set_option hygiene false in
local notation "aM" => assoc (W ⊗ (y₁ ⊗ y₂)) T R
set_option hygiene false in
local notation "aY" => assoc (y₁ ⊗ y₂) T R
set_option hygiene false in
local notation "D" => (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T))
set_option hygiene false in
local notation "D̃" => (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 (T ⊗ R)) ≫ lunit (T ⊗ R)))
set_option hygiene false in
local notation "B₀" => ((Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "Q₁" => (Q ⊗ₘ 𝟙 (T ⊗ R))
set_option hygiene false in
local notation "sPT" => sinkPass W F T
set_option hygiene false in
local notation "sPTR" => sinkPass W F (T ⊗ R)
set_option hygiene false in
local notation "εTR" => (assocCounit W (y₁ ⊗ y₂) (T ⊗ R)).hom
set_option hygiene false in
local notation "X₀" => ((((n_ T) ⊗ₘ 𝟙 R) ≫ B₀) ≫ aW)
set_option hygiene false in
local notation "Y₀" => (Φ ≫ (𝟙 W ⊗ₘ (E_ (T ⊗ R))))
set_option hygiene false in
local notation "RHSC" => (whiskerRightIso (trWhisk (sinkPass W F T) R) (assoc W T R) ≪⊗≫
      (assocNat ((𝟙 W ⊗ₘ F) ≫ runit W) (𝟙 T) (𝟙 R) ≪≫
        whiskerLeftIso (assoc (W ⊗ (y₁ ⊗ y₂)) T R) (tensorIdRight ((𝟙 W ⊗ₘ F) ≫ runit W) T R)) ≪⊗≫
      whiskerLeftIso (assoc (W ⊗ (y₁ ⊗ y₂)) T R) (sinkPass W F (T ⊗ R)).symm ≪⊗≫ Iso.refl _ :
      ((assoc W (y₁ ⊗ y₂) T ≫ (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗ₘ 𝟙 R) ≫ assoc W T R ≅
        (assoc (W ⊗ (y₁ ⊗ y₂)) T R ≫ assoc W (y₁ ⊗ y₂) (T ⊗ R)) ≫ (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 (T ⊗ R)) ≫ lunit (T ⊗ R))))
set_option hygiene false in
local notation "LHSC" => (whiskerRightIso (tensorRightComp (assoc W (y₁ ⊗ y₂) T) (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T)) R).symm (assoc W T R) ≪⊗≫
      whiskerLeftIso (assoc W (y₁ ⊗ y₂) T ⊗ₘ 𝟙 R) (assocNat (𝟙 W) ((F ⊗ₘ 𝟙 T) ≫ lunit T) (𝟙 R)) ≪⊗≫
      whiskerLeftIso ((assoc W (y₁ ⊗ y₂) T ⊗ₘ 𝟙 R) ≫ assoc W ((y₁ ⊗ y₂) ⊗ T) R)
        (tlWhisk W (sinkLettersReg F T R) ≪≫
          (tensorLeftComp W (assoc (y₁ ⊗ y₂) T R) ((F ⊗ₘ 𝟙 (T ⊗ R)) ≫ lunit (T ⊗ R))).symm) ≪⊗≫
      whiskerRightIso (pentagonator W (y₁ ⊗ y₂) T R) (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 (T ⊗ R)) ≫ lunit (T ⊗ R))) ≪⊗≫ Iso.refl _ :
      ((assoc W (y₁ ⊗ y₂) T ≫ (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗ₘ 𝟙 R) ≫ assoc W T R ≅
        (assoc (W ⊗ (y₁ ⊗ y₂)) T R ≫ assoc W (y₁ ⊗ y₂) (T ⊗ R)) ≫ (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 (T ⊗ R)) ≫ lunit (T ⊗ R))))
set_option hygiene false in
local notation "A2LHS" => (((n_ T) ⊗ₘ 𝟙 R) ◁ (pentagonator W (y₁ ⊗ y₂) T R).hom ≫ (α_ _ _ _).inv ≫
      (NAI).hom ▷ assoc W (y₁ ⊗ y₂) (T ⊗ R) ≫ (α_ _ _ _).hom ≫
      Φ ◁ ((α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ assocInv y₁ y₂ (T ⊗ R)) ◁ (assocCounit W (y₁ ⊗ y₂) (T ⊗ R)).hom ≫
        (ρ_ (𝟙 W ⊗ₘ assocInv y₁ y₂ (T ⊗ R))).hom))

set_option maxHeartbeats 4000000 in
/-- (A-R) The right side of the generic sink block law, reduced: the unit of `a_{M,T,R}` with the box lowering is
`a_{(Q,U,U)}` and the unit constraint (`assocUnit_boxLower`), `sinkRegroupR` at `T ⊗ R` is de-mated
(`sinkRegroupR_eq_sinkPass`), `nestAssocInv` is exchanged with `sinkPass⁻¹`, the core law `sinkPass_tensor` replaces
`a_{(Q,U,U)}`, the unit constraint and `sinkPass⁻¹` by its left side, and (A2) `nestAssocInv_demate` de-mates the rest. -/
theorem sinkBlock_rhs_reduced :
    (Iso.refl _ ≪⊗≫
      whiskerLeftIso ((n_ T) ⊗ₘ 𝟙 R)
        (whiskerRightIso (assocUnit M T R) (((Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R) ≫ assoc W T R)) ≪⊗≫
      whiskerLeftIso (((n_ T) ⊗ₘ 𝟙 R) ≫ assoc M T R)
        (Iso.refl _ ≪⊗≫ whiskerRightIso ((assocInvNat Q (𝟙 T) (𝟙 R)).symm ≪≫
            whiskerRightIso (tensorIdRight Q T R) (assocInv W T R)) (assoc W T R) ≪⊗≫
          whiskerLeftIso (Q ⊗ₘ 𝟙 (T ⊗ R)) (assocCounit W T R) ≪⊗≫ Iso.refl _ :
          assocInv M T R ≫ ((Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R) ≫ assoc W T R ≅ Q ⊗ₘ 𝟙 (T ⊗ R)) ≪⊗≫
      whiskerRightIso
        (Iso.refl _ ≪⊗≫
          whiskerLeftIso (((n_ T) ⊗ₘ 𝟙 R) ≫ assoc M T R) (srcNestCounit W y₁ y₂ (T ⊗ R)).symm ≪⊗≫
          whiskerLeftIso ((n_ T) ⊗ₘ 𝟙 R)
            (whiskerRightIso
              (whiskerRightIso (tensorRightComp (assoc W (y₁ ⊗ y₂) T) (𝟙 W ⊗ₘ assoc y₁ y₂ T) R).symm _ ≪⊗≫
                whiskerLeftIso (assoc W (y₁ ⊗ y₂) T ⊗ₘ 𝟙 R)
                  (whiskerRightIso (assocNat (𝟙 W) (assoc y₁ y₂ T) (𝟙 R))
                    ((𝟙 W ⊗ₘ assoc y₁ (y₂ ⊗ T) R) ≫ (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ assoc y₂ T R)))) ≪⊗≫
                whiskerLeftIso ((assoc W (y₁ ⊗ y₂) T ⊗ₘ 𝟙 R) ≫ assoc W ((y₁ ⊗ y₂) ⊗ T) R)
                  (tensorLeftComp₃ W (assoc y₁ y₂ T ⊗ₘ 𝟙 R) (assoc y₁ (y₂ ⊗ T) R) (𝟙 y₁ ⊗ₘ assoc y₂ T R) ≪≫
                    tlWhisk W (pentagonator y₁ y₂ T R) ≪≫
                    (tensorLeftComp W (assoc (y₁ ⊗ y₂) T R) (assoc y₁ y₂ (T ⊗ R))).symm) ≪⊗≫
                whiskerRightIso (pentagonator W (y₁ ⊗ y₂) T R) (𝟙 W ⊗ₘ assoc y₁ y₂ (T ⊗ R)) ≪⊗≫ Iso.refl _ :
                (srcNest W y₁ y₂ T ⊗ₘ 𝟙 R) ≫ Φ ≅ assoc M T R ≫ srcNest W y₁ y₂ (T ⊗ R)).symm
              (n_ (T ⊗ R))) ≪⊗≫
          whiskerRightIso
            (tensorRightComp (n_ T) (srcNest W y₁ y₂ T) R ≪≫ trWhisk (srcNestUnit W y₁ y₂ T).symm R ≪≫
              (tensorFun B).mapId (W ⊗ (y₁ ⊗ (y₂ ⊗ T)), R))
            (Φ ≫ (n_ (T ⊗ R))) ≪⊗≫ Iso.refl _ :
          ((n_ T) ⊗ₘ 𝟙 R) ≫ assoc M T R ≅ Φ ≫ (n_ (T ⊗ R)))
        (Q ⊗ₘ 𝟙 (T ⊗ R)) ≪⊗≫
      whiskerLeftIso Φ (sinkRegroupR F W (T ⊗ R)).symm ≪⊗≫ Iso.refl _ : X₀ ≅ Y₀).hom =
    𝟙 X₀ ⊗≫ ((n_ T) ⊗ₘ 𝟙 R) ◁ ((trWhisk sPT R).inv ▷ aW) ⊗≫
      ((n_ T) ⊗ₘ 𝟙 R) ◁ ((tensorRightComp q' D R).inv ▷ aW) ⊗≫
      ((n_ T) ⊗ₘ 𝟙 R) ◁ ((q' ⊗ₘ 𝟙 R) ◁ (assocNat (𝟙 W) (E'_ T) (𝟙 R)).hom) ⊗≫
      ((n_ T) ⊗ₘ 𝟙 R) ◁ (((q' ⊗ₘ 𝟙 R) ≫ r) ◁
        ((tlWhisk W (sinkLettersReg F T R)).hom ≫ (tensorLeftComp W aY (E'_ (T ⊗ R))).inv)) ⊗≫
      (A2R) ▷ D̃ ⊗≫ Φ ◁ (tensorLeftComp W (assocInv y₁ y₂ (T ⊗ R)) (E'_ (T ⊗ R))).hom ⊗≫ 𝟙 Y₀ := by
  have exN := whisker_exchange (NAI).hom (sPTR).inv
  calc _ = 𝟙 X₀ ⊗≫ ((n_ T) ⊗ₘ 𝟙 R) ◁ ((λ_ (B₀ ≫ aW)).inv ≫ (assocUnit M T R).hom ▷ (B₀ ≫ aW) ≫ (α_ _ _ _).hom ≫
            aM ◁ (BL).hom) ⊗≫ (NAI).hom ▷ Q₁ ⊗≫ Φ ◁ (sinkRegroupR F W (T ⊗ R)).inv ⊗≫ 𝟙 Y₀ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
          BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
          BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
          BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
          BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso,
          BicategoricalCoherence.tensorRight'_iso]
        dsimp only [srcNestInv, srcNest, pentSrc, pentTgt]
        bicategory
    _ = 𝟙 X₀ ⊗≫ ((n_ T) ⊗ₘ 𝟙 R) ◁ ((assocNat Q (𝟙 T) (𝟙 R)).hom ≫ aM ◁ (tensorIdRight Q T R).hom) ⊗≫
          (NAI).hom ▷ Q₁ ⊗≫ Φ ◁ (sinkRegroupR F W (T ⊗ R)).inv ⊗≫ 𝟙 Y₀ := by rw [assocUnit_boxLower]
    _ = 𝟙 X₀ ⊗≫ ((n_ T) ⊗ₘ 𝟙 R) ◁ ((assocNat Q (𝟙 T) (𝟙 R)).hom ≫ aM ◁ (tensorIdRight Q T R).hom) ⊗≫
          (NAI).hom ▷ Q₁ ⊗≫
          Φ ◁ ((tensorLeftComp W (assocInv y₁ y₂ (T ⊗ R)) ((F ⊗ₘ 𝟙 (T ⊗ R)) ≫ lunit (T ⊗ R))).symm ≪≫
            whiskerLeftIso (𝟙 W ⊗ₘ assocInv y₁ y₂ (T ⊗ R))
              (varSrcFirst (assocCounit W (y₁ ⊗ y₂) (T ⊗ R)) (sinkPass W F (T ⊗ R))) ≪≫ (α_ _ _ _).symm).inv ⊗≫
          𝟙 Y₀ := by rw [sinkRegroupR_eq_sinkPass]
    _ = 𝟙 X₀ ⊗≫ ((n_ T) ⊗ₘ 𝟙 R) ◁ ((assocNat Q (𝟙 T) (𝟙 R)).hom ≫ aM ◁ (tensorIdRight Q T R).hom) ⊗≫
          ((NAI).hom ▷ Q₁ ≫ (Φ ≫ (n_ (T ⊗ R))) ◁ (sPTR).inv) ⊗≫ Φ ◁ (p̃ ◁ (εTR ▷ D̃)) ⊗≫
          Φ ◁ (tensorLeftComp W (assocInv y₁ y₂ (T ⊗ R)) (E'_ (T ⊗ R))).hom ⊗≫ 𝟙 Y₀ := by
        simp only [varSrcFirst, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
          BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
          BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
          BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
          BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso,
          BicategoricalCoherence.tensorRight'_iso]
        dsimp only [srcNestInv, srcNest, pentSrc, pentTgt]
        bicategory
    _ = 𝟙 X₀ ⊗≫ ((n_ T) ⊗ₘ 𝟙 R) ◁ ((assocNat Q (𝟙 T) (𝟙 R)).hom ≫ aM ◁ (tensorIdRight Q T R).hom) ⊗≫
          ((((n_ T) ⊗ₘ 𝟙 R) ≫ aM) ◁ (sPTR).inv ≫ (NAI).hom ▷ (q̃' ≫ D̃)) ⊗≫ Φ ◁ (p̃ ◁ (εTR ▷ D̃)) ⊗≫
          Φ ◁ (tensorLeftComp W (assocInv y₁ y₂ (T ⊗ R)) (E'_ (T ⊗ R))).hom ⊗≫ 𝟙 Y₀ := by rw [← exN]
    _ = 𝟙 X₀ ⊗≫ ((n_ T) ⊗ₘ 𝟙 R) ◁ ((trWhisk sPT R).inv ▷ aW ≫ (RHSC).hom) ⊗≫ (NAI).hom ▷ (q̃' ≫ D̃) ⊗≫
          Φ ◁ (p̃ ◁ (εTR ▷ D̃)) ⊗≫ Φ ◁ (tensorLeftComp W (assocInv y₁ y₂ (T ⊗ R)) (E'_ (T ⊗ R))).hom ⊗≫ 𝟙 Y₀ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
          BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
          BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
          BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
          BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso,
          BicategoricalCoherence.tensorRight'_iso, inv_hom_whiskerRight_assoc]
        dsimp only [srcNestInv, srcNest, pentSrc, pentTgt]
        bicategory
    _ = 𝟙 X₀ ⊗≫ ((n_ T) ⊗ₘ 𝟙 R) ◁ ((trWhisk sPT R).inv ▷ aW ≫ (LHSC).hom) ⊗≫ (NAI).hom ▷ (q̃' ≫ D̃) ⊗≫
          Φ ◁ (p̃ ◁ (εTR ▷ D̃)) ⊗≫ Φ ◁ (tensorLeftComp W (assocInv y₁ y₂ (T ⊗ R)) (E'_ (T ⊗ R))).hom ⊗≫ 𝟙 Y₀ := by
        rw [← sinkPass_tensor]
    _ = 𝟙 X₀ ⊗≫ ((n_ T) ⊗ₘ 𝟙 R) ◁ ((trWhisk sPT R).inv ▷ aW) ⊗≫
          ((n_ T) ⊗ₘ 𝟙 R) ◁ ((tensorRightComp q' D R).inv ▷ aW) ⊗≫
          ((n_ T) ⊗ₘ 𝟙 R) ◁ ((q' ⊗ₘ 𝟙 R) ◁ (assocNat (𝟙 W) (E'_ T) (𝟙 R)).hom) ⊗≫
          ((n_ T) ⊗ₘ 𝟙 R) ◁ (((q' ⊗ₘ 𝟙 R) ≫ r) ◁
            ((tlWhisk W (sinkLettersReg F T R)).hom ≫ (tensorLeftComp W aY (E'_ (T ⊗ R))).inv)) ⊗≫
          (A2LHS) ▷ D̃ ⊗≫ Φ ◁ (tensorLeftComp W (assocInv y₁ y₂ (T ⊗ R)) (E'_ (T ⊗ R))).hom ⊗≫ 𝟙 Y₀ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
          BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
          BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
          BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
          BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso,
          BicategoricalCoherence.tensorRight'_iso]
        dsimp only [srcNestInv, srcNest, pentSrc, pentTgt]
        bicategory
    _ = _ := by rw [nestAssocInv_demate]

end AR

end RhsReduced

section ReducedSidesEq

section AF
variable (W y₁ y₂ T R : B) (F : y₁ ⊗ y₂ ⟶ unitObj B)

set_option hygiene false in
local notation "E_" X => (assocInv y₁ y₂ X ≫ (F ⊗ₘ 𝟙 X) ≫ lunit X)
set_option hygiene false in
local notation "E'_" X => ((F ⊗ₘ 𝟙 X) ≫ lunit X)
set_option hygiene false in
local notation "Q" => ((𝟙 W ⊗ₘ F) ≫ runit W)
set_option hygiene false in
local notation "M" => (W ⊗ (y₁ ⊗ y₂))
set_option hygiene false in
local notation "n_" X => srcNestInv W y₁ y₂ X
set_option hygiene false in
local notation "Φ" => (assoc W (y₁ ⊗ (y₂ ⊗ T)) R ≫ (𝟙 W ⊗ₘ assoc y₁ (y₂ ⊗ T) R) ≫ (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ assoc y₂ T R)))
set_option hygiene false in
local notation "S1BLOCK" =>
  ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit y₁ (y₂ ⊗ T) R) ((E_ T) ⊗ₘ 𝟙 R) ≪⊗≫
        whiskerLeftIso (assoc y₁ (y₂ ⊗ T) R)
          (whiskerRightIso (whiskerLeftEquivUnit y₁ (assocUnit y₂ T R))
            (assocInv y₁ (y₂ ⊗ T) R ≫ ((E_ T) ⊗ₘ 𝟙 R))) ≪⊗≫
        whiskerLeftIso (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R)) (sinkRegroup F T R).symm ≪⊗≫ Iso.refl _ :
        (E_ T) ⊗ₘ 𝟙 R ≅ assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R) ≫ (E_ (T ⊗ R)))
set_option hygiene false in
local notation "a•T" => assocInv y₁ y₂ T
set_option hygiene false in
local notation "aT" => assoc y₁ y₂ T
set_option hygiene false in
local notation "aY" => assoc (y₁ ⊗ y₂) T R
set_option hygiene false in
local notation "aTR" => assoc y₁ y₂ (T ⊗ R)
set_option hygiene false in
local notation "a•TR" => assocInv y₁ y₂ (T ⊗ R)
set_option hygiene false in
local notation "p̃" => (𝟙 W ⊗ₘ assocInv y₁ y₂ (T ⊗ R))
set_option hygiene false in
local notation "φ₁" => assoc W (y₁ ⊗ (y₂ ⊗ T)) R
set_option hygiene false in
local notation "φ₂" => (𝟙 W ⊗ₘ assoc y₁ (y₂ ⊗ T) R)
set_option hygiene false in
local notation "φ₃" => (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ assoc y₂ T R))
set_option hygiene false in
local notation "D̃" => (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 (T ⊗ R)) ≫ lunit (T ⊗ R)))
set_option hygiene false in
local notation "D" => (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T))
set_option hygiene false in
local notation "p" => (𝟙 W ⊗ₘ assocInv y₁ y₂ T)
set_option hygiene false in
local notation "q" => assocInv W (y₁ ⊗ y₂) T
set_option hygiene false in
local notation "q'" => assoc W (y₁ ⊗ y₂) T
set_option hygiene false in
local notation "aW" => assoc W T R
set_option hygiene false in
local notation "B₀" => ((Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "sPT" => sinkPass W F T
set_option hygiene false in
local notation "X₀" => ((((n_ T) ⊗ₘ 𝟙 R) ≫ B₀) ≫ aW)
set_option hygiene false in
local notation "Y₀" => (Φ ≫ (𝟙 W ⊗ₘ (E_ (T ⊗ R))))
set_option hygiene false in
local notation "sN" => (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R))
set_option hygiene false in
local notation "Ku" => ((ρ_ (𝟙 W ⊗ₘ aY)).inv ≫ (𝟙 W ⊗ₘ aY) ◁ (whiskerLeftEquivUnit W (assocUnit y₁ y₂ (T ⊗ R))).hom ≫
  (α_ _ _ _).inv ≫ ((tensorLeftComp W aY aTR).hom ≫ (tlWhisk W (pentagonator y₁ y₂ T R)).inv ≫
    (tensorLeftComp W (aT ⊗ₘ 𝟙 R) sN).inv) ▷ p̃ ≫ (α_ _ _ _).hom ≫
  (𝟙 W ⊗ₘ (aT ⊗ₘ 𝟙 R)) ◁ (tensorLeftComp W sN a•TR).hom)
set_option hygiene false in
local notation "cR" => ((tensorLeftComp W (a•T ⊗ₘ 𝟙 R) (aT ⊗ₘ 𝟙 R)).hom ≫
  (tlWhisk W (whiskerRightEquivCounit (assocCounit y₁ y₂ T) R)).hom ≫ ((tensorFun B).mapId (W, (y₁ ⊗ (y₂ ⊗ T)) ⊗ R)).hom)
set_option hygiene false in
local notation "A2R" =>
  (tensorRightComp (𝟙 W ⊗ₘ assocInv y₁ y₂ T) (assocInv W (y₁ ⊗ y₂) T) R).inv ▷
          ((assoc W (y₁ ⊗ y₂) T ⊗ₘ 𝟙 R) ≫ assoc W ((y₁ ⊗ y₂) ⊗ T) R ≫ (𝟙 W ⊗ₘ assoc (y₁ ⊗ y₂) T R)) ⊗≫
        ((𝟙 W ⊗ₘ assocInv y₁ y₂ T) ⊗ₘ 𝟙 R) ◁
          ((whiskerRightEquivCounit (assocCounit W (y₁ ⊗ y₂) T) R).hom ▷
            (assoc W ((y₁ ⊗ y₂) ⊗ T) R ≫ (𝟙 W ⊗ₘ assoc (y₁ ⊗ y₂) T R))) ⊗≫
        (((𝟙 W ⊗ₘ assocInv y₁ y₂ T) ⊗ₘ 𝟙 R) ≫ assoc W ((y₁ ⊗ y₂) ⊗ T) R ≫ (𝟙 W ⊗ₘ assoc (y₁ ⊗ y₂) T R)) ◁
          (whiskerLeftEquivUnit W (assocUnit y₁ y₂ (T ⊗ R))).hom ⊗≫
        (((𝟙 W ⊗ₘ assocInv y₁ y₂ T) ⊗ₘ 𝟙 R) ≫ assoc W ((y₁ ⊗ y₂) ⊗ T) R) ◁
          (((tensorLeftComp W (assoc (y₁ ⊗ y₂) T R) (assoc y₁ y₂ (T ⊗ R))).hom ≫
            (tlWhisk W (pentagonator y₁ y₂ T R)).inv ≫
            (tensorLeftComp₃ W (assoc y₁ y₂ T ⊗ₘ 𝟙 R) (assoc y₁ (y₂ ⊗ T) R) (𝟙 y₁ ⊗ₘ assoc y₂ T R)).inv) ▷
            (𝟙 W ⊗ₘ assocInv y₁ y₂ (T ⊗ R))) ⊗≫
        ((𝟙 W ⊗ₘ assocInv y₁ y₂ T) ⊗ₘ 𝟙 R) ◁
          ((assocNat (𝟙 W) (assoc y₁ y₂ T) (𝟙 R)).inv ▷
            ((𝟙 W ⊗ₘ assoc y₁ (y₂ ⊗ T) R) ≫ (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ assoc y₂ T R)) ≫ (𝟙 W ⊗ₘ assocInv y₁ y₂ (T ⊗ R)))) ⊗≫
        ((tensorRightComp (𝟙 W ⊗ₘ assocInv y₁ y₂ T) (𝟙 W ⊗ₘ assoc y₁ y₂ T) R).hom ≫
          (trWhisk (whiskerLeftEquivCounit W (assocCounit y₁ y₂ T)) R).hom ≫
          ((tensorFun B).mapId (W ⊗ (y₁ ⊗ (y₂ ⊗ T)), R)).hom) ▷ (Φ ≫ (𝟙 W ⊗ₘ assocInv y₁ y₂ (T ⊗ R))) ⊗≫
        𝟙 (Φ ≫ (𝟙 W ⊗ₘ assocInv y₁ y₂ (T ⊗ R)))
set_option hygiene false in
local notation "r" => assoc W ((y₁ ⊗ y₂) ⊗ T) R

omit [MonoidalBicategory B] in
/-- **The core of (A-F) over abstract letters** (the 1-cells and 2-cells of `sinkBlock_reduced_sides_eq`, opaque; the
letters are renamed where the file's local notations take the names: `Bz = B₀`, `rr = r`, `aWz = a_{W,T,R}`, `f₁ f₂ f₃ = φ₁ φ₂ φ₃`,
`cRz = cR`, `Mf = tensorLeftComp sN a•_(TR)`, `pdd = U_W ⊗ (a ⊗ U_R)`, `pdR = (U_W ⊗ a) ⊗ U_R`): the two reduced sides agree
given the tensorator₃ relation `hk` (`tensorLeftComp₃⁻¹ = tensorLeftComp⁻¹ ≫ _ ◁ tensorLeftComp⁻¹`, `af_k_rel`) and the mate
`hM` (`assocNat_assocInv_mid_demate`). Five `whisker_exchange`s of blocks on disjoint strands — the two splitting
tensorators `tn`/`tq`; `σ` past the `U`-block `u₁ ≫ Ku`; the ε-block `A := tn ▷ q' ≫ α ≫ p ◁ ε ≫ ρ` past `aE ≫ r ◁ u₁`;
the merging tensorator `Mf⁻¹` past the mate block `Mt := σ ▷ pdd ≫ α ≫ f₁ ◁ cRz ≫ ρ`; the splitting `t₂₃` past `tE` and
past `Mt` — the cancellation `Mf.hom ≫ Mf.inv`, then `hM` and `hk`; `bicategory` between. -/
theorem af_core {O₀ O₁ O₂ O₃ O₄ O₅ O₆ O₇ O₈ O₉ : B}
    {nR : O₀ ⟶ O₂} {pR : O₀ ⟶ O₁} {qR : O₁ ⟶ O₂} {q'R : O₂ ⟶ O₁} {Bz qDR : O₂ ⟶ O₃} {DR : O₁ ⟶ O₃} {aWz : O₃ ⟶ O₄}
    {rr : O₁ ⟶ O₅} {WE : O₅ ⟶ O₄} {WaY : O₅ ⟶ O₉} {Dt : O₉ ⟶ O₄} {WaTR : O₉ ⟶ O₈} {pt : O₈ ⟶ O₉}
    {pdd : O₅ ⟶ O₆} {pa : O₆ ⟶ O₅} {pdR : O₁ ⟶ O₀} {f₁ : O₀ ⟶ O₆} {f₂ : O₆ ⟶ O₇} {f₃ : O₇ ⟶ O₈}
    {WsN : O₆ ⟶ O₈} {WsNa : O₆ ⟶ O₉} {WE' : O₈ ⟶ O₄}
    (s : Bz ⟶ qDR) (tn : nR ⟶ pR ≫ qR) (tq : qDR ⟶ q'R ≫ DR) (ε : qR ≫ q'R ⟶ 𝟙 O₁)
    (aE : DR ≫ aWz ⟶ rr ≫ WE) (σ : pR ≫ rr ⟶ f₁ ≫ pa) (τi : rr ≫ pdd ⟶ pdR ≫ f₁)
    (u₁ : WE ⟶ WaY ≫ Dt) (η : 𝟙 O₉ ⟶ WaTR ≫ pt)
    (k : WaY ≫ WaTR ⟶ pdd ≫ WsN) (k' : WaY ≫ WaTR ⟶ pdd ≫ f₂ ≫ f₃) (Mf : WsN ≫ pt ≅ WsNa)
    (cRz : pa ≫ pdd ⟶ 𝟙 O₆) (cL : pR ≫ pdR ⟶ 𝟙 O₀) (tE : pt ≫ Dt ⟶ WE') (t₂₃ : WsN ⟶ f₂ ≫ f₃)
    (hk : k' = k ≫ pdd ◁ t₂₃)
    (hM : σ ▷ pdd ≫ (α_ f₁ pa pdd).hom ≫ f₁ ◁ cRz ≫ (ρ_ f₁).hom =
      (α_ pR rr pdd).hom ≫ pR ◁ τi ≫ (α_ pR pdR f₁).inv ≫ cL ▷ f₁ ≫ (λ_ f₁).hom) :
    𝟙 ((nR ≫ Bz) ≫ aWz) ⊗≫ nR ◁ (s ▷ aWz) ⊗≫
      tn ▷ (qDR ≫ aWz) ⊗≫
      pR ◁ (qR ◁ (tq ▷ aWz)) ⊗≫
      pR ◁ (ε ▷ (DR ≫ aWz)) ⊗≫
      pR ◁ aE ⊗≫
      σ ▷ WE ⊗≫
      f₁ ◁ (pa ◁ u₁) ⊗≫
      f₁ ◁ (pa ◁ (((ρ_ WaY).inv ≫ WaY ◁ η ≫ (α_ _ _ _).inv ≫ k ▷ pt ≫ (α_ _ _ _).hom ≫ pdd ◁ Mf.hom) ▷ Dt)) ⊗≫
      f₁ ◁ (cRz ▷ (WsNa ≫ Dt)) ⊗≫
      f₁ ◁ (Mf.inv ▷ Dt) ⊗≫
      f₁ ◁ (WsN ◁ tE) ⊗≫
      f₁ ◁ (t₂₃ ▷ WE') ⊗≫
      𝟙 ((f₁ ≫ f₂ ≫ f₃) ≫ WE') =
    𝟙 ((nR ≫ Bz) ≫ aWz) ⊗≫ nR ◁ (s ▷ aWz) ⊗≫
      nR ◁ (tq ▷ aWz) ⊗≫
      nR ◁ (q'R ◁ aE) ⊗≫
      nR ◁ ((q'R ≫ rr) ◁ u₁) ⊗≫
      (tn ▷ (q'R ≫ rr ≫ WaY) ⊗≫
        pR ◁ (ε ▷ (rr ≫ WaY)) ⊗≫
        (pR ≫ rr ≫ WaY) ◁ η ⊗≫
        (pR ≫ rr) ◁ (k' ▷ pt) ⊗≫
        pR ◁ (τi ▷ (f₂ ≫ f₃ ≫ pt)) ⊗≫
        cL ▷ ((f₁ ≫ f₂ ≫ f₃) ≫ pt) ⊗≫
        𝟙 ((f₁ ≫ f₂ ≫ f₃) ≫ pt)) ▷ Dt ⊗≫
      (f₁ ≫ f₂ ≫ f₃) ◁ tE ⊗≫ 𝟙 ((f₁ ≫ f₂ ≫ f₃) ≫ WE') := by
  have hc : ((ρ_ WaY).inv ≫ WaY ◁ η ≫ (α_ _ _ _).inv ≫ k ▷ pt ≫ (α_ _ _ _).hom :
      WaY ⟶ pdd ≫ (WsN ≫ pt)) =
      ((ρ_ WaY).inv ≫ WaY ◁ η ≫ (α_ _ _ _).inv ≫ k ▷ pt ≫ (α_ _ _ _).hom ≫ pdd ◁ Mf.hom) ≫ pdd ◁ Mf.inv := by
    simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]
  calc _ = 𝟙 ((nR ≫ Bz) ≫ aWz) ⊗≫ nR ◁ (s ▷ aWz) ⊗≫
      (tn ▷ (qDR ≫ aWz) ≫ (pR ≫ qR) ◁ (tq ▷ aWz)) ⊗≫
      pR ◁ (ε ▷ (DR ≫ aWz)) ⊗≫
      pR ◁ aE ⊗≫
      (σ ▷ WE ≫ (f₁ ≫ pa) ◁ (u₁ ≫
        ((ρ_ WaY).inv ≫ WaY ◁ η ≫ (α_ _ _ _).inv ≫ k ▷ pt ≫ (α_ _ _ _).hom ≫ pdd ◁ Mf.hom) ▷ Dt)) ⊗≫
      f₁ ◁ (cRz ▷ (WsNa ≫ Dt)) ⊗≫
      f₁ ◁ (Mf.inv ▷ Dt) ⊗≫
      f₁ ◁ (WsN ◁ tE ≫ t₂₃ ▷ WE') ⊗≫
      𝟙 ((f₁ ≫ f₂ ≫ f₃) ≫ WE') := by
        bicategory
    _ = 𝟙 ((nR ≫ Bz) ≫ aWz) ⊗≫ nR ◁ (s ▷ aWz) ⊗≫
      (nR ◁ (tq ▷ aWz) ≫ tn ▷ ((q'R ≫ DR) ≫ aWz)) ⊗≫
      pR ◁ (ε ▷ (DR ≫ aWz)) ⊗≫
      pR ◁ aE ⊗≫
      ((pR ≫ rr) ◁ (u₁ ≫
        ((ρ_ WaY).inv ≫ WaY ◁ η ≫ (α_ _ _ _).inv ≫ k ▷ pt ≫ (α_ _ _ _).hom ≫ pdd ◁ Mf.hom) ▷ Dt) ≫
        σ ▷ ((pdd ≫ WsNa) ≫ Dt)) ⊗≫
      f₁ ◁ (cRz ▷ (WsNa ≫ Dt)) ⊗≫
      f₁ ◁ (Mf.inv ▷ Dt) ⊗≫
      f₁ ◁ (t₂₃ ▷ (pt ≫ Dt) ≫ (f₂ ≫ f₃) ◁ tE) ⊗≫
      𝟙 ((f₁ ≫ f₂ ≫ f₃) ≫ WE') := by
        rw [← whisker_exchange tn (tq ▷ aWz), ← whisker_exchange σ, whisker_exchange t₂₃ tE]
    _ = 𝟙 ((nR ≫ Bz) ≫ aWz) ⊗≫ nR ◁ (s ▷ aWz) ⊗≫ nR ◁ (tq ▷ aWz) ⊗≫
      ((tn ▷ q'R ≫ (α_ pR qR q'R).hom ≫ pR ◁ ε ≫ (ρ_ pR).hom) ▷ (DR ≫ aWz) ≫ pR ◁ (aE ≫ rr ◁ u₁)) ⊗≫
      (pR ≫ rr) ◁ (((ρ_ WaY).inv ≫ WaY ◁ η ≫ (α_ _ _ _).inv ≫ k ▷ pt ≫ (α_ _ _ _).hom ≫ pdd ◁ Mf.hom) ▷ Dt) ⊗≫
      ((σ ▷ pdd ≫ (α_ f₁ pa pdd).hom ≫ f₁ ◁ cRz ≫ (ρ_ f₁).hom) ▷ (WsNa ≫ Dt) ≫ f₁ ◁ (Mf.inv ▷ Dt)) ⊗≫
      f₁ ◁ (t₂₃ ▷ (pt ≫ Dt)) ⊗≫
      (f₁ ≫ f₂ ≫ f₃) ◁ tE ⊗≫ 𝟙 ((f₁ ≫ f₂ ≫ f₃) ≫ WE') := by
        bicategory
    _ = 𝟙 ((nR ≫ Bz) ≫ aWz) ⊗≫ nR ◁ (s ▷ aWz) ⊗≫ nR ◁ (tq ▷ aWz) ⊗≫
      ((nR ≫ q'R) ◁ (aE ≫ rr ◁ u₁) ≫
        (tn ▷ q'R ≫ (α_ pR qR q'R).hom ≫ pR ◁ ε ≫ (ρ_ pR).hom) ▷ (rr ≫ (WaY ≫ Dt))) ⊗≫
      (pR ≫ rr) ◁ (((ρ_ WaY).inv ≫ WaY ◁ η ≫ (α_ _ _ _).inv ≫ k ▷ pt ≫ (α_ _ _ _).hom ≫ pdd ◁ Mf.hom) ▷ Dt) ⊗≫
      (((pR ≫ rr) ≫ pdd) ◁ (Mf.inv ▷ Dt) ≫
        (σ ▷ pdd ≫ (α_ f₁ pa pdd).hom ≫ f₁ ◁ cRz ≫ (ρ_ f₁).hom) ▷ ((WsN ≫ pt) ≫ Dt)) ⊗≫
      f₁ ◁ (t₂₃ ▷ (pt ≫ Dt)) ⊗≫
      (f₁ ≫ f₂ ≫ f₃) ◁ tE ⊗≫ 𝟙 ((f₁ ≫ f₂ ≫ f₃) ≫ WE') := by
        rw [← whisker_exchange (tn ▷ q'R ≫ (α_ pR qR q'R).hom ≫ pR ◁ ε ≫ (ρ_ pR).hom) (aE ≫ rr ◁ u₁),
          ← whisker_exchange (σ ▷ pdd ≫ (α_ f₁ pa pdd).hom ≫ f₁ ◁ cRz ≫ (ρ_ f₁).hom) (Mf.inv ▷ Dt)]
    _ = 𝟙 ((nR ≫ Bz) ≫ aWz) ⊗≫ nR ◁ (s ▷ aWz) ⊗≫ nR ◁ (tq ▷ aWz) ⊗≫
      ((nR ≫ q'R) ◁ (aE ≫ rr ◁ u₁) ≫
        (tn ▷ q'R ≫ (α_ pR qR q'R).hom ≫ pR ◁ ε ≫ (ρ_ pR).hom) ▷ (rr ≫ (WaY ≫ Dt))) ⊗≫
      (pR ≫ rr) ◁ (((ρ_ WaY).inv ≫ WaY ◁ η ≫ (α_ _ _ _).inv ≫ k ▷ pt ≫ (α_ _ _ _).hom) ▷ Dt) ⊗≫
      ((σ ▷ pdd ≫ (α_ f₁ pa pdd).hom ≫ f₁ ◁ cRz ≫ (ρ_ f₁).hom) ▷ (WsN ≫ (pt ≫ Dt)) ≫
        f₁ ◁ (t₂₃ ▷ (pt ≫ Dt))) ⊗≫
      (f₁ ≫ f₂ ≫ f₃) ◁ tE ⊗≫ 𝟙 ((f₁ ≫ f₂ ≫ f₃) ≫ WE') := by
        rw [hc]
        bicategory
    _ = 𝟙 ((nR ≫ Bz) ≫ aWz) ⊗≫ nR ◁ (s ▷ aWz) ⊗≫ nR ◁ (tq ▷ aWz) ⊗≫
      ((nR ≫ q'R) ◁ (aE ≫ rr ◁ u₁) ≫
        (tn ▷ q'R ≫ (α_ pR qR q'R).hom ≫ pR ◁ ε ≫ (ρ_ pR).hom) ▷ (rr ≫ (WaY ≫ Dt))) ⊗≫
      (pR ≫ rr) ◁ (((ρ_ WaY).inv ≫ WaY ◁ η ≫ (α_ _ _ _).inv ≫ k ▷ pt ≫ (α_ _ _ _).hom) ▷ Dt) ⊗≫
      (((pR ≫ rr) ≫ pdd) ◁ (t₂₃ ▷ (pt ≫ Dt)) ≫
        (σ ▷ pdd ≫ (α_ f₁ pa pdd).hom ≫ f₁ ◁ cRz ≫ (ρ_ f₁).hom) ▷ ((f₂ ≫ f₃) ≫ (pt ≫ Dt))) ⊗≫
      (f₁ ≫ f₂ ≫ f₃) ◁ tE ⊗≫ 𝟙 ((f₁ ≫ f₂ ≫ f₃) ≫ WE') := by
        rw [← whisker_exchange (σ ▷ pdd ≫ (α_ f₁ pa pdd).hom ≫ f₁ ◁ cRz ≫ (ρ_ f₁).hom) (t₂₃ ▷ (pt ≫ Dt))]
    _ = 𝟙 ((nR ≫ Bz) ≫ aWz) ⊗≫ nR ◁ (s ▷ aWz) ⊗≫
      nR ◁ (tq ▷ aWz) ⊗≫
      nR ◁ (q'R ◁ aE) ⊗≫
      nR ◁ ((q'R ≫ rr) ◁ u₁) ⊗≫
      (tn ▷ (q'R ≫ rr ≫ WaY) ⊗≫
        pR ◁ (ε ▷ (rr ≫ WaY)) ⊗≫
        (pR ≫ rr ≫ WaY) ◁ η ⊗≫
        (pR ≫ rr) ◁ (k' ▷ pt) ⊗≫
        pR ◁ (τi ▷ (f₂ ≫ f₃ ≫ pt)) ⊗≫
        cL ▷ ((f₁ ≫ f₂ ≫ f₃) ≫ pt) ⊗≫
        𝟙 ((f₁ ≫ f₂ ≫ f₃) ≫ pt)) ▷ Dt ⊗≫
      (f₁ ≫ f₂ ≫ f₃) ◁ tE ⊗≫ 𝟙 ((f₁ ≫ f₂ ≫ f₃) ≫ WE') := by
        rw [hM, hk]
        bicategory

/-- The inverse of `tensorLeftComp₃` is the inverse of the outer `tensorLeftComp` followed by the inner one (its
definition): the relation between the `U_W ⊗ pent⁻¹` blocks of the two sides. -/
theorem af_k_rel :
    (tensorLeftComp W aY aTR).hom ≫ (tlWhisk W (pentagonator y₁ y₂ T R)).inv ≫
        (tensorLeftComp₃ W (aT ⊗ₘ 𝟙 R) (assoc y₁ (y₂ ⊗ T) R) (𝟙 y₁ ⊗ₘ assoc y₂ T R)).inv =
      ((tensorLeftComp W aY aTR).hom ≫ (tlWhisk W (pentagonator y₁ y₂ T R)).inv ≫
          (tensorLeftComp W (aT ⊗ₘ 𝟙 R) sN).inv) ≫
        (𝟙 W ⊗ₘ (aT ⊗ₘ 𝟙 R)) ◁ (tensorLeftComp W (assoc y₁ (y₂ ⊗ T) R) (𝟙 y₁ ⊗ₘ assoc y₂ T R)).inv := by
  simp only [tensorLeftComp₃, Iso.trans_inv, whiskerLeftIso_inv, Category.assoc]

set_option maxHeartbeats 4000000 in
/-- **(A-F)** `L_red = R_red`. Write `p := U_W ⊗ a•_(y₁y₂T)`, `q := a•_(W,Y,T)` (`n_T = p ⊙ q`), `q' := a_(W,Y,T)`,
`D := U_W ⊗ E'_T`, `r := a_(W,(Y⊗T),R)`, `φ₁ := a_(W,y₁⊗(y₂⊗T),R)`, `sN := srcNest y₁ y₂ T R`, `p̃ := U_W ⊗ a•_(y₁y₂,T⊗R)`,
`D̃ := U_W ⊗ E'_(T⊗R)`.

Left (`L_red`, from `sinkBlock_lhs_reduced`): `sinkPass_T⁻¹ ⊗ U_R` under `(n_T ⊗ U_R) ◁ −`; the tensorator splitting
`n_T ⊗ U_R`; under `(p ⊗ U_R) ◁ −` the tensorator splitting `(q' ⊙ D) ⊗ U_R`, then `whiskerRightEquivCounit ε_(W,Y,T) R`
killing `(q ⊗ U_R) ⊙ (q' ⊗ U_R)`, then `a_(U_W,E'_T,U_R)`; then `a_(U_W,a•,U_R)`; then under `φ₁ ◁ (U_W ⊗ (a• ⊗ U_R)) ◁ −`:
`U_W ⊗ sinkLettersReg`, the tensorator, the block `Ku` (`ρ⁻¹`, `U_W ⊗ η_(y₁y₂,T⊗R)` as `whiskerLeftEquivUnit`, `α⁻¹`,
`tensorLeftComp`, `(U_W ⊗ pent_(y₁y₂TR))⁻¹`, `tensorLeftComp (a ⊗ U_R) sN` backwards, `α`, `tensorLeftComp sN a•_(TR)`);
then under `φ₁ ◁ −` the collapse `cR` of `(U_W ⊗ (a• ⊗ U_R)) ⊙ (U_W ⊗ (a ⊗ U_R))` (`tensorLeftComp`,
`U_W ⊗ whiskerRightEquivCounit ε_(y₁y₂T) R`, `mapId`), `tensorLeftComp sN a•_(TR)` backwards,
`(U_W ⊗ sN) ◁ tensorLeftComp a•_(TR) E'_(TR)`, and the tensorator splitting `U_W ⊗ sN` into `φ₂ ⊙ φ₃`.

Right (`R_red`, from `sinkBlock_rhs_reduced`): under `(n_T ⊗ U_R) ◁ −`: `sinkPass_T⁻¹ ⊗ U_R`, the tensorator splitting
`(q' ⊙ D) ⊗ U_R`, `a_(U_W,E'_T,U_R)`, `U_W ⊗ sinkLettersReg` and the tensorator backwards; then the right side of (A2)
(`nestAssocInv_demate`) whiskered by `D̃`: the tensorator splitting `n_T ⊗ U_R`, `whiskerRightEquivCounit ε_(W,Y,T) R`,
`whiskerLeftEquivUnit W η_(y₁y₂,T⊗R)`, `tensorLeftComp ≫ (U_W ⊗ pent)⁻¹ ≫ tensorLeftComp₃⁻¹` whiskered by `p̃`,
`a_(U_W,a,U_R)⁻¹`, the collapse `cL` of `(p ⊗ U_R) ⊙ (p' ⊗ U_R)` (`tensorRightComp`, `whiskerLeftEquivCounit W ε ⊗ U_R`,
`mapId`); then `Φ ◁ tensorLeftComp a•_(TR) E'_(TR)`.

Route: every step is either `bicategory` (α/λ/ρ, `⊗≫`, whisker functoriality — never an interchange) or one
`whisker_exchange` of two composite blocks on disjoint strands, written adjacent in a parenthesized `≫` inside the
`⊗≫` form and `rw`-n, or the one mate: (i) the ε_(W,Y,T)-block (splitting tensorator of `n_T ⊗ U_R` and the whiskered
counit; strands `(n_T ⊗ U_R) ⊙ (q' ⊗ U_R)`) past the block `a_(U_W,E'_T,U_R) ≫ U_W ⊗ sinkLettersReg ≫ tensorLeftComp⁻¹`
(strands `(D ⊗ U_R) ⊙ a_(W,T,R)`), and the two splitting tensorators past each other; (ii) `assocNat_assocInv_mid_demate`
backwards on `(α ≫ (p ⊗ U_R) ◁ a_(U_W,a,U_R)⁻¹ ≫ α⁻¹ ≫ cL ▷ φ₁ ≫ λ) ▷ (φ₂ ≫ φ₃ ≫ p̃ ≫ D̃)` giving
`(a_(U_W,a•,U_R) ▷ _ ≫ α ≫ φ₁ ◁ cR ≫ ρ) ▷ _`; (iii) `a_(U_W,a•,U_R)` (strands `(p ⊗ U_R) ⊙ r`) past the U-block
(`U_W ⊗ sinkLettersReg`, tensorator, the unit, tensorators, `(U_W ⊗ pent)⁻¹`; strand `U_W ⊗ (E'_T ⊗ U_R)`); (iv) the
merging tensorator `tensorLeftComp sN a•_(TR)` (left side) past `cR`, then `hom ≫ inv`; (v) the splitting tensorator of
`U_W ⊗ sN` (`tensorLeftComp₃⁻¹`'s second factor on the right, the last atom on the left) past `cR` and past
`tensorLeftComp a•_(TR) E'_(TR)`. Pitfalls: `dsimp only [srcNestInv, srcNest, pentSrc, pentTgt]` before `bicategory`
(abbrevs); push `Iso.hom`/`Iso.inv` through every iso combinator before `bicategory` (`Iso.trans_inv`, `whiskerLeftIso_inv`,
…) or it fails with "not implemented"; the tensorator `hom ≫ inv` cancellations fire under `rw`, not always under
`simp only`; give the object of every `𝟙 _` inside `⊗≫`. -/
theorem sinkBlock_reduced_sides_eq :
    𝟙 X₀ ⊗≫ ((n_ T) ⊗ₘ 𝟙 R) ◁ ((trWhisk sPT R).inv ▷ aW) ⊗≫
      (tensorRightComp p q R).inv ▷ (((q' ≫ D) ⊗ₘ 𝟙 R) ≫ aW) ⊗≫
      (p ⊗ₘ 𝟙 R) ◁ ((q ⊗ₘ 𝟙 R) ◁ ((tensorRightComp q' D R).inv ▷ aW)) ⊗≫
      (p ⊗ₘ 𝟙 R) ◁ ((whiskerRightEquivCounit (assocCounit W (y₁ ⊗ y₂) T) R).hom ▷ ((D ⊗ₘ 𝟙 R) ≫ aW)) ⊗≫
      (p ⊗ₘ 𝟙 R) ◁ (assocNat (𝟙 W) (E'_ T) (𝟙 R)).hom ⊗≫
      (assocNat (𝟙 W) a•T (𝟙 R)).hom ▷ (𝟙 W ⊗ₘ ((E'_ T) ⊗ₘ 𝟙 R)) ⊗≫
      φ₁ ◁ ((𝟙 W ⊗ₘ (a•T ⊗ₘ 𝟙 R)) ◁
        ((tlWhisk W (sinkLettersReg F T R)).hom ≫ (tensorLeftComp W aY (E'_ (T ⊗ R))).inv)) ⊗≫
      φ₁ ◁ ((𝟙 W ⊗ₘ (a•T ⊗ₘ 𝟙 R)) ◁ (Ku ▷ D̃)) ⊗≫
      φ₁ ◁ (cR ▷ ((𝟙 W ⊗ₘ (sN ≫ a•TR)) ≫ D̃)) ⊗≫
      φ₁ ◁ ((tensorLeftComp W sN a•TR).inv ▷ D̃) ⊗≫
      φ₁ ◁ ((𝟙 W ⊗ₘ sN) ◁ (tensorLeftComp W a•TR (E'_ (T ⊗ R))).hom) ⊗≫
      φ₁ ◁ ((tensorLeftComp W (assoc y₁ (y₂ ⊗ T) R) (𝟙 y₁ ⊗ₘ assoc y₂ T R)).inv ▷ (𝟙 W ⊗ₘ (E_ (T ⊗ R)))) ⊗≫
      𝟙 Y₀ =
    𝟙 X₀ ⊗≫ ((n_ T) ⊗ₘ 𝟙 R) ◁ ((trWhisk sPT R).inv ▷ aW) ⊗≫
      ((n_ T) ⊗ₘ 𝟙 R) ◁ ((tensorRightComp q' D R).inv ▷ aW) ⊗≫
      ((n_ T) ⊗ₘ 𝟙 R) ◁ ((q' ⊗ₘ 𝟙 R) ◁ (assocNat (𝟙 W) (E'_ T) (𝟙 R)).hom) ⊗≫
      ((n_ T) ⊗ₘ 𝟙 R) ◁ (((q' ⊗ₘ 𝟙 R) ≫ r) ◁
        ((tlWhisk W (sinkLettersReg F T R)).hom ≫ (tensorLeftComp W aY (E'_ (T ⊗ R))).inv)) ⊗≫
      (A2R) ▷ D̃ ⊗≫ Φ ◁ (tensorLeftComp W (assocInv y₁ y₂ (T ⊗ R)) (E'_ (T ⊗ R))).hom ⊗≫ 𝟙 Y₀ := by
  refine af_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
  · exact af_k_rel W y₁ y₂ T R
  · exact assocNat_assocInv_mid_demate W y₁ y₂ T R

end AF

end ReducedSidesEq

section SinkBlock

variable (W y₁ y₂ T R : B) (F : y₁ ⊗ y₂ ⟶ unitObj B)

set_option hygiene false in
local notation "E_" X => (assocInv y₁ y₂ X ≫ (F ⊗ₘ 𝟙 X) ≫ lunit X)
set_option hygiene false in
local notation "Q" => ((𝟙 W ⊗ₘ F) ≫ runit W)
set_option hygiene false in
local notation "M" => (W ⊗ (y₁ ⊗ y₂))
set_option hygiene false in
local notation "n_" X => srcNestInv W y₁ y₂ X
set_option hygiene false in
local notation "Φ" => (assoc W (y₁ ⊗ (y₂ ⊗ T)) R ≫ (𝟙 W ⊗ₘ assoc y₁ (y₂ ⊗ T) R) ≫ (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ assoc y₂ T R)))

/-- **(SinkH), generic in the sink** `F : y₁ ⊗ y₂ ⟶ I`, the strand `W` and the rests `T`, `R`; the bodies of the
frozen file's `slotSinkEventUnnest`, `sinkRegroupInv`, `slotBoxLower'`, `nestAssocInv`, `nestAssoc` are written out. -/
theorem sinkRegroupR_tensor :
    whiskerRightIso (tensorRightComp (n_ T) (Q ⊗ₘ 𝟙 T) R ≪≫ trWhisk (sinkRegroupR F W T).symm R) (assoc W T R) ≪≫
      (assocNat (𝟙 W) (E_ T) (𝟙 R) ≪⊗≫
        whiskerLeftIso (assoc W (y₁ ⊗ (y₂ ⊗ T)) R)
          (tlWhisk W (((λ_ _).symm ≪≫
              whiskerRightIso (assocUnit y₁ (y₂ ⊗ T) R) ((E_ T) ⊗ₘ 𝟙 R) ≪⊗≫
              whiskerLeftIso (assoc y₁ (y₂ ⊗ T) R)
                (whiskerRightIso (whiskerLeftEquivUnit y₁ (assocUnit y₂ T R))
                  (assocInv y₁ (y₂ ⊗ T) R ≫ ((E_ T) ⊗ₘ 𝟙 R))) ≪⊗≫
              whiskerLeftIso (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R)) (sinkRegroup F T R).symm ≪⊗≫ Iso.refl _ :
              (E_ T) ⊗ₘ 𝟙 R ≅ assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R) ≫ (E_ (T ⊗ R)))) ≪≫
            (tensorLeftComp₃ W _ _ _).symm) ≪⊗≫ Iso.refl _ :
        ((𝟙 W ⊗ₘ (E_ T)) ⊗ₘ 𝟙 R) ≫ assoc W T R ≅ Φ ≫ (𝟙 W ⊗ₘ (E_ (T ⊗ R)))) =
    Iso.refl _ ≪⊗≫
      whiskerLeftIso ((n_ T) ⊗ₘ 𝟙 R)
        (whiskerRightIso (assocUnit M T R) (((Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R) ≫ assoc W T R)) ≪⊗≫
      whiskerLeftIso (((n_ T) ⊗ₘ 𝟙 R) ≫ assoc M T R)
        (Iso.refl _ ≪⊗≫ whiskerRightIso ((assocInvNat Q (𝟙 T) (𝟙 R)).symm ≪≫
            whiskerRightIso (tensorIdRight Q T R) (assocInv W T R)) (assoc W T R) ≪⊗≫
          whiskerLeftIso (Q ⊗ₘ 𝟙 (T ⊗ R)) (assocCounit W T R) ≪⊗≫ Iso.refl _ :
          assocInv M T R ≫ ((Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R) ≫ assoc W T R ≅ Q ⊗ₘ 𝟙 (T ⊗ R)) ≪⊗≫
      whiskerRightIso
        (Iso.refl _ ≪⊗≫
          whiskerLeftIso (((n_ T) ⊗ₘ 𝟙 R) ≫ assoc M T R) (srcNestCounit W y₁ y₂ (T ⊗ R)).symm ≪⊗≫
          whiskerLeftIso ((n_ T) ⊗ₘ 𝟙 R)
            (whiskerRightIso
              (whiskerRightIso (tensorRightComp (assoc W (y₁ ⊗ y₂) T) (𝟙 W ⊗ₘ assoc y₁ y₂ T) R).symm _ ≪⊗≫
                whiskerLeftIso (assoc W (y₁ ⊗ y₂) T ⊗ₘ 𝟙 R)
                  (whiskerRightIso (assocNat (𝟙 W) (assoc y₁ y₂ T) (𝟙 R))
                    ((𝟙 W ⊗ₘ assoc y₁ (y₂ ⊗ T) R) ≫ (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ assoc y₂ T R)))) ≪⊗≫
                whiskerLeftIso ((assoc W (y₁ ⊗ y₂) T ⊗ₘ 𝟙 R) ≫ assoc W ((y₁ ⊗ y₂) ⊗ T) R)
                  (tensorLeftComp₃ W (assoc y₁ y₂ T ⊗ₘ 𝟙 R) (assoc y₁ (y₂ ⊗ T) R) (𝟙 y₁ ⊗ₘ assoc y₂ T R) ≪≫
                    tlWhisk W (pentagonator y₁ y₂ T R) ≪≫
                    (tensorLeftComp W (assoc (y₁ ⊗ y₂) T R) (assoc y₁ y₂ (T ⊗ R))).symm) ≪⊗≫
                whiskerRightIso (pentagonator W (y₁ ⊗ y₂) T R) (𝟙 W ⊗ₘ assoc y₁ y₂ (T ⊗ R)) ≪⊗≫ Iso.refl _ :
                (srcNest W y₁ y₂ T ⊗ₘ 𝟙 R) ≫ Φ ≅ assoc M T R ≫ srcNest W y₁ y₂ (T ⊗ R)).symm
              (n_ (T ⊗ R))) ≪⊗≫
          whiskerRightIso
            (tensorRightComp (n_ T) (srcNest W y₁ y₂ T) R ≪≫ trWhisk (srcNestUnit W y₁ y₂ T).symm R ≪≫
              (tensorFun B).mapId (W ⊗ (y₁ ⊗ (y₂ ⊗ T)), R))
            (Φ ≫ (n_ (T ⊗ R))) ≪⊗≫ Iso.refl _ :
          ((n_ T) ⊗ₘ 𝟙 R) ≫ assoc M T R ≅ Φ ≫ (n_ (T ⊗ R)))
        (Q ⊗ₘ 𝟙 (T ⊗ R)) ≪⊗≫
      whiskerLeftIso Φ (sinkRegroupR F W (T ⊗ R)).symm ≪⊗≫ Iso.refl _ := by
  ext
  rw [sinkBlock_lhs_reduced, sinkBlock_rhs_reduced]
  exact sinkBlock_reduced_sides_eq W y₁ y₂ T R F

end SinkBlock

end MonoidalBicategory

end Cattrace
