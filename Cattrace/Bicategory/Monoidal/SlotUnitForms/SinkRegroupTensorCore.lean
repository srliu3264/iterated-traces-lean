import Cattrace.Bicategory.Monoidal.SlotUnitForms.LowerOpenRegroup
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageUnit2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.SlotUnitForms.HandStage
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickSlideHex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpSquares

/-! # The sink block law, generic in the sink: the core (`SinkRegroupTensorCore`)

Node `lem_sink_regroup_tensor_core` (G1, under G3's text protocol for af404's `lowerOpen_sinkBlock`). For a monoidal
bicategory `B`, a sink `F : Z ⟶ I` and objects `W, T, R`: the bookkeeping of `U_W ⊗ −` and `− ⊗ U_R` over the tensorators
(`SinkHTools`), the forward core law `sinkPass_tensor` (the pentagonator's modification axiom at `(U_W, F, U_T, U_R)` and
Stay's unit equation (U2) `unit_XIZW`; `SinkHCore`), the mates `sinkRegroupR_eq_sinkPass`, `assocUnit_boxLower`,
`srcNest_unit_pentRev` (`SinkHMates`), the sink-letter mate `sinkLetters_mate` (`SinkHStrand`) and the forward form
`sinkRegroupInv_forward` of `sinkRegroupInv` (`SinkHInvForward`). Consumed by `SinkRegroupTensorNest` and
`SinkRegroupTensor`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

section Tools

section Cleanup

/-- `map₂ (n⁻¹ ×ₘ 𝟙)` for a square `n : x ≫ s' ≅ s ≫ y`, through `whiskerNatRight n (𝟙 W)` (the inverse of
`map₂_prod_id_square`). -/
theorem map₂_prod_id_square_inv {X' Y' Z Z' : B} {x : X' ⟶ Y'} {s' : Y' ⟶ Z'} {s : X' ⟶ Z} {y : Z ⟶ Z'}
    (n : x ≫ s' ≅ s ≫ y) (W : B) :
    (tensorFun B).map₂ (n.inv ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp s y W).inv ≫ (whiskerNatRight n (𝟙 W)).inv ≫ (tensorRightComp x s' W).hom := by
  have h : (tensorFun B).map₂Iso (Iso.prod n (Iso.refl (𝟙 W)) : ((x ≫ s') ×ₘ 𝟙 W) ≅ ((s ≫ y) ×ₘ 𝟙 W)) =
      (tensorRightComp x s' W).symm ≪≫ whiskerNatRight n (𝟙 W) ≪≫ tensorRightComp s y W := by
    ext
    simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom]
    exact BraidedMonoidalBicategory.map₂_prod_id_square W n
  have h' := congrArg Iso.inv h
  simp only [PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Iso.trans_inv, Iso.symm_inv, Category.assoc] at h'
  exact h'

/-- `U_X ⊗ 𝟙 g` is the identity (the pseudofunctor `map₂_id`). -/
theorem map₂_id_left_id (X : B) {P Q : B} (g : P ⟶ Q) :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ 𝟙 g : (𝟙 X ×ₘ g) ⟶ (𝟙 X ×ₘ g)) = 𝟙 (𝟙 X ⊗ₘ g) :=
  (tensorFun B).map₂_id _

/-- `⊗` on `(𝟙 f, 𝟙 U_Y)` is the identity (the form `simp` matches). -/
theorem map₂_id_right_id {P Q : B} (f : P ⟶ Q) (Y : B) :
    (tensorFun B).map₂ (𝟙 f ×ₘ 𝟙 (𝟙 Y) : (f ×ₘ 𝟙 Y) ⟶ (f ×ₘ 𝟙 Y)) = 𝟙 (f ⊗ₘ 𝟙 Y) :=
  (tensorFun B).map₂_id _

theorem map₂_prod_id_hom_inv {X Y : B} {f g : X ⟶ Y} (e : f ≅ g) (W : B) :
    (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 W)) ≫ (tensorFun B).map₂ (e.inv ×ₘ 𝟙 (𝟙 W)) = 𝟙 (f ⊗ₘ 𝟙 W) := by
  rw [← PrelaxFunctor.map₂_comp, ← map₂_id_right_id]
  congr 1
  exact Prod.ext (by simp) (by simp)

theorem map₂_prod_id_inv_hom {X Y : B} {f g : X ⟶ Y} (e : f ≅ g) (W : B) :
    (tensorFun B).map₂ (e.inv ×ₘ 𝟙 (𝟙 W)) ≫ (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 W)) = 𝟙 (g ⊗ₘ 𝟙 W) := by
  rw [← PrelaxFunctor.map₂_comp, ← map₂_id_right_id]
  congr 1
  exact Prod.ext (by simp) (by simp)

theorem map₂_prod_id_hom_inv_whiskerRight_assoc {X Y : B} {f g : X ⟶ Y} (e : f ≅ g) (W : B) {V : B} (k : Y ⊗ W ⟶ V)
    {m : X ⊗ W ⟶ V} (rest : (f ⊗ₘ 𝟙 W) ≫ k ⟶ m) :
    (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 W)) ▷ k ≫ (tensorFun B).map₂ (e.inv ×ₘ 𝟙 (𝟙 W)) ▷ k ≫ rest = rest := by
  rw [← comp_whiskerRight_assoc, map₂_prod_id_hom_inv, id_whiskerRight, Category.id_comp]

theorem map₂_prod_id_inv_hom_whiskerRight_assoc {X Y : B} {f g : X ⟶ Y} (e : f ≅ g) (W : B) {V : B} (k : Y ⊗ W ⟶ V)
    {m : X ⊗ W ⟶ V} (rest : (g ⊗ₘ 𝟙 W) ≫ k ⟶ m) :
    (tensorFun B).map₂ (e.inv ×ₘ 𝟙 (𝟙 W)) ▷ k ≫ (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 W)) ▷ k ≫ rest = rest := by
  rw [← comp_whiskerRight_assoc, map₂_prod_id_inv_hom, id_whiskerRight, Category.id_comp]

theorem map₂_id_prod_hom_inv (X : B) {P Q : B} {f g : P ⟶ Q} (e : f ≅ g) :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ e.hom) ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ e.inv) = 𝟙 (𝟙 X ⊗ₘ f) := by
  rw [← PrelaxFunctor.map₂_comp, ← map₂_id_left_id]
  congr 1
  exact Prod.ext (by simp) (by simp)

theorem map₂_id_prod_inv_hom (X : B) {P Q : B} {f g : P ⟶ Q} (e : f ≅ g) :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ e.inv) ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ e.hom) = 𝟙 (𝟙 X ⊗ₘ g) := by
  rw [← PrelaxFunctor.map₂_comp, ← map₂_id_left_id]
  congr 1
  exact Prod.ext (by simp) (by simp)

theorem whiskerLeft_map₂_id_prod_hom_inv_assoc {A : B} (X : B) {P Q : B} (k : A ⟶ X ⊗ P) {f g : P ⟶ Q} (e : f ≅ g)
    {m : A ⟶ X ⊗ Q} (rest : k ≫ (𝟙 X ⊗ₘ f) ⟶ m) :
    k ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ e.hom : (𝟙 X ×ₘ f) ⟶ (𝟙 X ×ₘ g)) ≫
      k ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ e.inv : (𝟙 X ×ₘ g) ⟶ (𝟙 X ×ₘ f)) ≫ rest = rest := by
  rw [← whiskerLeft_comp_assoc, map₂_id_prod_hom_inv, whiskerLeft_id, Category.id_comp]

omit [MonoidalBicategory B] in
theorem whiskerLeft_whiskerLeft_hom_inv_assoc {A C D E : B} (f : A ⟶ C) (g : C ⟶ D) {h h' : D ⟶ E} (e : h ≅ h')
    {m : A ⟶ E} (rest : f ≫ g ≫ h ⟶ m) :
    f ◁ g ◁ e.hom ≫ f ◁ g ◁ e.inv ≫ rest = rest := by
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id, Category.id_comp]

end Cleanup

end Tools

section Core

open BraidedMonoidalBicategory (map₂_prod_id_comp map₂_prod_id_whiskerLeft map₂_prod_id_whiskerRight
  map₂_prod_id_associator_hom map₂_prod_id_associator_inv map₂_prod_id_square map₂_prod_id_merge)


section Splits

/-- `a_{(U_W, u ⊙ v, U_R)}` split at the middle letter: the tensorators, the two squares pasted, the tensorators. -/
theorem assocNat_mid_split (W : B) {P Q' S : B} (u : P ⟶ Q') (v : Q' ⟶ S) (R : B) :
    assocNat (𝟙 W) (u ≫ v) (𝟙 R) =
      whiskerRightIso (trWhisk (tensorLeftComp W u v).symm R ≪≫ (tensorRightComp (𝟙 W ⊗ₘ u) (𝟙 W ⊗ₘ v) R).symm)
          (assoc W S R) ≪≫
        squarePaste (assocNat (𝟙 W) u (𝟙 R)) (assocNat (𝟙 W) v (𝟙 R)) ≪≫
        whiskerLeftIso (assoc W P R)
          (tensorLeftComp W (u ⊗ₘ 𝟙 R) (v ⊗ₘ 𝟙 R) ≪≫ tlWhisk W (tensorRightComp u v R)) := by
  rw [BraidedMonoidalBicategory.assocNat_split (λ_ (𝟙 W)).symm (Iso.refl (u ≫ v)) (λ_ (𝟙 R)).symm]
  congr 1
  · ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom, Iso.refl_hom,
      trWhisk, tensorLeftComp, tensorRightComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
      Iso.refl_inv]
    congr 1
    rw [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    exact Prod.ext (by simp) (by simp)
  · congr 1
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom, Iso.refl_hom,
      tlWhisk, tensorLeftComp, tensorRightComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
      Iso.refl_inv, Category.assoc]
    congr 2
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)

/-- `a_{(f ⊙ g, U_T, U_R)}` split at the first letter: the tensorators, the two squares pasted, the unit constraints
`tensorIdRight` of the two letters merged into that of the composite through the tensorator at `T ⊗ R`. -/
theorem assocNat_first_split {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') (T R : B) :
    assocNat (f ≫ g) (𝟙 T) (𝟙 R) =
      whiskerRightIso (trWhisk (tensorRightComp f g T).symm R ≪≫ (tensorRightComp (f ⊗ₘ 𝟙 T) (g ⊗ₘ 𝟙 T) R).symm)
          (assoc X'' T R) ≪≫
        squarePaste (assocNat f (𝟙 T) (𝟙 R)) (assocNat g (𝟙 T) (𝟙 R)) ≪≫
        whiskerLeftIso (assoc X T R)
          (whiskerRightIso (tensorIdRight f T R) (g ⊗ₘ (𝟙 T ⊗ₘ 𝟙 R)) ≪≫
            whiskerLeftIso (f ⊗ₘ 𝟙 (T ⊗ R)) (tensorIdRight g T R) ≪≫ tensorRightComp f g (T ⊗ R) ≪≫
            (tensorIdRight (f ≫ g) T R).symm) := by
  rw [BraidedMonoidalBicategory.assocNat_split (Iso.refl (f ≫ g)) (λ_ (𝟙 T)).symm (λ_ (𝟙 R)).symm]
  congr 1
  · ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom, Iso.refl_hom,
      trWhisk, tensorRightComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
    congr 1
    rw [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    exact Prod.ext (by simp) (by simp)
  · congr 1
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.symm_hom, Iso.refl_hom, tensorIdRight, tensorRightComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv,
      Iso.prod_inv, Iso.refl_inv]
    congr 1
    rw [map₂_whiskerRight_eq, whiskerLeft_map₂_eq]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← PrelaxFunctor.map₂_comp]
    congr 2
    have hu : ((tensorFun B).mapComp (𝟙 T ×ₘ 𝟙 R) (𝟙 T ×ₘ 𝟙 R)).inv ≫
        (tensorFun B).map₂ ((λ_ (𝟙 T)).hom ×ₘ (λ_ (𝟙 R)).hom) =
          ((tensorFun B).mapId (T, R)).hom ▷ (𝟙 T ⊗ₘ 𝟙 R) ≫ (λ_ (𝟙 T ⊗ₘ 𝟙 R)).hom := by
      have h : ((tensorFun B).mapComp (𝟙 T ×ₘ 𝟙 R) (𝟙 T ×ₘ 𝟙 R)).hom =
          (tensorFun B).map₂ ((λ_ (𝟙 T)).hom ×ₘ (λ_ (𝟙 R)).hom) ≫ (λ_ (𝟙 T ⊗ₘ 𝟙 R)).inv ≫
            ((tensorFun B).mapId (T, R)).inv ▷ (𝟙 T ⊗ₘ 𝟙 R) :=
        (tensorFun B).mapComp_id_left_hom (𝟙 (T, R))
      rw [Iso.inv_comp_eq, h]
      simp
    apply Prod.ext
    · show 𝟙 (f ≫ g) = 𝟙 f ▷ g ≫ f ◁ 𝟙 g ≫ 𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g)
      simp
    · show ((tensorFun B).mapComp (𝟙 T ×ₘ 𝟙 R) (𝟙 T ×ₘ 𝟙 R)).inv ≫ (tensorFun B).map₂ ((λ_ (𝟙 T)).hom ×ₘ (λ_ (𝟙 R)).hom) =
        ((tensorFun B).mapId (T, R)).hom ▷ (𝟙 T ⊗ₘ 𝟙 R) ≫ 𝟙 (T ⊗ R) ◁ ((tensorFun B).mapId (T, R)).hom ≫
          (λ_ (𝟙 (T ⊗ R))).hom ≫ ((tensorFun B).mapId (T, R)).inv
      rw [hu]
      simp only [leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]


end Splits

section Core

variable (W : B) {Z : B} (F : Z ⟶ unitObj B) (T R : B)

/-- The pass of the sink on the pair rest `X`: `a_{W,Z,X} ⊙ (U_W ⊗ ((F ⊗ U_X) ⊙ L_X)) ≅ ((U_W ⊗ F) ⊙ R_W) ⊗ U_X` — the tensorator,
the naturality of `a` at `(U_W, F, U_X)`, Stay's `μ_{W,X}` read backwards, the tensorator (the forward form of the regroup
`sinkRegroupR F W X`, which is its mate along `a_{W,Z,X} ⊣ a•`). -/
def sinkPass (X : B) :
    assoc W Z X ≫ (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 X) ≫ lunit X)) ≅ ((𝟙 W ⊗ₘ F) ≫ runit W) ⊗ₘ 𝟙 X :=
  whiskerLeftIso (assoc W Z X) (tensorLeftComp W (F ⊗ₘ 𝟙 X) (lunit X)).symm ≪⊗≫
    whiskerRightIso (assocNat (𝟙 W) F (𝟙 X)).symm (𝟙 W ⊗ₘ lunit X) ≪⊗≫
    whiskerLeftIso ((𝟙 W ⊗ₘ F) ⊗ₘ 𝟙 X) (middleTwoUnitor W X).symm ≪⊗≫
    tensorRightComp (𝟙 W ⊗ₘ F) (runit W) X

/-- The regroup of the sink letters at the tensored rest: `((F ⊗ U_T) ⊙ L_T) ⊗ U_R ≅ a_{Z,T,R} ⊙ ((F ⊗ U_{T⊗R}) ⊙ L_{T⊗R})` —
the tensorator, Stay's `λ_{T,R}`, the naturality of `a` at `(F, U_T, U_R)`, the unit constraint. -/
def sinkLettersReg (T R : B) :
    ((F ⊗ₘ 𝟙 T) ≫ lunit T) ⊗ₘ 𝟙 R ≅ assoc Z T R ≫ ((F ⊗ₘ 𝟙 (T ⊗ R)) ≫ lunit (T ⊗ R)) :=
  (tensorRightComp (F ⊗ₘ 𝟙 T) (lunit T) R).symm ≪⊗≫
    whiskerLeftIso ((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R) (leftTwoUnitor T R) ≪⊗≫
    whiskerRightIso (assocNat F (𝟙 T) (𝟙 R)) (lunit (T ⊗ R)) ≪⊗≫
    whiskerLeftIso (assoc Z T R) (whiskerRightIso (tensorIdRight F T R) (lunit (T ⊗ R))) ≪⊗≫ Iso.refl _

set_option hygiene false in
local notation "a₀" => assoc W Z T
set_option hygiene false in
local notation "aI" => assoc W (unitObj B) T
set_option hygiene false in
local notation "aZT" => assoc W (Z ⊗ T) R
set_option hygiene false in
local notation "aIT" => assoc W (unitObj B ⊗ T) R
set_option hygiene false in
local notation "aM" => assoc (W ⊗ Z) T R
set_option hygiene false in
local notation "aWI" => assoc (W ⊗ unitObj B) T R
set_option hygiene false in
local notation "aZ'" => assoc W Z (T ⊗ R)
set_option hygiene false in
local notation "aI'" => assoc W (unitObj B) (T ⊗ R)
set_option hygiene false in
local notation "aZTR" => assoc Z T R
set_option hygiene false in
local notation "aITR" => assoc (unitObj B) T R
set_option hygiene false in
local notation "aW" => assoc W T R
set_option hygiene false in
local notation "Fq" => (𝟙 W ⊗ₘ F)
set_option hygiene false in
local notation "Rw" => runit W
set_option hygiene false in
local notation "f₁" => (F ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "L" => lunit T
set_option hygiene false in
local notation "L'" => lunit (T ⊗ R)
set_option hygiene false in
local notation "WL'" => (𝟙 W ⊗ₘ lunit (T ⊗ R))
set_option hygiene false in
local notation "x" => (((𝟙 W ⊗ₘ F) ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "tIRw" => (tensorIdRight (runit W) T R)
set_option hygiene false in
local notation "tIRq" => (tensorIdRight (𝟙 W ⊗ₘ F) T R)
set_option hygiene false in
local notation "μT" => (middleTwoUnitor W T)
set_option hygiene false in
local notation "μTR" => (middleTwoUnitor W (T ⊗ R))
set_option hygiene false in
local notation "πI" => (pentagonator W (unitObj B) T R)
set_option hygiene false in
local notation "πZ" => (pentagonator W Z T R)
set_option hygiene false in
local notation "aNL" => (assocNat (𝟙 W) (lunit T) (𝟙 R))
set_option hygiene false in
local notation "aNR" => (assocNat (runit W) (𝟙 T) (𝟙 R))
set_option hygiene false in
local notation "aNq" => (assocNat (𝟙 W ⊗ₘ F) (𝟙 T) (𝟙 R))
set_option hygiene false in
local notation "aNF" => (assocNat (𝟙 W) F (𝟙 T))
set_option hygiene false in
local notation "aNF'" => (assocNat (𝟙 W) F (𝟙 (T ⊗ R)))
set_option hygiene false in
local notation "aNF2" => (assocNat (𝟙 W) F (𝟙 T ⊗ₘ 𝟙 R))
set_option hygiene false in
local notation "aNf₁" => (assocNat (𝟙 W) (F ⊗ₘ 𝟙 T) (𝟙 R))
set_option hygiene false in
local notation "tRC₁" => (tensorRightComp (assoc W (unitObj B) T) (𝟙 W ⊗ₘ lunit T) R)

set_option hygiene false in
local notation "Wf₁" => (𝟙 W ⊗ₘ (F ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "WL" => (𝟙 W ⊗ₘ lunit T)
set_option hygiene false in
local notation "WaZ" => (𝟙 W ⊗ₘ assoc Z T R)
set_option hygiene false in
local notation "WaI" => (𝟙 W ⊗ₘ assoc (unitObj B) T R)
set_option hygiene false in
local notation "a₀R" => (assoc W Z T ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "aIR" => (assoc W (unitObj B) T ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "tlcT" => (tensorLeftComp W (F ⊗ₘ 𝟙 T) (lunit T))
set_option hygiene false in
local notation "tlcTR" => (tensorLeftComp W (F ⊗ₘ 𝟙 (T ⊗ R)) (lunit (T ⊗ R)))
set_option hygiene false in
local notation "tRC₀" => (tensorRightComp (assoc W Z T) (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T)) R)
set_option hygiene false in
local notation "tRCf" => (tensorRightComp (𝟙 W ⊗ₘ (F ⊗ₘ 𝟙 T)) (𝟙 W ⊗ₘ lunit T) R)
set_option hygiene false in
local notation "wNR" => (whiskerNatRight (assocNat (𝟙 W) F (𝟙 T)) (𝟙 R))
set_option hygiene false in
local notation "wNL" => (whiskerNatLeft (𝟙 W) (assocNat F (𝟙 T) (𝟙 R)))
set_option hygiene false in
local notation "tIRF" => (tensorIdRight F T R)
set_option hygiene false in
local notation "RwTR" => (runit W ⊗ₘ (𝟙 T ⊗ₘ 𝟙 R))
set_option hygiene false in
local notation "Rw'" => (runit W ⊗ₘ 𝟙 (T ⊗ R))
set_option hygiene false in
local notation "FqTR" => ((𝟙 W ⊗ₘ F) ⊗ₘ 𝟙 (T ⊗ R))
set_option hygiene false in
local notation "FqT" => ((𝟙 W ⊗ₘ F) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "FqT'" => ((𝟙 W ⊗ₘ F) ⊗ₘ (𝟙 T ⊗ₘ 𝟙 R))
set_option hygiene false in
local notation "RwT" => (runit W ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "tRCQ" => (tensorRightComp (𝟙 W ⊗ₘ F) (runit W) T)
set_option hygiene false in
local notation "tRC₂" => (tensorRightComp ((𝟙 W ⊗ₘ F) ⊗ₘ 𝟙 T) (runit W ⊗ₘ 𝟙 T) R)

set_option hygiene false in
local notation "WE" => (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T))
set_option hygiene false in
local notation "WE'" => (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 (T ⊗ R)) ≫ lunit (T ⊗ R)))
set_option hygiene false in
local notation "Wf₁R" => (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R))
set_option hygiene false in
local notation "WLR" => (𝟙 W ⊗ₘ (lunit T ⊗ₘ 𝟙 R))
set_option hygiene false in
local notation "Wf₁'" => (𝟙 W ⊗ₘ (F ⊗ₘ 𝟙 (T ⊗ R)))
set_option hygiene false in
local notation "WF2" => (𝟙 W ⊗ₘ (F ⊗ₘ (𝟙 T ⊗ₘ 𝟙 R)))
set_option hygiene false in
local notation "lTR" => (leftTwoUnitor T R)
set_option hygiene false in
local notation "tlcI" => (tensorLeftComp W (assoc (unitObj B) T R) (lunit (T ⊗ R)))

set_option hygiene false in
local notation "mTlcT" => (tensorFun B).map₂ (a := (W ⊗ (Z ⊗ T), R)) (b := (W ⊗ T, R)) ((tensorLeftComp W (F ⊗ₘ 𝟙 T) (lunit T)).inv ×ₘ 𝟙 (𝟙 R))
set_option hygiene false in
local notation "mμT" => (tensorFun B).map₂ (a := ((W ⊗ unitObj B) ⊗ T, R)) (b := (W ⊗ T, R)) ((middleTwoUnitor W T).inv ×ₘ 𝟙 (𝟙 R))
set_option hygiene false in
local notation "mλ" => (tensorFun B).map₂ (a := (W, (unitObj B ⊗ T) ⊗ R)) (b := (W, T ⊗ R)) (𝟙 (𝟙 W) ×ₘ (leftTwoUnitor T R).hom)
set_option hygiene false in
local notation "mtIRF" => (tensorFun B).map₂ (a := (W, Z ⊗ (T ⊗ R))) (b := (W, unitObj B ⊗ (T ⊗ R))) (𝟙 (𝟙 W) ×ₘ (tensorIdRight F T R).hom)

set_option maxHeartbeats 2000000 in
/-- **The core of the sink block law.** For the sink `F : Z ⟶ I` on the pair `(W, Z)` and the rests `T`, `R`: the two
isomorphisms `((a_{W,Z,T} ⊙ (U_W ⊗ E'_T)) ⊗ U_R) ⊙ a_{W,T,R} ≅ (a_{W⊗Z,T,R} ⊙ a_{W,Z,T⊗R}) ⊙ (U_W ⊗ E'_{T⊗R})` agree: through the
letters (the tensorator, the naturality of `a` at `(U_W, E'_T, U_R)`, the regroup `sinkLettersReg` under `U_W`, the
tensorator, the pentagonator) and through the box (the pass at `T` tensored with `U_R`, the naturality of `a` at
`(Q, U_T, U_R)` with the unit constraint, the pass at `T ⊗ R` read backwards). The pentagonator's modification axiom at
`(U_W, F, U_T, U_R)` and Stay's `unit_XIZW W T R`. -/
theorem sinkPass_tensor :
    (whiskerRightIso (tensorRightComp (assoc W Z T) (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T)) R).symm (assoc W T R) ≪⊗≫
      whiskerLeftIso (assoc W Z T ⊗ₘ 𝟙 R) (assocNat (𝟙 W) ((F ⊗ₘ 𝟙 T) ≫ lunit T) (𝟙 R)) ≪⊗≫
      whiskerLeftIso ((assoc W Z T ⊗ₘ 𝟙 R) ≫ assoc W (Z ⊗ T) R)
        (tlWhisk W (sinkLettersReg F T R) ≪≫
          (tensorLeftComp W (assoc Z T R) ((F ⊗ₘ 𝟙 (T ⊗ R)) ≫ lunit (T ⊗ R))).symm) ≪⊗≫
      whiskerRightIso (pentagonator W Z T R) (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 (T ⊗ R)) ≫ lunit (T ⊗ R))) ≪⊗≫ Iso.refl _ :
      ((assoc W Z T ≫ (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗ₘ 𝟙 R) ≫ assoc W T R ≅
        (assoc (W ⊗ Z) T R ≫ assoc W Z (T ⊗ R)) ≫ (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 (T ⊗ R)) ≫ lunit (T ⊗ R)))) =
    whiskerRightIso (trWhisk (sinkPass W F T) R) (assoc W T R) ≪⊗≫
      (assocNat ((𝟙 W ⊗ₘ F) ≫ runit W) (𝟙 T) (𝟙 R) ≪≫
        whiskerLeftIso (assoc (W ⊗ Z) T R) (tensorIdRight ((𝟙 W ⊗ₘ F) ≫ runit W) T R)) ≪⊗≫
      whiskerLeftIso (assoc (W ⊗ Z) T R) (sinkPass W F (T ⊗ R)).symm ≪⊗≫ Iso.refl _ := by
  have hsq₁ := map₂_prod_id_square_inv (assocNat (𝟙 W) F (𝟙 T)) R
  have hsq₂ := BraidedMonoidalBicategory.map₂_id_prod_square W (assocNat F (𝟙 T) (𝟙 R))
  have htir := congrArg Iso.hom (assocNat_tensorIdRight_third (𝟙 W) F T R)
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom] at htir
  have pn := (pentagonator_isModif (𝟙 W) F (𝟙 T) (𝟙 R)).eq
  simp only [pentSrcNat, pentTgtNat, compNat_hom, Category.assoc] at pn
  have ax := unit_XIZW W T R
  simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    tensorLeftIso₁₂, tensorRightIso₁₂, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv,
    Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp,
    Category.comp_id, id_whiskerRight, whiskerLeft_id, middleTwoUnitorSrc] at ax
  -- the tail of Stay's (U2) solved for the box side
  have hax : (tRC₁).hom ▷ aW ≫ mμT ▷ aW ≫ (aNR).hom ≫ aWI ◁ (tIRw).hom =
      (α_ _ _ _).hom ≫ (aI ⊗ₘ 𝟙 R) ◁ (aNL).hom ≫
        (aI ⊗ₘ 𝟙 R) ◁ aIT ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (leftTwoUnitor T R).hom) ≫
        (aI ⊗ₘ 𝟙 R) ◁ aIT ◁ (tensorLeftComp W aITR L').inv ≫ (aI ⊗ₘ 𝟙 R) ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
        (πI).hom ▷ WL' ≫ (α_ _ _ _).hom ≫ aWI ◁ (μTR).inv := by
    rw [← cancel_epi ((aI ⊗ₘ 𝟙 R) ◁ (aNL).inv ≫ (α_ _ _ _).inv)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
    exact ax.symm
  rw [assocNat_mid_split, assocNat_first_split]
  ext
  simp only [sinkPass, sinkLettersReg, squarePaste, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv,
    Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, tlWhisk, trWhisk,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id]
  conv_rhs => repeat rw [map₂_prod_id_comp]
  conv_rhs => repeat (first | rw [map₂_prod_id_whiskerLeft] | rw [map₂_prod_id_whiskerRight])
  conv_rhs => repeat (first | rw [map₂_prod_id_associator_hom] | rw [map₂_prod_id_associator_inv])
  conv_lhs => repeat rw [BraidedMonoidalBicategory.map₂_id_prod_comp]
  conv_lhs => repeat (first | rw [BraidedMonoidalBicategory.map₂_id_prod_whiskerLeft] | rw [BraidedMonoidalBicategory.map₂_id_prod_whiskerRight])
  conv_lhs => repeat (first | rw [BraidedMonoidalBicategory.map₂_id_prod_associator_hom] | rw [BraidedMonoidalBicategory.map₂_id_prod_associator_inv])
  rw [hsq₁, hsq₂]
  dsimp only [middleTwoUnitorSrc]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp, whiskerLeft_id, id_whiskerRight,
    whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc]
  -- the identities and the inverse pairs left by the distribution
  have hidR : ∀ {P Q : B} (f : P ⟶ Q), (tensorFun B).map₂ (𝟙 f ×ₘ 𝟙 (𝟙 R) : (f ×ₘ 𝟙 R) ⟶ (f ×ₘ 𝟙 R)) = 𝟙 (f ⊗ₘ 𝟙 R) :=
    fun f => (tensorFun B).map₂_id _
  have hidW : ∀ {P Q : B} (g : P ⟶ Q), (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ 𝟙 g : (𝟙 W ×ₘ g) ⟶ (𝟙 W ×ₘ g)) = 𝟙 (𝟙 W ⊗ₘ g) :=
    fun g => (tensorFun B).map₂_id _
  simp only [hidR, hidW, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
  -- the inverse pairs
  try rw [map₂_prod_id_hom_inv_whiskerRight_assoc]
  try simp only [hom_inv_whiskerRight_assoc]
  conv_lhs => simp only [associator_inv_naturality_right_assoc]
  try rw [whiskerLeft_map₂_id_prod_hom_inv_assoc]
  try simp only [whiskerLeft_hom_inv_assoc, whiskerLeft_whiskerLeft_hom_inv_assoc]
  symm
  -- the exchanges
  have ex1 : (aNq).hom ▷ RwTR ≫ (α_ aM FqT' RwTR).hom ≫ aM ◁ ((tIRq).hom ▷ RwTR) ≫ aM ◁ (FqTR ◁ (tIRw).hom) =
      (α_ x aWI RwTR).hom ≫ x ◁ (aWI ◁ (tIRw).hom) ≫ (α_ x aWI Rw').inv ≫ (aNq).hom ▷ Rw' ≫
        (α_ aM FqT' Rw').hom ≫ aM ◁ ((tIRq).hom ▷ Rw') := by
    calc _ = 𝟙 _ ⊗≫ (aNq).hom ▷ RwTR ⊗≫ aM ◁ ((tIRq).hom ▷ RwTR ≫ FqTR ◁ (tIRw).hom) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (aNq).hom ▷ RwTR ⊗≫ aM ◁ (FqT' ◁ (tIRw).hom ≫ (tIRq).hom ▷ Rw') ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ ((aNq).hom ▷ RwTR ≫ (aM ≫ FqT') ◁ (tIRw).hom) ⊗≫ aM ◁ ((tIRq).hom ▷ Rw') ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ ((x ≫ aWI) ◁ (tIRw).hom ≫ (aNq).hom ▷ Rw') ⊗≫ aM ◁ ((tIRq).hom ▷ Rw') ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = _ := by bicategory
  have ex2 : x ◁ (aWI ◁ (μTR).inv) ≫ (α_ x aWI Rw').inv ≫ (aNq).hom ▷ Rw' ≫ (α_ aM FqT' Rw').hom ≫
        aM ◁ ((tIRq).hom ▷ Rw') ≫ aM ◁ (FqTR ◁ (μTR).hom) =
      (α_ x aWI (aI' ≫ WL')).inv ≫ (aNq).hom ▷ (aI' ≫ WL') ≫ (α_ aM FqT' (aI' ≫ WL')).hom ≫
        aM ◁ ((tIRq).hom ▷ (aI' ≫ WL')) := by
    calc _ = 𝟙 _ ⊗≫ ((x ≫ aWI) ◁ (μTR).inv ≫ (aNq).hom ▷ Rw') ⊗≫
            aM ◁ ((tIRq).hom ▷ Rw' ≫ FqTR ◁ (μTR).hom) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ ((aNq).hom ▷ (aI' ≫ WL') ≫ (aM ≫ FqT') ◁ (μTR).inv) ⊗≫
            aM ◁ ((tIRq).hom ▷ Rw' ≫ FqTR ◁ (μTR).hom) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (aNq).hom ▷ (aI' ≫ WL') ⊗≫
            aM ◁ ((FqT' ◁ (μTR).inv ≫ (tIRq).hom ▷ Rw') ≫ FqTR ◁ (μTR).hom) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (aNq).hom ▷ (aI' ≫ WL') ⊗≫
            aM ◁ (((tIRq).hom ▷ (aI' ≫ WL') ≫ FqTR ◁ (μTR).inv) ≫ FqTR ◁ (μTR).hom) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by rw [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]; bicategory
  have ex3 := whisker_exchange (wNR).hom ((aNL).hom ≫ aIT ◁ mλ ≫ aIT ◁ (tlcI).inv ≫ (α_ aIT WaI WL').inv)
  have ex4 := whisker_exchange (a₀R ◁ (aNf₁).hom) (mλ ≫ (tlcI).inv)
  have ex5 := whisker_exchange (πZ).hom mtIRF
  have ex6 := whisker_exchange (πZ).hom (tlcTR).hom
  calc _ = 𝟙 _ ⊗≫ (tRC₀).inv ▷ aW ⊗≫ (a₀R ◁ mTlcT) ▷ aW ⊗≫
        (a₀R ◁ (tRCf).inv) ▷ aW ⊗≫ ((wNR).inv ▷ (WL ⊗ₘ 𝟙 R)) ▷ aW ⊗≫
        x ◁ ((tRC₁).hom ▷ aW ≫ mμT ▷ aW ≫ (aNR).hom) ⊗≫
        ((aNq).hom ▷ RwTR ≫ (α_ aM FqT' RwTR).hom ≫ aM ◁ ((tIRq).hom ▷ RwTR) ≫ aM ◁ (FqTR ◁ (tIRw).hom)) ⊗≫
        aM ◁ (FqTR ◁ (μTR).hom) ⊗≫ aM ◁ ((aNF').hom ▷ WL') ⊗≫ aM ◁ (aZ' ◁ (tlcTR).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tRC₀).inv ▷ aW ⊗≫ (a₀R ◁ mTlcT) ▷ aW ⊗≫
        (a₀R ◁ (tRCf).inv) ▷ aW ⊗≫ ((wNR).inv ▷ (WL ⊗ₘ 𝟙 R)) ▷ aW ⊗≫
        x ◁ ((tRC₁).hom ▷ aW ≫ mμT ▷ aW ≫ (aNR).hom ≫ aWI ◁ (tIRw).hom) ⊗≫
        (aNq).hom ▷ Rw' ⊗≫ aM ◁ ((tIRq).hom ▷ Rw') ⊗≫
        aM ◁ (FqTR ◁ (μTR).hom) ⊗≫ aM ◁ ((aNF').hom ▷ WL') ⊗≫ aM ◁ (aZ' ◁ (tlcTR).hom) ⊗≫ 𝟙 _ := by
        rw [ex1]
        bicategory
    _ = 𝟙 _ ⊗≫ (tRC₀).inv ▷ aW ⊗≫ (a₀R ◁ mTlcT) ▷ aW ⊗≫
        (a₀R ◁ (tRCf).inv) ▷ aW ⊗≫ ((wNR).inv ▷ (WL ⊗ₘ 𝟙 R)) ▷ aW ⊗≫ x ◁ ((α_ aIR (WL ⊗ₘ 𝟙 R) aW).hom ≫ aIR ◁ (aNL).hom ≫ aIR ◁ aIT ◁ mλ ≫ aIR ◁ aIT ◁ (tlcI).inv ≫ aIR ◁ (α_ aIT WaI WL').inv ≫ (α_ aIR (aIT ≫ WaI) WL').inv ≫ (πI).hom ▷ WL' ≫ (α_ aWI aI' WL').hom) ⊗≫
        (x ◁ (aWI ◁ (μTR).inv) ≫ (α_ x aWI Rw').inv ≫ (aNq).hom ▷ Rw' ≫ (α_ aM FqT' Rw').hom ≫
          aM ◁ ((tIRq).hom ▷ Rw') ≫ aM ◁ (FqTR ◁ (μTR).hom)) ⊗≫
        aM ◁ ((aNF').hom ▷ WL') ⊗≫ aM ◁ (aZ' ◁ (tlcTR).hom) ⊗≫ 𝟙 _ := by
        rw [hax]
        bicategory
    _ = 𝟙 _ ⊗≫ (tRC₀).inv ▷ aW ⊗≫ (a₀R ◁ mTlcT) ▷ aW ⊗≫
        (a₀R ◁ (tRCf).inv) ▷ aW ⊗≫ ((wNR).inv ▷ (WL ⊗ₘ 𝟙 R)) ▷ aW ⊗≫ x ◁ ((α_ aIR (WL ⊗ₘ 𝟙 R) aW).hom ≫ aIR ◁ (aNL).hom ≫ aIR ◁ aIT ◁ mλ ≫ aIR ◁ aIT ◁ (tlcI).inv ≫ aIR ◁ (α_ aIT WaI WL').inv ≫ (α_ aIR (aIT ≫ WaI) WL').inv ≫ (πI).hom ▷ WL' ≫ (α_ aWI aI' WL').hom) ⊗≫
        (aNq).hom ▷ (aI' ≫ WL') ⊗≫ aM ◁ (((tIRq).hom ▷ aI' ≫ (aNF').hom) ▷ WL') ⊗≫
        aM ◁ (aZ' ◁ (tlcTR).hom) ⊗≫ 𝟙 _ := by
        rw [ex2]
        bicategory
    _ = 𝟙 _ ⊗≫ (tRC₀).inv ▷ aW ⊗≫ (a₀R ◁ mTlcT) ▷ aW ⊗≫
        (a₀R ◁ (tRCf).inv) ▷ aW ⊗≫ ((wNR).inv ▷ (WL ⊗ₘ 𝟙 R)) ▷ aW ⊗≫ x ◁ (aIR ◁ ((aNL).hom ≫ aIT ◁ mλ ≫ aIT ◁ (tlcI).inv ≫ (α_ aIT WaI WL').inv)) ⊗≫
        (x ◁ (πI).hom ≫ (α_ x aWI aI').inv ≫ (aNq).hom ▷ aI' ≫ (α_ aM FqT' aI').hom ≫ aM ◁ (aNF2).hom ≫
          (α_ aM aZ' WF2).inv) ▷ WL' ⊗≫
        ((aM ≫ aZ') ◁ mtIRF) ▷ WL' ⊗≫ aM ◁ (aZ' ◁ (tlcTR).hom) ⊗≫ 𝟙 _ := by
        rw [htir]
        bicategory
    _ = 𝟙 _ ⊗≫ (tRC₀).inv ▷ aW ⊗≫ (a₀R ◁ mTlcT) ▷ aW ⊗≫ (a₀R ◁ (tRCf).inv) ▷ aW ⊗≫
        (wNR).inv ▷ ((WL ⊗ₘ 𝟙 R) ≫ aW) ⊗≫
        ((x ≫ aIR) ◁ ((aNL).hom ≫ aIT ◁ mλ ≫ aIT ◁ (tlcI).inv ≫ (α_ aIT WaI WL').inv) ≫ (wNR).hom ▷ ((aIT ≫ WaI) ≫ WL')) ⊗≫
        ((α_ a₀R (Wf₁ ⊗ₘ 𝟙 R) (aIT ≫ WaI)).hom ≫
          a₀R ◁ ((α_ (Wf₁ ⊗ₘ 𝟙 R) aIT WaI).inv ≫ (aNf₁).hom ▷ WaI ≫ (α_ aZT Wf₁R WaI).hom ≫ aZT ◁ (wNL).hom ≫
            (α_ aZT WaZ WF2).inv) ≫
          (α_ a₀R (aZT ≫ WaZ) WF2).inv ≫ (πZ).hom ▷ WF2) ▷ WL' ⊗≫
        ((aM ≫ aZ') ◁ mtIRF) ▷ WL' ⊗≫ aM ◁ (aZ' ◁ (tlcTR).hom) ⊗≫ 𝟙 _ := by
        rw [pn]
        bicategory
    _ = 𝟙 _ ⊗≫ (tRC₀).inv ▷ aW ⊗≫ (a₀R ◁ mTlcT) ▷ aW ⊗≫ (a₀R ◁ (tRCf).inv) ▷ aW ⊗≫
        ((wNR).inv ▷ ((WL ⊗ₘ 𝟙 R) ≫ aW) ≫ (wNR).hom ▷ ((WL ⊗ₘ 𝟙 R) ≫ aW)) ⊗≫
        (a₀R ≫ (Wf₁ ⊗ₘ 𝟙 R)) ◁ (aNL).hom ⊗≫
        ((a₀R ≫ ((Wf₁ ⊗ₘ 𝟙 R) ≫ aIT)) ◁ (mλ ≫ (tlcI).inv) ≫ (a₀R ◁ (aNf₁).hom) ▷ (WaI ≫ WL')) ⊗≫
        (a₀R ◁ (aZT ◁ (wNL).hom)) ▷ WL' ⊗≫
        ((πZ).hom ▷ WF2 ≫ (aM ≫ aZ') ◁ mtIRF) ▷ WL' ⊗≫ aM ◁ (aZ' ◁ (tlcTR).hom) ⊗≫ 𝟙 _ := by
        rw [ex3]
        bicategory
    _ = 𝟙 _ ⊗≫ (tRC₀).inv ▷ aW ⊗≫ (a₀R ◁ mTlcT) ▷ aW ⊗≫ (a₀R ◁ (tRCf).inv) ▷ aW ⊗≫
        (a₀R ≫ (Wf₁ ⊗ₘ 𝟙 R)) ◁ (aNL).hom ⊗≫
        ((a₀R ◁ (aNf₁).hom) ▷ WLR ≫ (a₀R ≫ (aZT ≫ Wf₁R)) ◁ (mλ ≫ (tlcI).inv)) ⊗≫
        (a₀R ◁ (aZT ◁ (wNL).hom)) ▷ WL' ⊗≫
        ((a₀R ≫ (aZT ≫ WaZ)) ◁ mtIRF ≫ (πZ).hom ▷ Wf₁') ▷ WL' ⊗≫ aM ◁ (aZ' ◁ (tlcTR).hom) ⊗≫ 𝟙 _ := by
        rw [inv_hom_whiskerRight, ex4, ← ex5]
        bicategory
    _ = 𝟙 _ ⊗≫ (tRC₀).inv ▷ aW ⊗≫ (a₀R ◁ mTlcT) ▷ aW ⊗≫ (a₀R ◁ (tRCf).inv) ▷ aW ⊗≫
        (a₀R ≫ (Wf₁ ⊗ₘ 𝟙 R)) ◁ (aNL).hom ⊗≫ (a₀R ◁ (aNf₁).hom) ▷ WLR ⊗≫
        (a₀R ≫ (aZT ≫ Wf₁R)) ◁ (mλ ≫ (tlcI).inv) ⊗≫ (a₀R ◁ (aZT ◁ (wNL).hom)) ▷ WL' ⊗≫
        (a₀R ≫ (aZT ≫ WaZ)) ◁ mtIRF ▷ WL' ⊗≫
        ((πZ).hom ▷ (Wf₁' ≫ WL') ≫ (aM ≫ aZ') ◁ (tlcTR).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [← ex6]
        bicategory



end Core

end Core

section Mates

/-- The regroup `sinkRegroupR` is the mate of the forward pass `sinkPass` along `a_{W,y₁⊗y₂,X} ⊣ a•`, after the tensorator. -/
theorem sinkRegroupR_eq_sinkPass (W y₁ y₂ X : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    sinkRegroupR F W X =
      (tensorLeftComp W (assocInv y₁ y₂ X) ((F ⊗ₘ 𝟙 X) ≫ lunit X)).symm ≪≫
        whiskerLeftIso (𝟙 W ⊗ₘ assocInv y₁ y₂ X) (varSrcFirst (assocCounit W (y₁ ⊗ y₂) X) (sinkPass W F X)) ≪≫
        (α_ _ _ _).symm := by
  ext
  simp only [sinkRegroupR, varSrcFirst, varTgtFirst, sinkPass, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv,
    Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id]
  calc _ = (tensorLeftComp W (assocInv y₁ y₂ X) ((F ⊗ₘ 𝟙 X) ≫ lunit X)).inv ⊗≫
        (𝟙 W ⊗ₘ assocInv y₁ y₂ X) ◁ (𝟙 (W ⊗ ((y₁ ⊗ y₂) ⊗ X)) ◁ (tensorLeftComp W (F ⊗ₘ 𝟙 X) (lunit X)).inv ≫
          (assocCounit W (y₁ ⊗ y₂) X).inv ▷ ((𝟙 W ⊗ₘ (F ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ lunit X))) ⊗≫
        (𝟙 W ⊗ₘ assocInv y₁ y₂ X) ◁ (assocInv W (y₁ ⊗ y₂) X ◁ ((assocNat (𝟙 W) F (𝟙 X)).inv ▷ (𝟙 W ⊗ₘ lunit X))) ⊗≫
        (𝟙 W ⊗ₘ assocInv y₁ y₂ X) ◁ (assocInv W (y₁ ⊗ y₂) X ◁ (((𝟙 W ⊗ₘ F) ⊗ₘ 𝟙 X) ◁ (middleTwoUnitor W X).inv)) ⊗≫
        (𝟙 W ⊗ₘ assocInv y₁ y₂ X) ◁ (assocInv W (y₁ ⊗ y₂) X ◁ (tensorRightComp (𝟙 W ⊗ₘ F) (runit W) X).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (tensorLeftComp W (assocInv y₁ y₂ X) ((F ⊗ₘ 𝟙 X) ≫ lunit X)).inv ⊗≫
        (𝟙 W ⊗ₘ assocInv y₁ y₂ X) ◁ ((assocCounit W (y₁ ⊗ y₂) X).inv ▷ (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 X) ≫ lunit X)) ≫
          (assocInv W (y₁ ⊗ y₂) X ≫ assoc W (y₁ ⊗ y₂) X) ◁ (tensorLeftComp W (F ⊗ₘ 𝟙 X) (lunit X)).inv) ⊗≫
        (𝟙 W ⊗ₘ assocInv y₁ y₂ X) ◁ (assocInv W (y₁ ⊗ y₂) X ◁ ((assocNat (𝟙 W) F (𝟙 X)).inv ▷ (𝟙 W ⊗ₘ lunit X))) ⊗≫
        (𝟙 W ⊗ₘ assocInv y₁ y₂ X) ◁ (assocInv W (y₁ ⊗ y₂) X ◁ (((𝟙 W ⊗ₘ F) ⊗ₘ 𝟙 X) ◁ (middleTwoUnitor W X).inv)) ⊗≫
        (𝟙 W ⊗ₘ assocInv y₁ y₂ X) ◁ (assocInv W (y₁ ⊗ y₂) X ◁ (tensorRightComp (𝟙 W ⊗ₘ F) (runit W) X).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- The unit of `a_{M,T,R}` followed by the lowering of a box `f : M ⟶ W` from the pair rest to the strand rest is the
naturality of `a` at `(f, U_T, U_R)` with the unit constraint: the lowering is the mate of `assocNat f (𝟙 T) (𝟙 R) ≪≫
tensorIdRight` along `a ⊣ a•`. -/
theorem assocUnit_boxLower {M W : B} (f : M ⟶ W) (T R : B) :
    (λ_ (((f ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R) ≫ assoc W T R)).inv ≫
        (assocUnit M T R).hom ▷ (((f ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R) ≫ assoc W T R) ≫ (α_ _ _ _).hom ≫
        assoc M T R ◁ (Iso.refl _ ≪⊗≫ whiskerRightIso ((assocInvNat f (𝟙 T) (𝟙 R)).symm ≪≫
            whiskerRightIso (tensorIdRight f T R) (assocInv W T R)) (assoc W T R) ≪⊗≫
          whiskerLeftIso (f ⊗ₘ 𝟙 (T ⊗ R)) (assocCounit W T R) ≪⊗≫ Iso.refl _ :
          assocInv M T R ≫ ((f ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R) ≫ assoc W T R ≅ f ⊗ₘ 𝟙 (T ⊗ R)).hom =
      (assocNat f (𝟙 T) (𝟙 R)).hom ≫ assoc M T R ◁ (tensorIdRight f T R).hom := by
  have triL : (assocUnit M T R).hom ▷ assoc M T R ≫ (α_ _ _ _).hom ≫ assoc M T R ◁ (assocCounit M T R).hom =
      (λ_ _).hom ≫ (ρ_ _).inv := ((assocEquiv B).app (M, T, R)).adj.left_triangle_explicit
  have triW : (assocUnit W T R).hom ▷ assoc W T R ≫ (α_ _ _ _).hom ≫ assoc W T R ◁ (assocCounit W T R).hom =
      (λ_ _).hom ≫ (ρ_ _).inv := ((assocEquiv B).app (W, T, R)).adj.left_triangle_explicit
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp,
    Category.comp_id]
  rw [assocInvNat_inv_eq]
  calc _ = 𝟙 _ ⊗≫ ((assocUnit M T R).hom ▷ (((f ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R) ≫ assoc W T R) ≫
          (assoc M T R ≫ assocInv M T R) ◁
            (((f ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R) ◁ ((λ_ (assoc W T R)).inv ≫ (assocUnit W T R).hom ▷ assoc W T R ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
              (assocNat f (𝟙 T) (𝟙 R)).hom ▷ (assocInv W T R ≫ assoc W T R) ≫ (α_ _ _ _).hom)) ⊗≫
        assoc M T R ◁ ((assocCounit M T R).hom ▷ ((f ⊗ₘ (𝟙 T ⊗ₘ 𝟙 R)) ≫ (assocInv W T R ≫ assoc W T R))) ⊗≫
        assoc M T R ◁ ((tensorIdRight f T R).hom ▷ (assocInv W T R ≫ assoc W T R)) ⊗≫
        assoc M T R ◁ ((f ⊗ₘ 𝟙 (T ⊗ R)) ◁ (assocCounit W T R).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁
            (((f ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R) ◁ ((λ_ (assoc W T R)).inv ≫ (assocUnit W T R).hom ▷ assoc W T R ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
              (assocNat f (𝟙 T) (𝟙 R)).hom ▷ (assocInv W T R ≫ assoc W T R) ≫ (α_ _ _ _).hom) ≫
          (assocUnit M T R).hom ▷ (assoc M T R ≫ ((f ⊗ₘ (𝟙 T ⊗ₘ 𝟙 R)) ≫ (assocInv W T R ≫ assoc W T R)))) ⊗≫
        assoc M T R ◁ ((assocCounit M T R).hom ▷ ((f ⊗ₘ (𝟙 T ⊗ₘ 𝟙 R)) ≫ (assocInv W T R ≫ assoc W T R))) ⊗≫
        assoc M T R ◁ ((tensorIdRight f T R).hom ▷ (assocInv W T R ≫ assoc W T R)) ⊗≫
        assoc M T R ◁ ((f ⊗ₘ 𝟙 (T ⊗ R)) ◁ (assocCounit W T R).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((f ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R) ◁ ((λ_ (assoc W T R)).inv ≫ (assocUnit W T R).hom ▷ assoc W T R ≫ (α_ _ _ _).hom) ⊗≫
        (assocNat f (𝟙 T) (𝟙 R)).hom ▷ (assocInv W T R ≫ assoc W T R) ⊗≫
        ((assocUnit M T R).hom ▷ assoc M T R ≫ (α_ _ _ _).hom ≫ assoc M T R ◁ (assocCounit M T R).hom) ▷
          ((f ⊗ₘ (𝟙 T ⊗ₘ 𝟙 R)) ≫ (assocInv W T R ≫ assoc W T R)) ⊗≫
        assoc M T R ◁ ((tensorIdRight f T R).hom ▷ (assocInv W T R ≫ assoc W T R)) ⊗≫
        assoc M T R ◁ ((f ⊗ₘ 𝟙 (T ⊗ R)) ◁ (assocCounit W T R).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((f ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R) ◁ ((λ_ (assoc W T R)).inv ≫ (assocUnit W T R).hom ▷ assoc W T R ≫ (α_ _ _ _).hom) ⊗≫
        (((assocNat f (𝟙 T) (𝟙 R)).hom ≫ assoc M T R ◁ (tensorIdRight f T R).hom) ▷ (assocInv W T R ≫ assoc W T R) ≫
          (assoc M T R ≫ (f ⊗ₘ 𝟙 (T ⊗ R))) ◁ (assocCounit W T R).hom) ⊗≫ 𝟙 _ := by
        rw [triL]
        bicategory
    _ = 𝟙 _ ⊗≫ ((f ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R) ◁ ((λ_ (assoc W T R)).inv ≫ (assocUnit W T R).hom ▷ assoc W T R ≫ (α_ _ _ _).hom ≫
          assoc W T R ◁ (assocCounit W T R).hom) ⊗≫
        ((assocNat f (𝟙 T) (𝟙 R)).hom ≫ assoc M T R ◁ (tensorIdRight f T R).hom) ▷ 𝟙 _ ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = _ := by
        rw [triW]
        bicategory

/-- **The two mates of the pentagonator on the strands agree.** The unit of the re-nesting `ψ = srcNest y₁ y₂ T R`
(`compUnit₂` of the unit of `a_{y₁,y₂⊗T,R}` and the whiskered unit of `a_{y₂,T,R}`) followed by `ψ ◁ π•_{y₁,y₂,T,R}`
(the full reversal `pentRev`) is the mate of the pentagonator on the other side: the unit of `a_{y₁⊗y₂,T,R}` inserted
and `pentSq''` read backwards, whiskered by `a•_{y₁⊗y₂,T,R}` (the composite left triangle of `ψ ⊣ ψ•`, one interchange). -/
theorem srcNest_unit_pentRev (y₁ y₂ T R : B) :
    (λ_ (assocInv y₁ y₂ T ⊗ₘ 𝟙 R)).inv ≫
        (compUnit₂ (assocUnit y₁ (y₂ ⊗ T) R) (whiskerLeftEquivUnit y₁ (assocUnit y₂ T R))).hom ▷ (assocInv y₁ y₂ T ⊗ₘ 𝟙 R) ≫
        (α_ _ _ _).hom ≫ srcNest y₁ y₂ T R ◁ ((α_ (𝟙 y₁ ⊗ₘ assocInv y₂ T R) (assocInv y₁ (y₂ ⊗ T) R) (assocInv y₁ y₂ T ⊗ₘ 𝟙 R)).hom ≫ (pentRev y₁ y₂ T R).hom) =
      (ρ_ (assocInv y₁ y₂ T ⊗ₘ 𝟙 R)).inv ≫ (assocInv y₁ y₂ T ⊗ₘ 𝟙 R) ◁ (assocUnit (y₁ ⊗ y₂) T R).hom ≫ (α_ _ _ _).inv ≫
        (pentSq'' y₁ y₂ T R).inv ▷ assocInv (y₁ ⊗ y₂) T R ≫ (α_ _ _ _).hom := by
  have tri₁ := ((assocEquiv B).app (y₁, y₂ ⊗ T, R)).adj.left_triangle_explicit
  have tri₂ := whiskerLeftEquiv_left_triangle y₁ (assocUnit y₂ T R) (assocCounit y₂ T R)
    ((assocEquiv B).app (y₂, T, R)).adj.left_triangle_explicit
  have triψ := compUnit₂_left_triangle (assocUnit y₁ (y₂ ⊗ T) R) (assocCounit y₁ (y₂ ⊗ T) R)
    (whiskerLeftEquivUnit y₁ (assocUnit y₂ T R)) (whiskerLeftEquivCounit y₁ (assocCounit y₂ T R)) tri₁ tri₂
  have hεF : (compCounit₂ (whiskerRightEquivCounit (assocCounit y₁ y₂ T) R)
      (compCounit₂ (assocCounit y₁ (y₂ ⊗ T) R) (whiskerLeftEquivCounit y₁ (assocCounit y₂ T R)))).hom =
      (α_ _ _ _).hom ≫
        ((𝟙 y₁ ⊗ₘ assocInv y₂ T R) ≫ assocInv y₁ (y₂ ⊗ T) R) ◁ ((α_ _ _ _).inv ≫
          (whiskerRightEquivCounit (assocCounit y₁ y₂ T) R).hom ▷ (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R)) ≫
          (λ_ _).hom) ≫
        (compCounit₂ (assocCounit y₁ (y₂ ⊗ T) R) (whiskerLeftEquivCounit y₁ (assocCounit y₂ T R))).hom := by
    simp only [compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  simp only [pentRev, fullMate, pentSq'', srcNest, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id]
  rw [hεF]
  calc _ = 𝟙 _ ⊗≫
        ((compUnit₂ (assocUnit y₁ (y₂ ⊗ T) R) (whiskerLeftEquivUnit y₁ (assocUnit y₂ T R))).hom ▷
            (assocInv y₁ y₂ T ⊗ₘ 𝟙 R) ≫
          ((assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R)) ≫ ((𝟙 y₁ ⊗ₘ assocInv y₂ T R) ≫ assocInv y₁ (y₂ ⊗ T) R)) ◁
            ((ρ_ (assocInv y₁ y₂ T ⊗ₘ 𝟙 R)).inv ≫ (assocInv y₁ y₂ T ⊗ₘ 𝟙 R) ◁ (compUnit₂ (assocUnit (y₁ ⊗ y₂) T R) (assocUnit y₁ y₂ (T ⊗ R))).hom ≫
              (α_ _ _ _).inv ≫
              ((assocInv y₁ y₂ T ⊗ₘ 𝟙 R) ◁ (pentagonator y₁ y₂ T R).inv) ▷
                (assocInv y₁ y₂ (T ⊗ R) ≫ assocInv (y₁ ⊗ y₂) T R) ≫
              (α_ _ _ _).inv ▷ (assocInv y₁ y₂ (T ⊗ R) ≫ assocInv (y₁ ⊗ y₂) T R) ≫
              ((whiskerRightEquivCounit (assocCounit y₁ y₂ T) R).hom ▷ (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R))) ▷
                (assocInv y₁ y₂ (T ⊗ R) ≫ assocInv (y₁ ⊗ y₂) T R) ≫
              (λ_ _).hom ▷ (assocInv y₁ y₂ (T ⊗ R) ≫ assocInv (y₁ ⊗ y₂) T R))) ⊗≫
        (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R)) ◁
          ((compCounit₂ (assocCounit y₁ (y₂ ⊗ T) R) (whiskerLeftEquivCounit y₁ (assocCounit y₂ T R))).hom ▷
            (assocInv y₁ y₂ (T ⊗ R) ≫ assocInv (y₁ ⊗ y₂) T R)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
        (𝟙 _ ◁
            ((ρ_ (assocInv y₁ y₂ T ⊗ₘ 𝟙 R)).inv ≫ (assocInv y₁ y₂ T ⊗ₘ 𝟙 R) ◁ (compUnit₂ (assocUnit (y₁ ⊗ y₂) T R) (assocUnit y₁ y₂ (T ⊗ R))).hom ≫
              (α_ _ _ _).inv ≫
              ((assocInv y₁ y₂ T ⊗ₘ 𝟙 R) ◁ (pentagonator y₁ y₂ T R).inv) ▷
                (assocInv y₁ y₂ (T ⊗ R) ≫ assocInv (y₁ ⊗ y₂) T R) ≫
              (α_ _ _ _).inv ▷ (assocInv y₁ y₂ (T ⊗ R) ≫ assocInv (y₁ ⊗ y₂) T R) ≫
              ((whiskerRightEquivCounit (assocCounit y₁ y₂ T) R).hom ▷ (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R))) ▷
                (assocInv y₁ y₂ (T ⊗ R) ≫ assocInv (y₁ ⊗ y₂) T R) ≫
              (λ_ _).hom ▷ (assocInv y₁ y₂ (T ⊗ R) ≫ assocInv (y₁ ⊗ y₂) T R)) ≫
          (compUnit₂ (assocUnit y₁ (y₂ ⊗ T) R) (whiskerLeftEquivUnit y₁ (assocUnit y₂ T R))).hom ▷
            ((assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R)) ≫ (assocInv y₁ y₂ (T ⊗ R) ≫ assocInv (y₁ ⊗ y₂) T R))) ⊗≫
        (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R)) ◁
          ((compCounit₂ (assocCounit y₁ (y₂ ⊗ T) R) (whiskerLeftEquivCounit y₁ (assocCounit y₂ T R))).hom ▷
            (assocInv y₁ y₂ (T ⊗ R) ≫ assocInv (y₁ ⊗ y₂) T R)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        try bicategory
    _ = 𝟙 _ ⊗≫
        ((ρ_ (assocInv y₁ y₂ T ⊗ₘ 𝟙 R)).inv ≫ (assocInv y₁ y₂ T ⊗ₘ 𝟙 R) ◁ (compUnit₂ (assocUnit (y₁ ⊗ y₂) T R) (assocUnit y₁ y₂ (T ⊗ R))).hom ≫
          (α_ _ _ _).inv ≫
          ((assocInv y₁ y₂ T ⊗ₘ 𝟙 R) ◁ (pentagonator y₁ y₂ T R).inv) ▷
            (assocInv y₁ y₂ (T ⊗ R) ≫ assocInv (y₁ ⊗ y₂) T R) ≫
          (α_ _ _ _).inv ▷ (assocInv y₁ y₂ (T ⊗ R) ≫ assocInv (y₁ ⊗ y₂) T R) ≫
          ((whiskerRightEquivCounit (assocCounit y₁ y₂ T) R).hom ▷ (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R))) ▷
            (assocInv y₁ y₂ (T ⊗ R) ≫ assocInv (y₁ ⊗ y₂) T R) ≫
          (λ_ _).hom ▷ (assocInv y₁ y₂ (T ⊗ R) ≫ assocInv (y₁ ⊗ y₂) T R)) ⊗≫
        ((compUnit₂ (assocUnit y₁ (y₂ ⊗ T) R) (whiskerLeftEquivUnit y₁ (assocUnit y₂ T R))).hom ▷
            (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R)) ≫ (α_ _ _ _).hom ≫
          (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R)) ◁
            (compCounit₂ (assocCounit y₁ (y₂ ⊗ T) R) (whiskerLeftEquivCounit y₁ (assocCounit y₂ T R))).hom) ▷
          (assocInv y₁ y₂ (T ⊗ R) ≫ assocInv (y₁ ⊗ y₂) T R) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [triψ]
        simp only [compUnit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
        bicategory

end Mates

section Strand

/-- The regroup of the split sink letters at the tensored rest: `((F ⊗ U_T) ⊗ U_R) ⊙ (L_T ⊗ U_R) ≅ a_{Z,T,R} ⊙ E'_{T⊗R}`
(`sinkLettersReg` without its leading tensorator). -/
def sinkLettersReg' {Z : B} (F : Z ⟶ unitObj B) (T R : B) :
    ((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R) ≫ (lunit T ⊗ₘ 𝟙 R) ≅ assoc Z T R ≫ ((F ⊗ₘ 𝟙 (T ⊗ R)) ≫ lunit (T ⊗ R)) :=
  whiskerLeftIso ((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R) (leftTwoUnitor T R) ≪⊗≫
    whiskerRightIso (assocNat F (𝟙 T) (𝟙 R)) (lunit (T ⊗ R)) ≪⊗≫
    whiskerLeftIso (assoc Z T R) (whiskerRightIso (tensorIdRight F T R) (lunit (T ⊗ R))) ≪⊗≫ Iso.refl _

theorem sinkLettersReg_eq {Z : B} (F : Z ⟶ unitObj B) (T R : B) :
    sinkLettersReg F T R = (tensorRightComp (F ⊗ₘ 𝟙 T) (lunit T) R).symm ≪≫ sinkLettersReg' F T R := by
  ext
  simp only [sinkLettersReg, sinkLettersReg', bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

section S1b
variable {Z : B} (F : Z ⟶ unitObj B) (T R : B)
set_option hygiene false in
local notation "aZ'" => assocInv Z T R
set_option hygiene false in
local notation "aZ" => assoc Z T R
set_option hygiene false in
local notation "aI" => assoc (unitObj B) T R
set_option hygiene false in
local notation "aI'" => assocInv (unitObj B) T R
set_option hygiene false in
local notation "A₀" => ((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "F'" => (F ⊗ₘ (𝟙 T ⊗ₘ 𝟙 R))
set_option hygiene false in
local notation "F₁" => (F ⊗ₘ 𝟙 (T ⊗ R))
set_option hygiene false in
local notation "LT" => (lunit T ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "LTR" => lunit (T ⊗ R)
set_option hygiene false in
local notation "ηI" => (assocUnit (unitObj B) T R).hom
set_option hygiene false in
local notation "εI" => (assocCounit (unitObj B) T R).hom
set_option hygiene false in
local notation "εZ" => (assocCounit Z T R).hom
set_option hygiene false in
local notation "aN" => (assocNat F (𝟙 T) (𝟙 R)).hom
set_option hygiene false in
local notation "tIR" => (tensorIdRight F T R).hom
set_option hygiene false in
local notation "λ₂" => (leftTwoUnitor T R).hom
set_option hygiene false in
local notation "θ" => (leftTwoUnitorAssocInv T R).hom
set_option hygiene false in
local notation "Ψ" => (aZ' ◁ aN ≫ (α_ _ _ _).inv ≫ εZ ▷ F' ≫ (λ_ _).hom ≫ tIR)

/-- (S1b) The sink-letter part of `sinkRegroup` (the naturality of `a•` at `(F, U_T, U_R)` read backwards, the unit
constraint, Stay's `λ` mated along `a_{I,T,R}`) is the `varTgtFirst`-mate of `sinkLettersReg'` along `a_{Z,T,R} ⊣ a•`. -/
theorem sinkLetters_mate :
    (assocInvNat F (𝟙 T) (𝟙 R)).inv ▷ LT ≫ (α_ _ _ _).hom ≫ tIR ▷ (aI' ≫ LT) ≫ F₁ ◁ θ =
      (α_ _ _ _).hom ≫ aZ' ◁ (sinkLettersReg' F T R).hom ≫ (α_ _ _ _).inv ≫
        εZ ▷ (F₁ ≫ LTR) ≫ (λ_ _).hom := by
  have triI : ηI ▷ aI ≫ (α_ _ _ _).hom ≫ aI ◁ εI = (λ_ _).hom ≫ (ρ_ _).inv :=
    ((assocEquiv B).app (unitObj B, T, R)).adj.left_triangle_explicit
  have ex1 := whisker_exchange Ψ θ
  have ex2 := whisker_exchange (h := LT) (i := aI ≫ LTR) ηI λ₂
  have ex3 := whisker_exchange εZ (tIR ▷ LTR)
  rw [assocInvNat_inv_eq]
  simp only [sinkLettersReg', bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 ((aZ' ≫ A₀) ≫ LT : Z ⊗ (T ⊗ R) ⟶ T ⊗ R) ⊗≫ (aZ' ≫ A₀) ◁ (ηI ▷ LT) ⊗≫ (Ψ ▷ (aI' ≫ LT) ≫ F₁ ◁ θ) := by bicategory
    _ = 𝟙 ((aZ' ≫ A₀) ≫ LT : Z ⊗ (T ⊗ R) ⟶ T ⊗ R) ⊗≫ (aZ' ≫ A₀) ◁ (ηI ▷ LT) ⊗≫ ((aZ' ≫ (A₀ ≫ aI)) ◁ θ ≫ Ψ ▷ LTR) := by rw [← ex1]
    _ = 𝟙 ((aZ' ≫ A₀) ≫ LT : Z ⊗ (T ⊗ R) ⟶ T ⊗ R) ⊗≫ (aZ' ≫ A₀) ◁ (ηI ▷ LT ≫ (aI ≫ aI') ◁ λ₂) ⊗≫ (aZ' ≫ A₀) ◁ (aI ◁ (εI ▷ LTR)) ⊗≫
          Ψ ▷ LTR := by
      simp only [leftTwoUnitorAssocInv, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
      bicategory
    _ = 𝟙 ((aZ' ≫ A₀) ≫ LT : Z ⊗ (T ⊗ R) ⟶ T ⊗ R) ⊗≫ (aZ' ≫ A₀) ◁ (𝟙 ((unitObj B ⊗ T) ⊗ R) ◁ λ₂ ≫ ηI ▷ (aI ≫ LTR)) ⊗≫ (aZ' ≫ A₀) ◁ (aI ◁ (εI ▷ LTR)) ⊗≫
          Ψ ▷ LTR := by rw [← ex2]
    _ = 𝟙 ((aZ' ≫ A₀) ≫ LT : Z ⊗ (T ⊗ R) ⟶ T ⊗ R) ⊗≫ (aZ' ≫ A₀) ◁ λ₂ ⊗≫ (aZ' ≫ A₀) ◁ ((ηI ▷ aI ≫ (α_ _ _ _).hom ≫ aI ◁ εI) ▷ LTR) ⊗≫
          Ψ ▷ LTR := by bicategory
    _ = 𝟙 ((aZ' ≫ A₀) ≫ LT : Z ⊗ (T ⊗ R) ⟶ T ⊗ R) ⊗≫ (aZ' ≫ A₀) ◁ λ₂ ⊗≫ (aZ' ≫ A₀) ◁ (((λ_ aI).hom ≫ (ρ_ aI).inv) ▷ LTR) ⊗≫
          Ψ ▷ LTR := by rw [triI]
    _ = 𝟙 ((aZ' ≫ A₀) ≫ LT : Z ⊗ (T ⊗ R) ⟶ T ⊗ R) ⊗≫ (aZ' ≫ A₀) ◁ λ₂ ⊗≫ aZ' ◁ (aN ▷ LTR) ⊗≫ (εZ ▷ (F' ≫ LTR) ≫ 𝟙 (Z ⊗ (T ⊗ R)) ◁ (tIR ▷ LTR)) ⊗≫ 𝟙 (F₁ ≫ LTR) := by
      bicategory
    _ = _ := by rw [← ex3]; bicategory

end S1b

end Strand

section InvForward

section S1
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (T R : B)
set_option hygiene false in
local notation "E'_" X => ((F ⊗ₘ 𝟙 X) ≫ lunit X)
set_option hygiene false in
local notation "E_" X => (assocInv y₁ y₂ X ≫ (F ⊗ₘ 𝟙 X) ≫ lunit X)
set_option hygiene false in
local notation "aYT" => assoc y₁ (y₂ ⊗ T) R
set_option hygiene false in
local notation "aYT'" => assocInv y₁ (y₂ ⊗ T) R
set_option hygiene false in
local notation "Wa" => (𝟙 y₁ ⊗ₘ assoc y₂ T R)
set_option hygiene false in
local notation "Wa'" => (𝟙 y₁ ⊗ₘ assocInv y₂ T R)
set_option hygiene false in
local notation "a•T" => assocInv y₁ y₂ T
set_option hygiene false in
local notation "a•TR" => assocInv y₁ y₂ (T ⊗ R)
set_option hygiene false in
local notation "aY" => assoc (y₁ ⊗ y₂) T R
set_option hygiene false in
local notation "a•Y" => assocInv (y₁ ⊗ y₂) T R
set_option hygiene false in
local notation "A₀" => ((F ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "LT" => (lunit T ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "F₁" => (F ⊗ₘ 𝟙 (T ⊗ R))
set_option hygiene false in
local notation "aI'" => assocInv (unitObj B) T R
set_option hygiene false in
local notation "cu" => (compUnit₂ (assocUnit y₁ (y₂ ⊗ T) R) (whiskerLeftEquivUnit y₁ (assocUnit y₂ T R))).hom
set_option hygiene false in
local notation "pR" => (pentRev y₁ y₂ T R).hom
set_option hygiene false in
local notation "pS" => (pentSq'' y₁ y₂ T R).inv
set_option hygiene false in
local notation "ηY" => (assocUnit (y₁ ⊗ y₂) T R).hom
set_option hygiene false in
local notation "εY" => (assocCounit (y₁ ⊗ y₂) T R).hom
set_option hygiene false in
local notation "sLR'" => (sinkLettersReg' F T R).hom
set_option hygiene false in
local notation "SL" => ((assocInvNat F (𝟙 T) (𝟙 R)).inv ▷ (lunit T ⊗ₘ 𝟙 R) ≫ (α_ _ _ _).hom ≫
  (tensorIdRight F T R).hom ▷ (assocInv (unitObj B) T R ≫ (lunit T ⊗ₘ 𝟙 R)) ≫
  (F ⊗ₘ 𝟙 (T ⊗ R)) ◁ (leftTwoUnitorAssocInv T R).hom)
set_option hygiene false in
local notation "t3" => ((tensorRightComp (assocInv y₁ y₂ T) ((F ⊗ₘ 𝟙 T) ≫ lunit T) R).inv ≫
  (assocInv y₁ y₂ T ⊗ₘ 𝟙 R) ◁ (tensorRightComp (F ⊗ₘ 𝟙 T) (lunit T) R).inv)

/-- (S1) The inlined body of `sinkRegroupInv` (the composite unit of `srcNest`, then `sinkRegroup` backwards) in forward
form: the tensorator, `sinkLettersReg` under `a• ⊗ U_R`, and `pentSq''` backwards. -/
theorem sinkRegroupInv_forward :
    ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit y₁ (y₂ ⊗ T) R) ((E_ T) ⊗ₘ 𝟙 R) ≪⊗≫
      whiskerLeftIso (assoc y₁ (y₂ ⊗ T) R)
        (whiskerRightIso (whiskerLeftEquivUnit y₁ (assocUnit y₂ T R))
          (assocInv y₁ (y₂ ⊗ T) R ≫ ((E_ T) ⊗ₘ 𝟙 R))) ≪⊗≫
      whiskerLeftIso (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R)) (sinkRegroup F T R).symm ≪⊗≫ Iso.refl _ :
      (E_ T) ⊗ₘ 𝟙 R ≅ assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R) ≫ (E_ (T ⊗ R))) =
    ((tensorRightComp (assocInv y₁ y₂ T) (E'_ T) R).symm ≪⊗≫
      whiskerLeftIso (assocInv y₁ y₂ T ⊗ₘ 𝟙 R) (sinkLettersReg F T R) ≪⊗≫
      whiskerRightIso (pentSq'' y₁ y₂ T R).symm (E'_ (T ⊗ R)) ≪⊗≫ Iso.refl _ :
      (E_ T) ⊗ₘ 𝟙 R ≅ assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R) ≫ (E_ (T ⊗ R))) := by
  have triY : ηY ▷ aY ≫ (α_ _ _ _).hom ≫ aY ◁ εY = (λ_ _).hom ≫ (ρ_ _).inv :=
    ((assocEquiv B).app (y₁ ⊗ y₂, T, R)).adj.left_triangle_explicit
  have ex0 := whisker_exchange (g := (aYT ≫ Wa) ≫ (Wa' ≫ aYT')) cu t3
  have ex1 := whisker_exchange (h := A₀ ≫ LT) (i := aY ≫ (E'_ (T ⊗ R))) (pS ▷ a•Y) sLR'
  have ex2 := whisker_exchange (h := A₀ ≫ LT) (i := aY ≫ (E'_ (T ⊗ R))) ηY sLR'
  have ex3 := whisker_exchange pS (εY ▷ (E'_ (T ⊗ R)))
  rw [sinkLettersReg_eq]
  ext
  simp only [sinkRegroup, tensorRightComp₃, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso]
  calc _ = 𝟙 ((E_ T) ⊗ₘ 𝟙 R) ⊗≫ (cu ▷ ((E_ T) ⊗ₘ 𝟙 R) ≫ ((aYT ≫ Wa) ≫ (Wa' ≫ aYT')) ◁ t3) ⊗≫
          (aYT ≫ Wa) ◁ (pR ▷ (A₀ ≫ LT)) ⊗≫ (aYT ≫ Wa) ◁ (a•TR ◁ SL) ⊗≫
          𝟙 (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R) ≫ (E_ (T ⊗ R))) := by
        simp only [compUnit₂, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 ((E_ T) ⊗ₘ 𝟙 R) ⊗≫ (𝟙 ((y₁ ⊗ (y₂ ⊗ T)) ⊗ R) ◁ t3 ≫ cu ▷ ((a•T ⊗ₘ 𝟙 R) ≫ (A₀ ≫ LT))) ⊗≫
          (aYT ≫ Wa) ◁ (pR ▷ (A₀ ≫ LT)) ⊗≫ (aYT ≫ Wa) ◁ (a•TR ◁ SL) ⊗≫
          𝟙 (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R) ≫ (E_ (T ⊗ R))) := by rw [← ex0]
    _ = 𝟙 ((E_ T) ⊗ₘ 𝟙 R) ⊗≫ t3 ⊗≫
          ((λ_ (assocInv y₁ y₂ T ⊗ₘ 𝟙 R)).inv ≫
            (compUnit₂ (assocUnit y₁ (y₂ ⊗ T) R) (whiskerLeftEquivUnit y₁ (assocUnit y₂ T R))).hom ▷
              (assocInv y₁ y₂ T ⊗ₘ 𝟙 R) ≫ (α_ _ _ _).hom ≫
            srcNest y₁ y₂ T R ◁ ((α_ (𝟙 y₁ ⊗ₘ assocInv y₂ T R) (assocInv y₁ (y₂ ⊗ T) R)
              (assocInv y₁ y₂ T ⊗ₘ 𝟙 R)).hom ≫ (pentRev y₁ y₂ T R).hom)) ▷ (A₀ ≫ LT) ⊗≫
          (aYT ≫ Wa) ◁ (a•TR ◁ SL) ⊗≫
          𝟙 (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R) ≫ (E_ (T ⊗ R))) := by bicategory
    _ = 𝟙 ((E_ T) ⊗ₘ 𝟙 R) ⊗≫ t3 ⊗≫
          ((ρ_ (assocInv y₁ y₂ T ⊗ₘ 𝟙 R)).inv ≫ (assocInv y₁ y₂ T ⊗ₘ 𝟙 R) ◁ (assocUnit (y₁ ⊗ y₂) T R).hom ≫
            (α_ _ _ _).inv ≫ (pentSq'' y₁ y₂ T R).inv ▷ assocInv (y₁ ⊗ y₂) T R ≫ (α_ _ _ _).hom) ▷ (A₀ ≫ LT) ⊗≫
          (aYT ≫ Wa) ◁ (a•TR ◁ SL) ⊗≫
          𝟙 (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R) ≫ (E_ (T ⊗ R))) := by rw [srcNest_unit_pentRev]
    _ = 𝟙 ((E_ T) ⊗ₘ 𝟙 R) ⊗≫ t3 ⊗≫ (a•T ⊗ₘ 𝟙 R) ◁ (ηY ▷ (A₀ ≫ LT)) ⊗≫ pS ▷ (a•Y ≫ (A₀ ≫ LT)) ⊗≫
          (aYT ≫ Wa) ◁ (a•TR ◁ ((assocInvNat F (𝟙 T) (𝟙 R)).inv ▷ (lunit T ⊗ₘ 𝟙 R) ≫ (α_ _ _ _).hom ≫
            (tensorIdRight F T R).hom ▷ (assocInv (unitObj B) T R ≫ (lunit T ⊗ₘ 𝟙 R)) ≫
            (F ⊗ₘ 𝟙 (T ⊗ R)) ◁ (leftTwoUnitorAssocInv T R).hom)) ⊗≫
          𝟙 (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R) ≫ (E_ (T ⊗ R))) := by bicategory
    _ = 𝟙 ((E_ T) ⊗ₘ 𝟙 R) ⊗≫ t3 ⊗≫ (a•T ⊗ₘ 𝟙 R) ◁ (ηY ▷ (A₀ ≫ LT)) ⊗≫ pS ▷ (a•Y ≫ (A₀ ≫ LT)) ⊗≫
          (aYT ≫ Wa) ◁ (a•TR ◁ ((α_ _ _ _).hom ≫ a•Y ◁ sLR' ≫ (α_ _ _ _).inv ≫
            εY ▷ (F₁ ≫ lunit (T ⊗ R)) ≫ (λ_ _).hom)) ⊗≫
          𝟙 (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R) ≫ (E_ (T ⊗ R))) := by rw [sinkLetters_mate]
    _ = 𝟙 ((E_ T) ⊗ₘ 𝟙 R) ⊗≫ t3 ⊗≫ (a•T ⊗ₘ 𝟙 R) ◁ (ηY ▷ (A₀ ≫ LT)) ⊗≫
          ((pS ▷ a•Y) ▷ (A₀ ≫ LT) ≫ (((aYT ≫ Wa) ≫ a•TR) ≫ a•Y) ◁ sLR') ⊗≫
          (aYT ≫ Wa) ◁ (a•TR ◁ (εY ▷ (E'_ (T ⊗ R)))) ⊗≫
          𝟙 (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R) ≫ (E_ (T ⊗ R))) := by bicategory
    _ = 𝟙 ((E_ T) ⊗ₘ 𝟙 R) ⊗≫ t3 ⊗≫ (a•T ⊗ₘ 𝟙 R) ◁ (ηY ▷ (A₀ ≫ LT)) ⊗≫
          ((((a•T ⊗ₘ 𝟙 R) ≫ aY) ≫ a•Y) ◁ sLR' ≫ (pS ▷ a•Y) ▷ (aY ≫ (E'_ (T ⊗ R)))) ⊗≫
          (aYT ≫ Wa) ◁ (a•TR ◁ (εY ▷ (E'_ (T ⊗ R)))) ⊗≫
          𝟙 (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R) ≫ (E_ (T ⊗ R))) := by rw [← ex1]
    _ = 𝟙 ((E_ T) ⊗ₘ 𝟙 R) ⊗≫ t3 ⊗≫ (a•T ⊗ₘ 𝟙 R) ◁ (ηY ▷ (A₀ ≫ LT) ≫ (aY ≫ a•Y) ◁ sLR') ⊗≫
          (pS ▷ ((a•Y ≫ aY) ≫ (E'_ (T ⊗ R))) ≫ ((aYT ≫ Wa) ≫ a•TR) ◁ (εY ▷ (E'_ (T ⊗ R)))) ⊗≫
          𝟙 (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R) ≫ (E_ (T ⊗ R))) := by bicategory
    _ = 𝟙 ((E_ T) ⊗ₘ 𝟙 R) ⊗≫ t3 ⊗≫
          (a•T ⊗ₘ 𝟙 R) ◁ (𝟙 (((y₁ ⊗ y₂) ⊗ T) ⊗ R) ◁ sLR' ≫ ηY ▷ (aY ≫ (E'_ (T ⊗ R)))) ⊗≫
          (((a•T ⊗ₘ 𝟙 R) ≫ aY) ◁ (εY ▷ (E'_ (T ⊗ R))) ≫ pS ▷ (𝟙 _ ≫ (E'_ (T ⊗ R)))) ⊗≫
          𝟙 (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R) ≫ (E_ (T ⊗ R))) := by rw [← ex2, ← ex3]
    _ = 𝟙 ((E_ T) ⊗ₘ 𝟙 R) ⊗≫ t3 ⊗≫ (a•T ⊗ₘ 𝟙 R) ◁ sLR' ⊗≫
          (a•T ⊗ₘ 𝟙 R) ◁ ((ηY ▷ aY ≫ (α_ _ _ _).hom ≫ aY ◁ εY) ▷ (E'_ (T ⊗ R))) ⊗≫ pS ▷ (E'_ (T ⊗ R)) ⊗≫
          𝟙 (assoc y₁ (y₂ ⊗ T) R ≫ (𝟙 y₁ ⊗ₘ assoc y₂ T R) ≫ (E_ (T ⊗ R))) := by bicategory
    _ = _ := by rw [triY]; bicategory

end S1

end InvForward

end MonoidalBicategory

end Cattrace
