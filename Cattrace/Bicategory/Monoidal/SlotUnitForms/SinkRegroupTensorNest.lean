import Cattrace.Bicategory.Monoidal.SlotUnitForms.LowerOpenRegroup
import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageUnit2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.SlotUnitForms.HandStage
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickSlideHex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpSquares
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.TensoratorUnitCells
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkRegroupTensorCore

/-! # The sink block law, generic in the sink: the nest coherence and the left-side reductions (`SinkRegroupTensorNest`)

Node `lem_sink_regroup_tensor_nest` (G1 with worker D and G3's a547f, under G3's text protocol). `nestAssocInv_demate`
(the mate nest coherence `nestAssocInv` de-mated; worker D, ac03466, section `NestDemate`), `assocNat_assocInv_mid_demate`
(the naturality square of `a` at `(U_W, a•, U_R)` as the mate of the square at `(U_W, a, U_R)`; G3's a547f, section
`AssocNatMidMate`), and the two reductions of the left side of the sink block law, `sinkBlock_lhs_tensor_part` (the `⊗ U_R`
part) and `sinkBlock_lhs_whisker_part` (the `U_W ⊗ −` part; G1). Consumed by `SinkRegroupTensor`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

section Nest

section NestDemate

variable (W y₁ y₂ T R : B)

set_option hygiene false in
local notation "M" => (W ⊗ (y₁ ⊗ y₂))
set_option hygiene false in
local notation "n_" X => srcNestInv W y₁ y₂ X
set_option hygiene false in
local notation "Φ" => (assoc W (y₁ ⊗ (y₂ ⊗ T)) R ≫ (𝟙 W ⊗ₘ assoc y₁ (y₂ ⊗ T) R) ≫ (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ assoc y₂ T R)))

omit [MonoidalBicategory B] in
/-- Two whiskerings of an isomorphism and of its inverse cancel. -/
theorem a2_whiskerLeft₂_hom_inv {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (e : h ≅ h') :
    f ◁ g ◁ e.hom ≫ f ◁ g ◁ e.inv = 𝟙 (f ≫ g ≫ h) := by
  rw [← whiskerLeft_comp, whiskerLeft_hom_inv, whiskerLeft_id]

/-- `map₂ (λ ×ₘ 𝟙)` through the tensorator and the unit constraint (`tensorRightComp_inv_unit` inverted). -/
theorem a2_map₂_prod_id_leftUnitor_hom {Y Z : B} (s : Y ⟶ Z) (R : B) :
    (tensorFun B).map₂ ((λ_ s).hom ×ₘ 𝟙 (𝟙 R)) =
      (tensorRightComp (𝟙 Y) s R).inv ≫ ((tensorFun B).mapId (Y, R)).hom ▷ (s ⊗ₘ 𝟙 R) ≫ (λ_ (s ⊗ₘ 𝟙 R)).hom := by
  have h := tensorRightComp_inv_unit s R
  rw [Iso.comp_inv_eq] at h
  have e : (tensorFun B).map₂ ((λ_ s).hom ×ₘ 𝟙 (𝟙 R)) =
      ((tensorFun B).map₂Iso (Iso.prod (λ_ s) (Iso.refl (𝟙 R)) : ((𝟙 Y ≫ s) ×ₘ 𝟙 R) ≅ (s ×ₘ 𝟙 R))).hom := rfl
  rw [e, ← cancel_mono ((tensorFun B).map₂Iso (Iso.prod (λ_ s) (Iso.refl (𝟙 R)) :
    ((𝟙 Y ≫ s) ×ₘ 𝟙 R) ≅ (s ×ₘ 𝟙 R))).inv, Iso.hom_inv_id]
  simp only [PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, h, Category.assoc, Iso.hom_inv_id_assoc,
    hom_inv_whiskerRight_assoc, Iso.inv_hom_id]

/-- **The composite counit under `− ⊗ U_R`, through the tensorators**: `(compCounit₂ ε₁ ε₂) ⊗ U_R` after the two merges
is the whiskered counit of the inner pair (`whiskerRightEquivCounit ε₁ R`), the merge of the outer pair and `ε₂ ⊗ U_R`
(`map₂_prod_id_*` of JumpBundle; one interchange of the two tensorators). -/
theorem a2_compCounit₂_tensorRight {a b c : B} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b}
    (ε₁ : t₁ ≫ s₁ ≅ 𝟙 b) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 c) (R : B) :
    ((t₂ ≫ t₁) ⊗ₘ 𝟙 R) ◁ (tensorRightComp s₁ s₂ R).hom ≫ (tensorRightComp (t₂ ≫ t₁) (s₁ ≫ s₂) R).hom ≫
        (trWhisk (compCounit₂ ε₁ ε₂) R).hom ≫ ((tensorFun B).mapId (c, R)).hom =
      (tensorRightComp t₂ t₁ R).inv ▷ ((s₁ ⊗ₘ 𝟙 R) ≫ (s₂ ⊗ₘ 𝟙 R)) ≫ (α_ _ _ _).hom ≫
        (t₂ ⊗ₘ 𝟙 R) ◁ ((α_ _ _ _).inv ≫ (whiskerRightEquivCounit ε₁ R).hom ▷ (s₂ ⊗ₘ 𝟙 R) ≫ (λ_ _).hom) ≫
        (tensorRightComp t₂ s₂ R).hom ≫ (trWhisk ε₂ R).hom ≫ ((tensorFun B).mapId (c, R)).hom := by
  rw [show (trWhisk (compCounit₂ ε₁ ε₂) R).hom = (tensorFun B).map₂ ((compCounit₂ ε₁ ε₂).hom ×ₘ 𝟙 (𝟙 R)) from rfl]
  simp only [whiskerRightEquivCounit, compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  repeat rw [BraidedMonoidalBicategory.map₂_prod_id_comp]
  rw [BraidedMonoidalBicategory.map₂_prod_id_associator_hom, BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft]
  repeat rw [BraidedMonoidalBicategory.map₂_prod_id_comp]
  rw [BraidedMonoidalBicategory.map₂_prod_id_associator_inv, BraidedMonoidalBicategory.map₂_prod_id_whiskerRight,
    a2_map₂_prod_id_leftUnitor_hom,
    show (tensorFun B).map₂ (ε₁.hom ×ₘ 𝟙 (𝟙 R)) = (trWhisk ε₁ R).hom from rfl,
    show (tensorFun B).map₂ (ε₂.hom ×ₘ 𝟙 (𝟙 R)) = (trWhisk ε₂ R).hom from rfl]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc]
  calc _ = (((t₂ ≫ t₁) ⊗ₘ 𝟙 R) ◁ (tensorRightComp s₁ s₂ R).hom ≫ (tensorRightComp t₂ t₁ R).inv ▷ ((s₁ ≫ s₂) ⊗ₘ 𝟙 R)) ⊗≫
        (t₂ ⊗ₘ 𝟙 R) ◁ (t₁ ⊗ₘ 𝟙 R) ◁ (tensorRightComp s₁ s₂ R).inv ⊗≫ (t₂ ⊗ₘ 𝟙 R) ◁ (α_ (t₁ ⊗ₘ 𝟙 R) (s₁ ⊗ₘ 𝟙 R) (s₂ ⊗ₘ 𝟙 R)).inv ⊗≫
        (t₂ ⊗ₘ 𝟙 R) ◁ (tensorRightComp t₁ s₁ R).hom ▷ (s₂ ⊗ₘ 𝟙 R) ⊗≫ (t₂ ⊗ₘ 𝟙 R) ◁ (trWhisk ε₁ R).hom ▷ (s₂ ⊗ₘ 𝟙 R) ⊗≫
        (t₂ ⊗ₘ 𝟙 R) ◁ ((tensorFun B).mapId (b, R)).hom ▷ (s₂ ⊗ₘ 𝟙 R) ⊗≫ (t₂ ⊗ₘ 𝟙 R) ◁ (λ_ (s₂ ⊗ₘ 𝟙 R)).hom ⊗≫
        (tensorRightComp t₂ s₂ R).hom ⊗≫ (trWhisk ε₂ R).hom ⊗≫ ((tensorFun B).mapId (c, R)).hom := by
        bicategory
    _ = ((tensorRightComp t₂ t₁ R).inv ▷ ((s₁ ⊗ₘ 𝟙 R) ≫ (s₂ ⊗ₘ 𝟙 R)) ≫
          ((t₂ ⊗ₘ 𝟙 R) ≫ (t₁ ⊗ₘ 𝟙 R)) ◁ (tensorRightComp s₁ s₂ R).hom) ⊗≫
        (t₂ ⊗ₘ 𝟙 R) ◁ (t₁ ⊗ₘ 𝟙 R) ◁ (tensorRightComp s₁ s₂ R).inv ⊗≫ (t₂ ⊗ₘ 𝟙 R) ◁ (α_ (t₁ ⊗ₘ 𝟙 R) (s₁ ⊗ₘ 𝟙 R) (s₂ ⊗ₘ 𝟙 R)).inv ⊗≫
        (t₂ ⊗ₘ 𝟙 R) ◁ (tensorRightComp t₁ s₁ R).hom ▷ (s₂ ⊗ₘ 𝟙 R) ⊗≫ (t₂ ⊗ₘ 𝟙 R) ◁ (trWhisk ε₁ R).hom ▷ (s₂ ⊗ₘ 𝟙 R) ⊗≫
        (t₂ ⊗ₘ 𝟙 R) ◁ ((tensorFun B).mapId (b, R)).hom ▷ (s₂ ⊗ₘ 𝟙 R) ⊗≫ (t₂ ⊗ₘ 𝟙 R) ◁ (λ_ (s₂ ⊗ₘ 𝟙 R)).hom ⊗≫
        (tensorRightComp t₂ s₂ R).hom ⊗≫ (trWhisk ε₂ R).hom ⊗≫ ((tensorFun B).mapId (c, R)).hom := by
        rw [whisker_exchange]
    _ = (tensorRightComp t₂ t₁ R).inv ▷ ((s₁ ⊗ₘ 𝟙 R) ≫ (s₂ ⊗ₘ 𝟙 R)) ⊗≫
        ((t₂ ⊗ₘ 𝟙 R) ◁ (t₁ ⊗ₘ 𝟙 R) ◁ (tensorRightComp s₁ s₂ R).hom ≫
          (t₂ ⊗ₘ 𝟙 R) ◁ (t₁ ⊗ₘ 𝟙 R) ◁ (tensorRightComp s₁ s₂ R).inv) ⊗≫ (t₂ ⊗ₘ 𝟙 R) ◁ (α_ (t₁ ⊗ₘ 𝟙 R) (s₁ ⊗ₘ 𝟙 R) (s₂ ⊗ₘ 𝟙 R)).inv ⊗≫
        (t₂ ⊗ₘ 𝟙 R) ◁ (tensorRightComp t₁ s₁ R).hom ▷ (s₂ ⊗ₘ 𝟙 R) ⊗≫ (t₂ ⊗ₘ 𝟙 R) ◁ (trWhisk ε₁ R).hom ▷ (s₂ ⊗ₘ 𝟙 R) ⊗≫
        (t₂ ⊗ₘ 𝟙 R) ◁ ((tensorFun B).mapId (b, R)).hom ▷ (s₂ ⊗ₘ 𝟙 R) ⊗≫ (t₂ ⊗ₘ 𝟙 R) ◁ (λ_ (s₂ ⊗ₘ 𝟙 R)).hom ⊗≫
        (tensorRightComp t₂ s₂ R).hom ⊗≫ (trWhisk ε₂ R).hom ⊗≫ ((tensorFun B).mapId (c, R)).hom := by
        bicategory
    _ = (tensorRightComp t₂ t₁ R).inv ▷ ((s₁ ⊗ₘ 𝟙 R) ≫ (s₂ ⊗ₘ 𝟙 R)) ⊗≫
        𝟙 ((t₂ ⊗ₘ 𝟙 R) ≫ (t₁ ⊗ₘ 𝟙 R) ≫ (s₁ ⊗ₘ 𝟙 R) ≫ (s₂ ⊗ₘ 𝟙 R)) ⊗≫ (t₂ ⊗ₘ 𝟙 R) ◁ (α_ (t₁ ⊗ₘ 𝟙 R) (s₁ ⊗ₘ 𝟙 R) (s₂ ⊗ₘ 𝟙 R)).inv ⊗≫
        (t₂ ⊗ₘ 𝟙 R) ◁ (tensorRightComp t₁ s₁ R).hom ▷ (s₂ ⊗ₘ 𝟙 R) ⊗≫ (t₂ ⊗ₘ 𝟙 R) ◁ (trWhisk ε₁ R).hom ▷ (s₂ ⊗ₘ 𝟙 R) ⊗≫
        (t₂ ⊗ₘ 𝟙 R) ◁ ((tensorFun B).mapId (b, R)).hom ▷ (s₂ ⊗ₘ 𝟙 R) ⊗≫ (t₂ ⊗ₘ 𝟙 R) ◁ (λ_ (s₂ ⊗ₘ 𝟙 R)).hom ⊗≫
        (tensorRightComp t₂ s₂ R).hom ⊗≫ (trWhisk ε₂ R).hom ⊗≫ ((tensorFun B).mapId (c, R)).hom := by
        rw [a2_whiskerLeft₂_hom_inv]
    _ = _ := by bicategory

set_option hygiene false in
local notation "p_" => (𝟙 W ⊗ₘ assocInv y₁ y₂ T)
set_option hygiene false in
local notation "q_" => assocInv W (y₁ ⊗ y₂) T
set_option hygiene false in
local notation "q'" => assoc W (y₁ ⊗ y₂) T
set_option hygiene false in
local notation "p'" => (𝟙 W ⊗ₘ assoc y₁ y₂ T)
set_option hygiene false in
local notation "pt" => (𝟙 W ⊗ₘ assocInv y₁ y₂ (T ⊗ R))
set_option hygiene false in
local notation "qt" => assocInv W (y₁ ⊗ y₂) (T ⊗ R)
set_option hygiene false in
local notation "qt'" => assoc W (y₁ ⊗ y₂) (T ⊗ R)
set_option hygiene false in
local notation "pt'" => (𝟙 W ⊗ₘ assoc y₁ y₂ (T ⊗ R))
set_option hygiene false in
local notation "r_" => assoc W ((y₁ ⊗ y₂) ⊗ T) R
set_option hygiene false in
local notation "aM" => assoc M T R
set_option hygiene false in
local notation "aY" => (𝟙 W ⊗ₘ assoc (y₁ ⊗ y₂) T R)
set_option hygiene false in
local notation "aR" => (𝟙 W ⊗ₘ (assoc y₁ y₂ T ⊗ₘ 𝟙 R))
set_option hygiene false in
local notation "Φ₂₃" => ((𝟙 W ⊗ₘ assoc y₁ (y₂ ⊗ T) R) ≫ (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ assoc y₂ T R)))
set_option hygiene false in
local notation "pentW" => pentagonator W (y₁ ⊗ y₂) T R
set_option hygiene false in
local notation "ηW" => assocUnit W (y₁ ⊗ y₂) (T ⊗ R)
set_option hygiene false in
local notation "εW" => assocCounit W (y₁ ⊗ y₂) (T ⊗ R)
set_option hygiene false in
local notation "ηY" => whiskerLeftEquivUnit W (assocUnit y₁ y₂ (T ⊗ R))
set_option hygiene false in
local notation "wRC" => whiskerRightEquivCounit (assocCounit W (y₁ ⊗ y₂) T) R
set_option hygiene false in
local notation "aN" => assocNat (𝟙 W) (assoc y₁ y₂ T) (𝟙 R)
set_option hygiene false in
local notation "TP" => ((tensorLeftComp W (assoc (y₁ ⊗ y₂) T R) (assoc y₁ y₂ (T ⊗ R))).hom ≫
  (tlWhisk W (pentagonator y₁ y₂ T R)).inv ≫
  (tensorLeftComp₃ W (assoc y₁ y₂ T ⊗ₘ 𝟙 R) (assoc y₁ (y₂ ⊗ T) R) (𝟙 y₁ ⊗ₘ assoc y₂ T R)).inv)
set_option hygiene false in
local notation "tqp" => tensorRightComp (assoc W (y₁ ⊗ y₂) T) (𝟙 W ⊗ₘ assoc y₁ y₂ T) R
set_option hygiene false in
local notation "tN" => tensorRightComp (n_ T) (srcNest W y₁ y₂ T) R
set_option hygiene false in
local notation "tpq" => tensorRightComp (𝟙 W ⊗ₘ assocInv y₁ y₂ T) (assocInv W (y₁ ⊗ y₂) T) R
set_option hygiene false in
local notation "tpp" => tensorRightComp (𝟙 W ⊗ₘ assocInv y₁ y₂ T) (𝟙 W ⊗ₘ assoc y₁ y₂ T) R
set_option hygiene false in
local notation "mId" => (tensorFun B).mapId (W ⊗ (y₁ ⊗ (y₂ ⊗ T)), R)
set_option hygiene false in
local notation "εYw" => whiskerLeftEquivCounit W (assocCounit y₁ y₂ T)
set_option hygiene false in
local notation "nT" => ((n_ T) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "nR" => (n_ (T ⊗ R))

/-- **(A2) `nestAssocInv`, de-mated.** Write `p := U_W ⊗ a•_{y₁,y₂,T}`, `q := a•_{W,Y,T}` (so `n_T = p ⊙ q`),
`q' := a_{W,Y,T}`, `p' := U_W ⊗ a_{y₁,y₂,T}` (so `srcNest_T = q' ⊙ p'`), `Y := y₁ ⊗ y₂`, `r := a_{W,Y⊗T,R}`,
`p̃ := U_W ⊗ a•_{y₁,y₂,T⊗R}`, `q̃ := a•_{W,Y,T⊗R}`, `q̃' := a_{W,Y,T⊗R}`.

Left side: the pentagonator `pent_W : (q' ⊗ U_R) ⊙ r ⊙ (U_W ⊗ a_{Y,T,R}) ≅ a_{M,T,R} ⊙ q̃'` under `(n_T ⊗ U_R) ◁ −`,
then the frozen file's `nestAssocInv` body (`(n_T ⊗ U_R) ⊙ a_{M,T,R} ≅ Φ ⊙ n_{T⊗R}`) whiskered by `q̃'`, then the counit
`ε_{W,Y,T⊗R} : q̃ ⊙ q̃' ≅ U` under `Φ ⊙ p̃ ◁ −`.

Right side, the same 2-cell in forward form: the tensorator splitting `n_T ⊗ U_R` into `(p ⊗ U_R) ⊙ (q ⊗ U_R)`; the
whiskered counit `whiskerRightEquivCounit ε_{W,Y,T} R` killing `(q ⊗ U_R) ⊙ (q' ⊗ U_R)`; the whiskered unit
`whiskerLeftEquivUnit W η_{y₁,y₂,T⊗R}` inserting `(U_W ⊗ a_{y₁y₂,T⊗R}) ⊙ p̃` after `U_W ⊗ a_{Y,T,R}`; the tensorator
`tensorLeftComp`, `U_W ⊗ pent_{y₁,y₂,T,R}` backwards and `tensorLeftComp₃` backwards, turning
`(U_W ⊗ a_{Y,T,R}) ⊙ (U_W ⊗ a_{y₁y₂,T⊗R})` into `(U_W ⊗ (a_{y₁y₂T} ⊗ U_R)) ⊙ (U_W ⊗ a_{y₁,y₂T,R}) ⊙ (U_W ⊗ (U ⊗ a_{y₂,T,R}))`;
`a_{(U_W, a_{y₁y₂T}, U_R)}` backwards, turning `r ⊙ (U_W ⊗ (a_{y₁y₂T} ⊗ U_R))` into `(p' ⊗ U_R) ⊙ a_{W,y₁⊗(y₂⊗T),R}`; and the
tensorator with the whiskered counit `whiskerLeftEquivCounit W ε_{y₁,y₂,T}` (under `⊗ U_R`) and the unit constraint
killing `(p ⊗ U_R) ⊙ (p' ⊗ U_R)`.

Route: `srcNestCounit_eq` (the composite unit `compUnit₂ (assocUnit W Y (T⊗R)) (whiskerLeftEquivUnit W (assocUnit y₁ y₂ (T⊗R)))`),
`srcNestUnit` by definition (`compCounit₂ (assocCounit W Y T) (whiskerLeftEquivCounit W (assocCounit y₁ y₂ T))`, inverted),
unfold `compUnit₂`, `compCounit₂`, `bicategoricalIsoComp`; then (i) one `whisker_exchange` moving the whole middle of the body
(`nestAssoc` backwards, `tensorRightComp (n_T) (srcNest_T) R`, the composite counit under `⊗ U_R`, the unit constraint),
which lives on the strands left of `p̃`, past `p̃ ◁ (ε_{W,Y,T⊗R} ▷ −)`; (ii) one `whisker_exchange` moving the inner unit
`whiskerLeftEquivUnit W η_{y₁y₂,T⊗R}` past the same counit; (iii) the left triangle of `a_{W,Y,T⊗R}`
(`((assocEquiv B).app (W, y₁ ⊗ y₂, T ⊗ R)).adj.left_triangle_explicit : η ▷ a ≫ α ≫ a ◁ ε = λ ≫ ρ⁻¹`);
(iv) one `whisker_exchange` moving that inner unit past `pent_W` backwards, then `pent_W.hom ≫ pent_W.inv = 𝟙`;
(v) `trWhisk (compCounit₂ …) R` distributed over the tensorators (`BraidedMonoidalBicategory.map₂_prod_id_comp`,
`map₂_prod_id_whiskerLeft`, `map₂_prod_id_whiskerRight`, `map₂_prod_id_associator_*` from JumpBundle,
`tensorRightComp_natural_*` from TensoratorCellsNatural, `tensorRightComp_inv_unit*` from TensoratorUnitCells), the
four-factor tensorator coherence between `tensorRightComp (p ≫ q) (q' ≫ p') R` and the three two-factor ones;
`bicategory` between the rewrites (it handles `⊗≫`, α/λ/ρ and whisker functoriality, never exchanges). -/
theorem nestAssocInv_demate :
    ((n_ T) ⊗ₘ 𝟙 R) ◁ (pentagonator W (y₁ ⊗ y₂) T R).hom ≫ (α_ _ _ _).inv ≫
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
          ((n_ T) ⊗ₘ 𝟙 R) ≫ assoc M T R ≅ Φ ≫ (n_ (T ⊗ R))).hom ▷ assoc W (y₁ ⊗ y₂) (T ⊗ R) ≫
      (α_ _ _ _).hom ≫
      Φ ◁ ((α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ assocInv y₁ y₂ (T ⊗ R)) ◁ (assocCounit W (y₁ ⊗ y₂) (T ⊗ R)).hom ≫
        (ρ_ (𝟙 W ⊗ₘ assocInv y₁ y₂ (T ⊗ R))).hom) =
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
      𝟙 (Φ ≫ (𝟙 W ⊗ₘ assocInv y₁ y₂ (T ⊗ R))) := by
  rw [srcNestCounit_eq, Iso.symm_symm_eq]
  simp only [srcNestUnit, Iso.symm_symm_eq]
  dsimp only [compUnit₂, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso,
    BicategoricalCoherence.tensorRight'_iso, Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso]
  simp only [Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight, whiskerLeft_comp, comp_whiskerRight]
  have hT : (ηW).hom ▷ qt' ≫ (α_ qt' qt qt').hom ≫ qt' ◁ (εW).hom = (λ_ qt').hom ≫ (ρ_ qt').inv :=
    (Pseudofunctor.AdjEquiv.app (assocEquiv B) (W, y₁ ⊗ y₂, T ⊗ R)).adj.left_triangle_explicit
  calc _ = nT ◁ (pentW).hom ⊗≫ (nT ≫ aM) ◁ ((ηW).hom ▷ qt') ⊗≫ (nT ≫ aM ≫ qt') ◁ ((ηY).hom ▷ (qt ≫ qt')) ⊗≫
        ((nT ◁ ((pentW).inv ▷ pt') ⊗≫ nT ◁ (((q' ⊗ₘ 𝟙 R) ≫ r_) ◁ TP) ⊗≫ nT ◁ ((q' ⊗ₘ 𝟙 R) ◁ ((aN).inv ▷ Φ₂₃)) ⊗≫
            nT ◁ ((tqp).hom ▷ Φ) ⊗≫ (tN).hom ▷ Φ ⊗≫ (trWhisk (compCounit₂ (assocCounit W (y₁ ⊗ y₂) T) εYw) R).hom ▷ Φ ⊗≫
            (mId).hom ▷ Φ ⊗≫ 𝟙 Φ) ▷ (pt ≫ qt ≫ qt') ≫ Φ ◁ (pt ◁ (εW).hom)) ⊗≫ 𝟙 (Φ ≫ pt) := by
        bicategory
    _ = nT ◁ (pentW).hom ⊗≫ (nT ≫ aM) ◁ ((ηW).hom ▷ qt') ⊗≫ (nT ≫ aM ≫ qt') ◁ ((ηY).hom ▷ (qt ≫ qt')) ⊗≫
        ((nT ≫ (aM ≫ qt') ≫ pt') ◁ (pt ◁ (εW).hom) ≫ (nT ◁ ((pentW).inv ▷ pt') ⊗≫ nT ◁ (((q' ⊗ₘ 𝟙 R) ≫ r_) ◁ TP) ⊗≫ nT ◁ ((q' ⊗ₘ 𝟙 R) ◁ ((aN).inv ▷ Φ₂₃)) ⊗≫
            nT ◁ ((tqp).hom ▷ Φ) ⊗≫ (tN).hom ▷ Φ ⊗≫ (trWhisk (compCounit₂ (assocCounit W (y₁ ⊗ y₂) T) εYw) R).hom ▷ Φ ⊗≫
            (mId).hom ▷ Φ ⊗≫ 𝟙 Φ) ▷ (pt ≫ 𝟙 (W ⊗ ((y₁ ⊗ y₂) ⊗ (T ⊗ R))))) ⊗≫ 𝟙 (Φ ≫ pt) := by
        rw [← whisker_exchange]
    _ = nT ◁ (pentW).hom ⊗≫ (nT ≫ aM) ◁ ((ηW).hom ▷ qt') ⊗≫
        (nT ≫ aM ≫ qt') ◁ ((ηY).hom ▷ (qt ≫ qt') ≫ (pt' ≫ pt) ◁ (εW).hom) ⊗≫ (nT ◁ ((pentW).inv ▷ pt') ⊗≫ nT ◁ (((q' ⊗ₘ 𝟙 R) ≫ r_) ◁ TP) ⊗≫ nT ◁ ((q' ⊗ₘ 𝟙 R) ◁ ((aN).inv ▷ Φ₂₃)) ⊗≫
            nT ◁ ((tqp).hom ▷ Φ) ⊗≫ (tN).hom ▷ Φ ⊗≫ (trWhisk (compCounit₂ (assocCounit W (y₁ ⊗ y₂) T) εYw) R).hom ▷ Φ ⊗≫
            (mId).hom ▷ Φ ⊗≫ 𝟙 Φ) ▷ pt ⊗≫ 𝟙 (Φ ≫ pt) := by
        bicategory
    _ = nT ◁ (pentW).hom ⊗≫ (nT ≫ aM) ◁ ((ηW).hom ▷ qt') ⊗≫
        (nT ≫ aM ≫ qt') ◁ (𝟙 (W ⊗ ((y₁ ⊗ y₂) ⊗ (T ⊗ R))) ◁ (εW).hom ≫ (ηY).hom ▷ 𝟙 (W ⊗ ((y₁ ⊗ y₂) ⊗ (T ⊗ R)))) ⊗≫
        (nT ◁ ((pentW).inv ▷ pt') ⊗≫ nT ◁ (((q' ⊗ₘ 𝟙 R) ≫ r_) ◁ TP) ⊗≫ nT ◁ ((q' ⊗ₘ 𝟙 R) ◁ ((aN).inv ▷ Φ₂₃)) ⊗≫
            nT ◁ ((tqp).hom ▷ Φ) ⊗≫ (tN).hom ▷ Φ ⊗≫ (trWhisk (compCounit₂ (assocCounit W (y₁ ⊗ y₂) T) εYw) R).hom ▷ Φ ⊗≫
            (mId).hom ▷ Φ ⊗≫ 𝟙 Φ) ▷ pt ⊗≫ 𝟙 (Φ ≫ pt) := by
        rw [← whisker_exchange]
    _ = nT ◁ (pentW).hom ⊗≫ (nT ≫ aM) ◁ ((ηW).hom ▷ qt' ≫ (α_ qt' qt qt').hom ≫ qt' ◁ (εW).hom) ⊗≫
        (nT ≫ aM ≫ qt') ◁ (ηY).hom ⊗≫ (nT ◁ ((pentW).inv ▷ pt') ⊗≫ nT ◁ (((q' ⊗ₘ 𝟙 R) ≫ r_) ◁ TP) ⊗≫ nT ◁ ((q' ⊗ₘ 𝟙 R) ◁ ((aN).inv ▷ Φ₂₃)) ⊗≫
            nT ◁ ((tqp).hom ▷ Φ) ⊗≫ (tN).hom ▷ Φ ⊗≫ (trWhisk (compCounit₂ (assocCounit W (y₁ ⊗ y₂) T) εYw) R).hom ▷ Φ ⊗≫
            (mId).hom ▷ Φ ⊗≫ 𝟙 Φ) ▷ pt ⊗≫ 𝟙 (Φ ≫ pt) := by
        bicategory
    _ = nT ◁ (pentW).hom ⊗≫ (nT ≫ aM) ◁ ((λ_ qt').hom ≫ (ρ_ qt').inv) ⊗≫
        (nT ≫ aM ≫ qt') ◁ (ηY).hom ⊗≫ (nT ◁ ((pentW).inv ▷ pt') ⊗≫ nT ◁ (((q' ⊗ₘ 𝟙 R) ≫ r_) ◁ TP) ⊗≫ nT ◁ ((q' ⊗ₘ 𝟙 R) ◁ ((aN).inv ▷ Φ₂₃)) ⊗≫
            nT ◁ ((tqp).hom ▷ Φ) ⊗≫ (tN).hom ▷ Φ ⊗≫ (trWhisk (compCounit₂ (assocCounit W (y₁ ⊗ y₂) T) εYw) R).hom ▷ Φ ⊗≫
            (mId).hom ▷ Φ ⊗≫ 𝟙 Φ) ▷ pt ⊗≫ 𝟙 (Φ ≫ pt) := by
        rw [hT]
    _ = nT ◁ (pentW).hom ⊗≫ ((nT ≫ (aM ≫ qt')) ◁ (ηY).hom ≫ (nT ◁ (pentW).inv) ▷ (pt' ≫ pt)) ⊗≫
        nT ◁ (((q' ⊗ₘ 𝟙 R) ≫ r_) ◁ TP ▷ pt) ⊗≫ nT ◁ ((q' ⊗ₘ 𝟙 R) ◁ ((aN).inv ▷ (Φ₂₃ ≫ pt))) ⊗≫
        (nT ◁ (tqp).hom ≫ (tN).hom ≫ (trWhisk (compCounit₂ (assocCounit W (y₁ ⊗ y₂) T) εYw) R).hom ≫ (mId).hom) ▷ (Φ ≫ pt) ⊗≫
        𝟙 (Φ ≫ pt) := by
        bicategory
    _ = nT ◁ (pentW).hom ⊗≫ ((nT ◁ (pentW).inv) ▷ 𝟙 (W ⊗ ((y₁ ⊗ y₂) ⊗ (T ⊗ R))) ≫ (nT ≫ ((q' ⊗ₘ 𝟙 R) ≫ r_ ≫ aY)) ◁ (ηY).hom) ⊗≫
        nT ◁ (((q' ⊗ₘ 𝟙 R) ≫ r_) ◁ TP ▷ pt) ⊗≫ nT ◁ ((q' ⊗ₘ 𝟙 R) ◁ ((aN).inv ▷ (Φ₂₃ ≫ pt))) ⊗≫
        (nT ◁ (tqp).hom ≫ (tN).hom ≫ (trWhisk (compCounit₂ (assocCounit W (y₁ ⊗ y₂) T) εYw) R).hom ≫ (mId).hom) ▷ (Φ ≫ pt) ⊗≫
        𝟙 (Φ ≫ pt) := by
        rw [whisker_exchange]
    _ = (nT ◁ (pentW).hom ≫ nT ◁ (pentW).inv) ⊗≫ (nT ≫ ((q' ⊗ₘ 𝟙 R) ≫ r_ ≫ aY)) ◁ (ηY).hom ⊗≫
        nT ◁ (((q' ⊗ₘ 𝟙 R) ≫ r_) ◁ TP ▷ pt) ⊗≫ nT ◁ ((q' ⊗ₘ 𝟙 R) ◁ ((aN).inv ▷ (Φ₂₃ ≫ pt))) ⊗≫
        (nT ◁ (tqp).hom ≫ (tN).hom ≫ (trWhisk (compCounit₂ (assocCounit W (y₁ ⊗ y₂) T) εYw) R).hom ≫ (mId).hom) ▷ (Φ ≫ pt) ⊗≫
        𝟙 (Φ ≫ pt) := by
        bicategory
    _ = 𝟙 (nT ≫ ((q' ⊗ₘ 𝟙 R) ≫ r_ ≫ aY)) ⊗≫ (nT ≫ ((q' ⊗ₘ 𝟙 R) ≫ r_ ≫ aY)) ◁ (ηY).hom ⊗≫
        nT ◁ (((q' ⊗ₘ 𝟙 R) ≫ r_) ◁ TP ▷ pt) ⊗≫ nT ◁ ((q' ⊗ₘ 𝟙 R) ◁ ((aN).inv ▷ (Φ₂₃ ≫ pt))) ⊗≫
        (nT ◁ (tqp).hom ≫ (tN).hom ≫ (trWhisk (compCounit₂ (assocCounit W (y₁ ⊗ y₂) T) εYw) R).hom ≫ (mId).hom) ▷ (Φ ≫ pt) ⊗≫
        𝟙 (Φ ≫ pt) := by
        rw [whiskerLeft_hom_inv]
    _ = 𝟙 (nT ≫ ((q' ⊗ₘ 𝟙 R) ≫ r_ ≫ aY)) ⊗≫ (nT ≫ ((q' ⊗ₘ 𝟙 R) ≫ r_ ≫ aY)) ◁ (ηY).hom ⊗≫
        nT ◁ (((q' ⊗ₘ 𝟙 R) ≫ r_) ◁ TP ▷ pt) ⊗≫ nT ◁ ((q' ⊗ₘ 𝟙 R) ◁ ((aN).inv ▷ (Φ₂₃ ≫ pt))) ⊗≫
        ((tpq).inv ▷ ((q' ⊗ₘ 𝟙 R) ≫ (p' ⊗ₘ 𝟙 R)) ≫ (α_ _ _ _).hom ≫
          (p_ ⊗ₘ 𝟙 R) ◁ ((α_ _ _ _).inv ≫ (wRC).hom ▷ (p' ⊗ₘ 𝟙 R) ≫ (λ_ _).hom) ≫
          (tpp).hom ≫ (trWhisk εYw R).hom ≫ (mId).hom) ▷ (Φ ≫ pt) ⊗≫ 𝟙 (Φ ≫ pt) := by
        rw [a2_compCounit₂_tensorRight]
    _ = 𝟙 (nT ≫ ((q' ⊗ₘ 𝟙 R) ≫ r_ ≫ aY)) ⊗≫ ((nT ≫ (q' ⊗ₘ 𝟙 R)) ◁ ((r_ ≫ aY) ◁ (ηY).hom ⊗≫ r_ ◁ (TP ▷ pt) ⊗≫ (aN).inv ▷ (Φ₂₃ ≫ pt) ⊗≫ 𝟙 ((p' ⊗ₘ 𝟙 R) ≫ Φ ≫ pt)) ≫ ((tpq).inv ▷ (q' ⊗ₘ 𝟙 R) ≫ (α_ (p_ ⊗ₘ 𝟙 R) (q_ ⊗ₘ 𝟙 R) (q' ⊗ₘ 𝟙 R)).hom ≫ (p_ ⊗ₘ 𝟙 R) ◁ (wRC).hom ≫ (ρ_ (p_ ⊗ₘ 𝟙 R)).hom) ▷ ((p' ⊗ₘ 𝟙 R) ≫ Φ ≫ pt)) ⊗≫
        ((tpp).hom ≫ (trWhisk εYw R).hom ≫ (mId).hom) ▷ (Φ ≫ pt) ⊗≫ 𝟙 (Φ ≫ pt) := by
        bicategory
    _ = 𝟙 (nT ≫ ((q' ⊗ₘ 𝟙 R) ≫ r_ ≫ aY)) ⊗≫ (((tpq).inv ▷ (q' ⊗ₘ 𝟙 R) ≫ (α_ (p_ ⊗ₘ 𝟙 R) (q_ ⊗ₘ 𝟙 R) (q' ⊗ₘ 𝟙 R)).hom ≫ (p_ ⊗ₘ 𝟙 R) ◁ (wRC).hom ≫ (ρ_ (p_ ⊗ₘ 𝟙 R)).hom) ▷ ((r_ ≫ aY) ≫ 𝟙 (W ⊗ ((y₁ ⊗ y₂) ⊗ (T ⊗ R)))) ≫ (p_ ⊗ₘ 𝟙 R) ◁ ((r_ ≫ aY) ◁ (ηY).hom ⊗≫ r_ ◁ (TP ▷ pt) ⊗≫ (aN).inv ▷ (Φ₂₃ ≫ pt) ⊗≫ 𝟙 ((p' ⊗ₘ 𝟙 R) ≫ Φ ≫ pt))) ⊗≫
        ((tpp).hom ≫ (trWhisk εYw R).hom ≫ (mId).hom) ▷ (Φ ≫ pt) ⊗≫ 𝟙 (Φ ≫ pt) := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

end NestDemate

end Nest

section MidMate

section AssocNatMidMate

variable (W y₁ y₂ T R : B)

/-- The left collapse `U_W ⊗ (ε ⊗ U_R)` with its tensorators equals the second tensorator junk of `assocNat_split`
followed by the unit constraint `κ`. -/
theorem s2a_collapseL_eq :
    (tensorLeftComp W (assocInv y₁ y₂ T ⊗ₘ 𝟙 R) (assoc y₁ y₂ T ⊗ₘ 𝟙 R)).hom ≫
      (tlWhisk W (whiskerRightEquivCounit (assocCounit y₁ y₂ T) R)).hom ≫
      ((tensorFun B).mapId (W, (y₁ ⊗ (y₂ ⊗ T)) ⊗ R)).hom =
    (((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 W)).symm
          ((tensorFun B).map₂Iso (Iso.prod (assocCounit y₁ y₂ T).symm (λ_ (𝟙 R)).symm) ≪≫
            (tensorFun B).mapComp (assocInv y₁ y₂ T ×ₘ 𝟙 R) (assoc y₁ y₂ T ×ₘ 𝟙 R))) ≪≫
        (tensorFun B).mapComp (𝟙 W ×ₘ (assocInv y₁ y₂ T ⊗ₘ 𝟙 R)) (𝟙 W ×ₘ (assoc y₁ y₂ T ⊗ₘ 𝟙 R))).symm).hom ≫
      (tlWhisk W ((tensorFun B).mapId (y₁ ⊗ (y₂ ⊗ T), R)) ≪≫ (tensorFun B).mapId (W, (y₁ ⊗ (y₂ ⊗ T)) ⊗ R)).hom := by
  simp only [tensorLeftComp, tlWhisk, whiskerRightEquivCounit, tensorRightComp, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Category.assoc]
  rw [cancel_epi]
  conv_lhs => rw [← PrelaxFunctor.map₂_comp_assoc]
  conv_rhs => rw [← PrelaxFunctor.map₂_comp_assoc]
  rw [cancel_mono]
  congr 1
  apply Prod.ext
  · simp only [prod_comp, CategoryTheory.prod_Hom, Category.id_comp, Category.comp_id, prod_id,
      Category.assoc]
  · simp only [prod_comp, CategoryTheory.prod_Hom, Category.id_comp, Category.comp_id, prod_id,
      Category.assoc, Iso.cancel_iso_inv_left]
    conv_lhs => rw [← PrelaxFunctor.map₂_comp_assoc]
    rw [cancel_mono]
    congr 1
    apply Prod.ext <;> simp only [prod_comp, CategoryTheory.prod_Hom, Category.id_comp, Category.comp_id]

/-- The right collapse `(U_W ⊗ ε) ⊗ U_R` with its tensorators equals the inverse of the first tensorator junk of
`assocNat_split` followed by the unit constraint `ι`. -/
theorem s2a_collapseR_eq :
    (tensorRightComp (𝟙 W ⊗ₘ assocInv y₁ y₂ T) (𝟙 W ⊗ₘ assoc y₁ y₂ T) R).hom ≫
      (trWhisk (whiskerLeftEquivCounit W (assocCounit y₁ y₂ T)) R).hom ≫
      ((tensorFun B).mapId (W ⊗ (y₁ ⊗ (y₂ ⊗ T)), R)).hom =
    ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 W)).symm (assocCounit y₁ y₂ T).symm) ≪≫
          (tensorFun B).mapComp (𝟙 W ×ₘ assocInv y₁ y₂ T) (𝟙 W ×ₘ assoc y₁ y₂ T)) (λ_ (𝟙 R)).symm) ≪≫
        (tensorFun B).mapComp ((𝟙 W ⊗ₘ assocInv y₁ y₂ T) ×ₘ 𝟙 R) ((𝟙 W ⊗ₘ assoc y₁ y₂ T) ×ₘ 𝟙 R)).inv ≫
      (tensorIdLeft W (y₁ ⊗ (y₂ ⊗ T)) (𝟙 R) ≪≫ (tensorFun B).mapId (W ⊗ (y₁ ⊗ (y₂ ⊗ T)), R)).hom := by
  simp only [tensorRightComp, trWhisk, whiskerLeftEquivCounit, tensorLeftComp, tensorIdLeft, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Category.assoc]
  rw [cancel_epi]
  conv_lhs => rw [← PrelaxFunctor.map₂_comp_assoc]
  conv_rhs => rw [← PrelaxFunctor.map₂_comp_assoc]
  rw [cancel_mono]
  congr 1
  apply Prod.ext
  · simp only [prod_comp, CategoryTheory.prod_Hom, Category.id_comp, Category.comp_id,
      Category.assoc, Iso.cancel_iso_inv_left]
    conv_lhs => rw [← PrelaxFunctor.map₂_comp_assoc]
    rw [cancel_mono]
    congr 1
    apply Prod.ext <;> simp only [prod_comp, CategoryTheory.prod_Hom, Category.id_comp, Category.comp_id]
  · simp

/-- **(S2a)** Write `p := U_W ⊗ a•_{y₁,y₂,T}`, `p' := U_W ⊗ a_{y₁,y₂,T}`, `r := a_{W,(y₁⊗y₂)⊗T,R}`, `φ₁ := a_{W,y₁⊗(y₂⊗T),R}`,
`ε := assocCounit y₁ y₂ T : a• ⊙ a ≅ U`. Both sides are 2-cells `(p ⊗ U_R) ⊙ r ⊙ (U_W ⊗ (a ⊗ U_R)) ⟶ φ₁`.

Left: `a_{(U_W, a•, U_R)} : (p ⊗ U_R) ⊙ r ≅ φ₁ ⊙ (U_W ⊗ (a• ⊗ U_R))`, then under `φ₁ ◁ −` the collapse of
`(U_W ⊗ (a• ⊗ U_R)) ⊙ (U_W ⊗ (a ⊗ U_R))`: the tensorator `tensorLeftComp`, `U_W ⊗ (whiskerRightEquivCounit ε R)`
(i.e. `U_W ⊗ (tensorRightComp ⊙ (ε ⊗ U_R) ⊙ unit constraint)`), the unit constraint `mapId (W, (y₁ ⊗ (y₂ ⊗ T)) ⊗ R)`, `ρ`.

Right: under `(p ⊗ U_R) ◁ −` the square `a_{(U_W, a, U_R)}` backwards, `r ⊙ (U_W ⊗ (a ⊗ U_R)) ⟶ (p' ⊗ U_R) ⊙ φ₁`, then the
collapse of `(p ⊗ U_R) ⊙ (p' ⊗ U_R)`: the tensorator `tensorRightComp`, `(whiskerLeftEquivCounit W ε) ⊗ U_R`
(i.e. `(tensorLeftComp ⊙ (U_W ⊗ ε) ⊙ unit constraint) ⊗ U_R`), the unit constraint `mapId (W ⊗ (y₁ ⊗ (y₂ ⊗ T)), R)`, `λ`.

Route (the technique of the landed `assocNat_lunitInv_demate`, UnitMates.lean): the modification axiom of `a` at the
counit is `BraidedMonoidalBicategory.assocNat_split (λ_ (𝟙 W)).symm (assocCounit y₁ y₂ T).symm (λ_ (𝟙 R)).symm`
(HandStage), which writes `assocNat (𝟙 W) (𝟙 _) (𝟙 R)` as the `squarePaste` of `a_{(U_W, a•, U_R)}` and `a_{(U_W, a, U_R)}`
conjugated by `ε⁻¹`, `tensorFun`'s `mapComp`s and unitors; `assocNat_id_id_id W (y₁ ⊗ (y₂ ⊗ T)) R` (SlotRemovalSteps) gives
`assocNat (𝟙 W) (𝟙 _) (𝟙 R)` as a `unitSwapIso` of the unit constraints (`tensorIdLeft`, `tlWhisk W (mapId _)`, `mapId`);
`squarePaste_hom`, `unitSwapIso_hom`; unfold `whiskerLeftEquivCounit`, `whiskerRightEquivCounit`, `tlWhisk`, `trWhisk`,
`tensorLeftComp`, `tensorRightComp`, `tensorIdLeft` to `mapComp`/`mapId`/`map₂` atoms (`PrelaxFunctor.map₂Iso_hom`,
`Iso.prod_hom`), merge `map₂`s with `← PrelaxFunctor.map₂_comp` and `Prod.ext`, cancel `mapComp.hom ≫ mapComp.inv`;
`bicategory` between the rewrites (it handles `⊗≫`, α/λ/ρ and whisker functoriality, never `whisker_exchange`).
Equivalent landed input if preferred: `assocNat_natural (𝟙 (𝟙 W)) (assocCounit y₁ y₂ T).hom (𝟙 (𝟙 R))`
(SlotRemovalSteps) together with `assocNat_split` at the identity-free split `(λ_ (𝟙 W)).symm (Iso.refl _) (λ_ (𝟙 R)).symm`. -/
theorem assocNat_assocInv_mid_demate :
    (assocNat (𝟙 W) (assocInv y₁ y₂ T) (𝟙 R)).hom ▷ (𝟙 W ⊗ₘ (assoc y₁ y₂ T ⊗ₘ 𝟙 R)) ≫ (α_ _ _ _).hom ≫
      assoc W (y₁ ⊗ (y₂ ⊗ T)) R ◁
        ((tensorLeftComp W (assocInv y₁ y₂ T ⊗ₘ 𝟙 R) (assoc y₁ y₂ T ⊗ₘ 𝟙 R)).hom ≫
          (tlWhisk W (whiskerRightEquivCounit (assocCounit y₁ y₂ T) R)).hom ≫
          ((tensorFun B).mapId (W, (y₁ ⊗ (y₂ ⊗ T)) ⊗ R)).hom) ≫
      (ρ_ (assoc W (y₁ ⊗ (y₂ ⊗ T)) R)).hom =
    (α_ _ _ _).hom ≫ ((𝟙 W ⊗ₘ assocInv y₁ y₂ T) ⊗ₘ 𝟙 R) ◁ (assocNat (𝟙 W) (assoc y₁ y₂ T) (𝟙 R)).inv ≫
      (α_ _ _ _).inv ≫
      ((tensorRightComp (𝟙 W ⊗ₘ assocInv y₁ y₂ T) (𝟙 W ⊗ₘ assoc y₁ y₂ T) R).hom ≫
        (trWhisk (whiskerLeftEquivCounit W (assocCounit y₁ y₂ T)) R).hom ≫
        ((tensorFun B).mapId (W ⊗ (y₁ ⊗ (y₂ ⊗ T)), R)).hom) ▷ assoc W (y₁ ⊗ (y₂ ⊗ T)) R ≫
      (λ_ (assoc W (y₁ ⊗ (y₂ ⊗ T)) R)).hom := by
  have S := BraidedMonoidalBicategory.assocNat_split (λ_ (𝟙 W)).symm (assocCounit y₁ y₂ T).symm (λ_ (𝟙 R)).symm
  rw [assocNat_id_id_id] at S
  have S' := congrArg Iso.hom S
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, unitSwapIso_hom, squarePaste_hom,
    Category.assoc] at S'
  rw [s2a_collapseL_eq, s2a_collapseR_eq]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeft_comp, comp_whiskerRight,
    Category.assoc] at S' ⊢
  rw [← cancel_mono ((ρ_ (assoc W (y₁ ⊗ (y₂ ⊗ T)) R)).inv ≫
    assoc W (y₁ ⊗ (y₂ ⊗ T)) R ◁ ((tensorFun B).mapId (W, (y₁ ⊗ (y₂ ⊗ T)) ⊗ R)).inv ≫
    assoc W (y₁ ⊗ (y₂ ⊗ T)) R ◁ (tlWhisk W ((tensorFun B).mapId (y₁ ⊗ (y₂ ⊗ T), R))).inv)]
  simp only [Category.assoc]
  rw [S']
  simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc,
    inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv, Category.comp_id]

end AssocNatMidMate

end MidMate

section LhsTensorPart

section AL1
variable (W y₁ y₂ T R : B) (F : y₁ ⊗ y₂ ⟶ unitObj B)

set_option hygiene false in
local notation "E'_" X => ((F ⊗ₘ 𝟙 X) ≫ lunit X)
set_option hygiene false in
local notation "Q" => ((𝟙 W ⊗ₘ F) ≫ runit W)
set_option hygiene false in
local notation "n_" X => srcNestInv W y₁ y₂ X
set_option hygiene false in
local notation "p" => (𝟙 W ⊗ₘ assocInv y₁ y₂ T)
set_option hygiene false in
local notation "q" => assocInv W (y₁ ⊗ y₂) T
set_option hygiene false in
local notation "q'" => assoc W (y₁ ⊗ y₂) T
set_option hygiene false in
local notation "D" => (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T))
set_option hygiene false in
local notation "aW" => assoc W T R
set_option hygiene false in
local notation "B₀" => ((Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "sPT" => sinkPass W F T
set_option hygiene false in
local notation "εT" => (assocCounit W (y₁ ⊗ y₂) T).hom

set_option maxHeartbeats 4000000 in
/-- (A-L1) The `⊗ U_R` part of the left side of the generic sink block law: the tensorator, `sinkRegroupR` at `T`
backwards under `⊗ U_R`, and the first factor of `assocNat_mid_split`, in forward form (`sinkRegroupR_eq_sinkPass`,
the tensorators distributed, one interchange of the tensorator of `n_T ⊗ U_R` with `sinkPass⁻¹ ⊗ U_R`). -/
theorem sinkBlock_lhs_tensor_part :
    (tensorRightComp (n_ T) (Q ⊗ₘ 𝟙 T) R ≪≫ trWhisk (sinkRegroupR F W T).symm R).hom ▷ aW ≫
      (trWhisk (tensorLeftComp W (assocInv y₁ y₂ T) ((F ⊗ₘ 𝟙 T) ≫ lunit T)).symm R ≪≫
        (tensorRightComp (𝟙 W ⊗ₘ assocInv y₁ y₂ T) (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T)) R).symm).hom ▷ aW =
    𝟙 ((((n_ T) ⊗ₘ 𝟙 R) ≫ B₀) ≫ aW) ⊗≫ ((n_ T) ⊗ₘ 𝟙 R) ◁ ((trWhisk sPT R).inv ▷ aW) ⊗≫
      (tensorRightComp p q R).inv ▷ (((q' ≫ D) ⊗ₘ 𝟙 R) ≫ aW) ⊗≫
      (p ⊗ₘ 𝟙 R) ◁ ((q ⊗ₘ 𝟙 R) ◁ ((tensorRightComp q' D R).inv ▷ aW)) ⊗≫
      (p ⊗ₘ 𝟙 R) ◁ ((whiskerRightEquivCounit (assocCounit W (y₁ ⊗ y₂) T) R).hom ▷ ((D ⊗ₘ 𝟙 R) ≫ aW)) ⊗≫
      𝟙 (((p ⊗ₘ 𝟙 R) ≫ (D ⊗ₘ 𝟙 R)) ≫ aW) := by
  have ex := whisker_exchange (tensorRightComp p q R).inv ((trWhisk sPT R).inv ▷ aW)
  rw [sinkRegroupR_eq_sinkPass]
  calc _ = 𝟙 ((((n_ T) ⊗ₘ 𝟙 R) ≫ B₀) ≫ aW) ⊗≫
          ((tensorRightComp p q R).inv ▷ (B₀ ≫ aW) ≫ ((p ⊗ₘ 𝟙 R) ≫ (q ⊗ₘ 𝟙 R)) ◁ ((trWhisk sPT R).inv ▷ aW)) ⊗≫
          (p ⊗ₘ 𝟙 R) ◁ ((q ⊗ₘ 𝟙 R) ◁ ((tensorRightComp q' D R).inv ▷ aW)) ⊗≫
          (p ⊗ₘ 𝟙 R) ◁ ((whiskerRightEquivCounit (assocCounit W (y₁ ⊗ y₂) T) R).hom ▷ ((D ⊗ₘ 𝟙 R) ≫ aW)) ⊗≫
          𝟙 (((p ⊗ₘ 𝟙 R) ≫ (D ⊗ₘ 𝟙 R)) ≫ aW) := by
        dsimp only [srcNestInv]
        simp only [trWhisk, varSrcFirst, whiskerRightEquivCounit, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
          Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
          whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv]
        repeat (first
          | rw [BraidedMonoidalBicategory.map₂_prod_id_comp]
          | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft]
          | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerRight]
          | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_hom]
          | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_inv]
          | rw [a2_map₂_prod_id_leftUnitor_hom])
        simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
          hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc]
        rw [map₂_prod_id_hom_inv_whiskerRight_assoc, hom_inv_whiskerRight, Category.comp_id]
        bicategory
    _ = 𝟙 ((((n_ T) ⊗ₘ 𝟙 R) ≫ B₀) ≫ aW) ⊗≫
          (((p ≫ q) ⊗ₘ 𝟙 R) ◁ ((trWhisk sPT R).inv ▷ aW) ≫
            (tensorRightComp p q R).inv ▷ (((q' ≫ D) ⊗ₘ 𝟙 R) ≫ aW)) ⊗≫
          (p ⊗ₘ 𝟙 R) ◁ ((q ⊗ₘ 𝟙 R) ◁ ((tensorRightComp q' D R).inv ▷ aW)) ⊗≫
          (p ⊗ₘ 𝟙 R) ◁ ((whiskerRightEquivCounit (assocCounit W (y₁ ⊗ y₂) T) R).hom ▷ ((D ⊗ₘ 𝟙 R) ≫ aW)) ⊗≫
          𝟙 (((p ⊗ₘ 𝟙 R) ≫ (D ⊗ₘ 𝟙 R)) ≫ aW) := by rw [← ex]
    _ = _ := by
        dsimp only [srcNestInv]
        bicategory

end AL1

end LhsTensorPart

section LhsWhiskerPart

/-- `U_W ⊗ η` for a unit `η : 𝟙 ≅ s ≫ s'`: the unit constraint, the whiskered unit and the tensorator (the `mapId` form of
the `tensorIdIso`-stated lemma of JumpNaturality). -/
theorem map₂_id_prod_unit_hom_mapId (W : B) {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η.hom) =
      ((tensorFun B).mapId (W, Y)).hom ≫ (whiskerLeftEquivUnit W η).hom ≫ (tensorLeftComp W s s').hom := by
  simp [whiskerLeftEquivUnit]

/-- `U_W ⊗ λ_s`: the tensorator backwards, the unit constraint and `λ` (from `tensorLeftComp_inv_unit_left`; the `mapId`
form of the `tensorIdIso`-stated lemma of JumpNaturality). -/
theorem map₂_id_prod_leftUnitor_hom_mapId (W : B) {Y Z : B} (s : Y ⟶ Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (λ_ s).hom) =
      (tensorLeftComp W (𝟙 Y) s).inv ≫ ((tensorFun B).mapId (W, Y)).hom ▷ (𝟙 W ⊗ₘ s) ≫ (λ_ (𝟙 W ⊗ₘ s)).hom := by
  have h := tensorLeftComp_inv_unit_left W s
  rw [Iso.comp_inv_eq] at h
  have e : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (λ_ s).hom) =
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (λ_ s) : (𝟙 W ×ₘ (𝟙 Y ≫ s)) ≅ (𝟙 W ×ₘ s))).hom := rfl
  rw [e, ← cancel_mono ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (λ_ s) :
    (𝟙 W ×ₘ (𝟙 Y ≫ s)) ≅ (𝟙 W ×ₘ s))).inv, Iso.hom_inv_id]
  simp only [PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, h, Category.assoc, Iso.hom_inv_id_assoc,
    hom_inv_whiskerRight_assoc, Iso.inv_hom_id]

section AL2
variable (W y₁ y₂ T R : B) (F : y₁ ⊗ y₂ ⟶ unitObj B)

set_option hygiene false in
local notation "E_" X => (assocInv y₁ y₂ X ≫ (F ⊗ₘ 𝟙 X) ≫ lunit X)
set_option hygiene false in
local notation "E'_" X => ((F ⊗ₘ 𝟙 X) ≫ lunit X)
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
local notation "φ₂" => (𝟙 W ⊗ₘ assoc y₁ (y₂ ⊗ T) R)
set_option hygiene false in
local notation "φ₃" => (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ assoc y₂ T R))
set_option hygiene false in
local notation "D̃" => (𝟙 W ⊗ₘ ((F ⊗ₘ 𝟙 (T ⊗ R)) ≫ lunit (T ⊗ R)))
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
/-- (A-L2) The `U_W ⊗ −` part of the left side of the generic sink block law: `U_W ⊗ sinkRegroupInv` (in forward form,
`sinkRegroupInv_forward`) followed by the inverse tensorator `tensorLeftComp₃`, distributed over the tensorators
(`pentSq''_eq`, the `map₂_id_prod_*` lemmas, `map₂_id_prod_unit_hom_mapId`, `map₂_id_prod_leftUnitor_hom_mapId`). -/
theorem sinkBlock_lhs_whisker_part :
    (tlWhisk W (S1BLOCK)).hom ≫
      (tensorLeftComp₃ W (assoc y₁ (y₂ ⊗ T) R) (𝟙 y₁ ⊗ₘ assoc y₂ T R) (E_ (T ⊗ R))).inv =
    𝟙 (𝟙 W ⊗ₘ ((E_ T) ⊗ₘ 𝟙 R)) ⊗≫ (tlWhisk W (tensorRightComp a•T (E'_ T) R)).inv ⊗≫
      (tensorLeftComp W (a•T ⊗ₘ 𝟙 R) ((E'_ T) ⊗ₘ 𝟙 R)).inv ⊗≫
      (𝟙 W ⊗ₘ (a•T ⊗ₘ 𝟙 R)) ◁ ((tlWhisk W (sinkLettersReg F T R)).hom ≫ (tensorLeftComp W aY (E'_ (T ⊗ R))).inv) ⊗≫
      (𝟙 W ⊗ₘ (a•T ⊗ₘ 𝟙 R)) ◁ (Ku ▷ D̃) ⊗≫
      cR ▷ ((𝟙 W ⊗ₘ (sN ≫ a•TR)) ≫ D̃) ⊗≫
      (tensorLeftComp W sN a•TR).inv ▷ D̃ ⊗≫
      (𝟙 W ⊗ₘ sN) ◁ (tensorLeftComp W a•TR (E'_ (T ⊗ R))).hom ⊗≫
      (tensorLeftComp W (assoc y₁ (y₂ ⊗ T) R) (𝟙 y₁ ⊗ₘ assoc y₂ T R)).inv ▷ (𝟙 W ⊗ₘ (E_ (T ⊗ R))) ⊗≫
      𝟙 (φ₂ ≫ φ₃ ≫ (𝟙 W ⊗ₘ (E_ (T ⊗ R)))) := by
  rw [sinkRegroupInv_forward, pentSq''_eq]
  simp only [tlWhisk, tensorLeftComp₃, varSrcFirst, varTgtLast, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso]
  repeat (first
    | rw [BraidedMonoidalBicategory.map₂_id_prod_comp]
    | rw [BraidedMonoidalBicategory.map₂_id_prod_whiskerLeft]
    | rw [BraidedMonoidalBicategory.map₂_id_prod_whiskerRight]
    | rw [BraidedMonoidalBicategory.map₂_id_prod_associator_hom]
    | rw [BraidedMonoidalBicategory.map₂_id_prod_associator_inv]
    | rw [BraidedMonoidalBicategory.map₂_id_prod_rightUnitor_inv]
    | rw [map₂_id_prod_leftUnitor_hom_mapId]
    | rw [map₂_id_prod_unit_hom_mapId])
  simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id, Iso.inv_hom_id, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, hom_inv_whiskerRight,
    inv_hom_whiskerRight, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom,
    Category.comp_id, Category.id_comp]
  repeat rw [map₂_id_left_id]
  simp only [id_whiskerRight, Category.id_comp, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_hom_inv,
    Category.comp_id, Category.assoc]
  bicategory

end AL2

end LhsWhiskerPart

end MonoidalBicategory

end Cattrace
