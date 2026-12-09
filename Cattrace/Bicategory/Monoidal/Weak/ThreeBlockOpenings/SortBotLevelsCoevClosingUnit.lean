import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesLiftCubes
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevUnitTensorPent
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLoop
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates

/-!
# The unit letters of the core identity's `S`-closing brick (G1, step (E), piece B1): the `L•`-side loop and the slot conversion

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv; piece B1 `pext_closing` by G2 hand cb). Two bricks of
`SortBotLevelsCoevClosing`, in the exact forms `pext_closing` consumes, with the two cells they are about: `lunitInvTensorLift Y K V`
(`lunitInvTensor Y K` under `− ⊗ U_V`, the `L•`-part of `frontStep`) and `slotConvCarried Bx E` (the slot conversion `σ` at the carried
block: the three `LiftCell`s of `slotToCarriedGen` read backwards, i.e. `slotToCarriedGen⁻¹` before its `k8Gen`s).

* `pext_closing_letter_R`: the letter `R_Y` on the `L•` side — `k2Gen W R_Y` (the naturality of `L•` at `R_Y` in the slot) is
  `k9Gen L•_Y W` (the naturality of `R` at `L•_Y` in the slot), `lunitInvTensor Y I` lifted and `rightTwoUnitorAssocInv I Y` lifted.
  The unit loop of G3's `SlotUnitForms.UnitLoop` (weak-bound since the in-place set of 2026-11-15; cited by its original names), in the slot
  `(−) ⊗ U_W`. Proved by G1 hand EE (text protocol): the `_w` restatements of UnitLoop's
  mate kit (section `LetterRHelpers`) and the lift.
* `slotConvCarried_unit_eq`: the `a•`-forms of the three slot cells (`lunitPentCell` with the counit of `a`, `E` carried through
  `a•_{I,Y,−}` by `assocInvNat`/`tensorIdLeft`, `rightTwoUnitorAssocInv I Y`), lifted, compose to `σ` at `I` — they are the mates of
  `pentagonInvPair`, `k16Gen`, `rightTwoUnitor` along `a ⊣ a•`, and the units and counits of `a` cancel. TO BE PROVED (text protocol, G1).

Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section LunitLift

variable (Y K V : B)

/-- The `L•`-part of `frontStep`: `lunitInvTensor Y K` under `− ⊗ U_V`, its target split (`L•_Y ⊗ U_K) ⊗ U_V ≅ (L•_{Y⊗K} ⊗ U_V) ⊙ (a•_{I,Y,K} ⊗ U_V)`. -/
def lunitInvTensorLift :
    (lunitInv Y ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 V ≅ (lunitInv (Y ⊗ K) ⊗ₘ 𝟙 V) ≫ (assocInv (unitObj B) Y K ⊗ₘ 𝟙 V) :=
  (tensorFun B).map₂Iso (Iso.prod (lunitInvTensor Y K) (Iso.refl (𝟙 V))) ≪≫
    (tensorRightComp (lunitInv (Y ⊗ K)) (assocInv (unitObj B) Y K) V).symm

end LunitLift

section Sigma

variable (Bx : B) {Y A₁ A₂ W : B} (E : A₁ ⊗ A₂ ⟶ unitObj B)

/-- **The slot conversion `σ` at the carried block** (the three cells of `slotToCarriedGen` before its `k8Gen`s, read backwards): the closing
letters `a_{Bx⊗Y,A₁,A₂} ⊗ U`, `(U_{Bx⊗Y} ⊗ E) ⊗ U`, `R_{Bx⊗Y} ⊗ U` behind the two `a•`s, converted to the slot letters `(U_{Bx} ⊗ x) ⊗ U_W`
by the triangle (`rtuLiftCell⁻¹`), `k16LiftCell⁻¹` and the pentagonator (`pentLiftCell⁻¹`). -/
def slotConvCarried :
    (assocInv Bx (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv Bx Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc (Bx ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 (Bx ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit (Bx ⊗ Y) ⊗ₘ 𝟙 W) ≅ ((𝟙 Bx ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 Bx ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 Bx ⊗ₘ runit Y) ⊗ₘ 𝟙 W) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv Bx (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) (whiskerLeftIso ((assocInv Bx Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) (whiskerLeftIso (assoc (Bx ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) (whiskerLeftIso ((𝟙 (Bx ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) (rtuLiftCell Bx Y W).symm))) ≪⊗≫
    whiskerLeftIso (assocInv Bx (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) (whiskerLeftIso ((assocInv Bx Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) (whiskerLeftIso (assoc (Bx ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) (whiskerRightIso (k16LiftCell Bx Y E W).symm ((𝟙 Bx ⊗ₘ runit Y) ⊗ₘ 𝟙 W)))) ≪⊗≫
    whiskerRightIso (pentLiftCell Bx Y A₁ A₂ W).symm (((𝟙 Bx ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 Bx ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ≪⊗≫ Iso.refl _

/-- `σ⁻¹` written out: the pentagonator, `k16LiftCell` and the triangle, forwards. -/
theorem slotConvCarried_inv :
    (slotConvCarried Bx E).inv =
      𝟙 _ ⊗≫ (pentLiftCell Bx Y A₁ A₂ W).hom ▷ (((𝟙 Bx ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 Bx ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
        ((assocInv Bx (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv Bx Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc (Bx ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W)) ◁ ((k16LiftCell Bx Y E W).hom ▷ ((𝟙 Bx ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫
        ((assocInv Bx (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv Bx Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc (Bx ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 (Bx ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W)) ◁ (rtuLiftCell Bx Y W).hom ⊗≫ 𝟙 _ := by
  simp only [slotConvCarried, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv,
    Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

end Sigma



section LetterRHelpers

/-! ### Private helpers for `pext_closing_letter_R` (G1 hand EE, 2026-11-15): the `_w` restatements of UnitLoop's mate kit (UnitLoop weak-bound since 2026-11-15, cited by its original names; its `lunitInvTensor'_symm_eq`, `lunitInvTensor_eq`, `leftTwoUnitorAssocInv_eq` are cited directly), text patterns only -/

/-- The vertical mate along a composite counit `compCounit₂ ε₁ ε₂` of a square living on the second factor (`α ≪≫ s₁ ◁ n ≪≫ α⁻¹`): the
counit `ε₁` of the first factor cancels, then the vertical mate of `n` along `ε₂` (two interchanges). -/
private theorem vmate_compCounit₂_whiskerLeft_w {C : Type u} [Bicategory.{w, v} C] {a b c R S : C}
    {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b} (ε₁ : t₁ ≫ s₁ ≅ 𝟙 b) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 c)
    {y : S ⟶ R} {y' : R ⟶ S} (η : 𝟙 S ≅ y ≫ y') {s : c ⟶ R} {t : b ⟶ S} (n : s₂ ≫ s ≅ t ≫ y) :
    vmate (compCounit₂ ε₁ ε₂) η (α_ s₁ s₂ s ≪≫ whiskerLeftIso s₁ n ≪≫ (α_ s₁ t y).symm) =
      α_ t₂ t₁ (s₁ ≫ t) ≪≫ whiskerLeftIso t₂ ((α_ t₁ s₁ t).symm ≪≫ whiskerRightIso ε₁ t ≪≫ λ_ t) ≪≫ vmate ε₂ η n := by
  ext
  simp only [vmate_hom, compCounit₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ ((t₂ ≫ t₁) ≫ s₁ ≫ t) ◁ η.hom ⊗≫
          (t₂ ◁ ((t₁ ≫ s₁) ◁ n.inv ≫ ε₁.hom ▷ (s₂ ≫ s))) ▷ y' ⊗≫ (ε₂.hom ▷ s) ▷ y' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((t₂ ≫ t₁) ≫ s₁ ≫ t) ◁ η.hom ⊗≫
          (t₂ ◁ (ε₁.hom ▷ (t ≫ y) ≫ 𝟙 b ◁ n.inv)) ▷ y' ⊗≫ (ε₂.hom ▷ s) ▷ y' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (((t₂ ≫ t₁) ≫ s₁ ≫ t) ◁ η.hom ≫
          ((α_ t₂ t₁ (s₁ ≫ t)).hom ≫ t₂ ◁ ((α_ t₁ s₁ t).inv ≫ ε₁.hom ▷ t ≫ (λ_ t).hom)) ▷ (y ≫ y')) ⊗≫
          (t₂ ◁ n.inv) ▷ y' ⊗≫ (ε₂.hom ▷ s) ▷ y' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (((α_ t₂ t₁ (s₁ ≫ t)).hom ≫ t₂ ◁ ((α_ t₁ s₁ t).inv ≫ ε₁.hom ▷ t ≫ (λ_ t).hom)) ▷ 𝟙 S ≫
          (t₂ ≫ t) ◁ η.hom) ⊗≫ (t₂ ◁ n.inv) ▷ y' ⊗≫ (ε₂.hom ▷ s) ▷ y' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- `Swallowtail.lunitAssocInv` with its cells typed on the component 1-cells (UnitLoop's `lunitAssocInv_eq_comp`; `rfl`). -/
private theorem lunitAssocInv_eq_comp_w (X Y : B) :
    Swallowtail.lunitAssocInv X Y =
      whiskerRightIso (λ_ (lunit (X ⊗ Y))).symm (lunitInv X ⊗ₘ 𝟙 Y) ≪≫
        whiskerRightIso (whiskerRightIso (assocCounit (unitObj B) X Y).symm (lunit (X ⊗ Y))) (lunitInv X ⊗ₘ 𝟙 Y) ≪≫
        whiskerRightIso (α_ _ _ _) (lunitInv X ⊗ₘ 𝟙 Y) ≪≫
        whiskerRightIso (whiskerLeftIso (assocInv (unitObj B) X Y) (leftTwoUnitor X Y).symm) (lunitInv X ⊗ₘ 𝟙 Y) ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso (assocInv (unitObj B) X Y) (tensorRightComp (lunit X) (lunitInv X) Y) ≪≫
        whiskerLeftIso (assocInv (unitObj B) X Y)
          ((tensorFun B).map₂Iso (Iso.prod (lunitUnit X).symm (Iso.refl (𝟙 Y)))) ≪≫
        whiskerLeftIso (assocInv (unitObj B) X Y) ((tensorFun B).mapId (unitObj B ⊗ X, Y)) ≪≫
        ρ_ (assocInv (unitObj B) X Y) := rfl

/-- `Swallowtail.lunitAssocInv` as an iterated mate of `λ_{X,Y}`: along `a` (source first) and along `L_X ⊗ U_Y` (target last, with
the whiskered unit of `L_X`) (UnitLoop's `lunitAssocInv_eq`, over the weak class). -/
private theorem lunitAssocInv_eq_w (X Y : B) :
    Swallowtail.lunitAssocInv X Y =
      varTgtLast (whiskerRightEquivUnit (lunitUnit X) Y)
        (varSrcFirst (assocCounit (unitObj B) X Y) (leftTwoUnitor X Y).symm) := by
  rw [lunitAssocInv_eq_comp_w]
  ext
  simp only [varTgtLast, varSrcFirst, whiskerRightEquivUnit, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]

/-- The left triangle of the composite adjoint equivalence `a• ⊙ (L_Y ⊗ U_I) ⊣ (L•_Y ⊗ U_I) ⊙ a` with `compUnit₂`/`compCounit₂`
(the inverted right triangle of `a` and the whiskered left triangle of `L_Y`; UnitLoop's `assocInvLunitTensor_left_triangle`, weak). -/
private theorem assocInvLunitTensor_left_triangle_w (Y : B) :
    (compUnit₂ (assocCounit (unitObj B) Y (unitObj B)).symm
          (whiskerRightEquivUnit (lunitUnit Y) (unitObj B))).hom ▷
        (assocInv (unitObj B) Y (unitObj B) ≫ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
      (assocInv (unitObj B) Y (unitObj B) ≫ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ◁
        (compCounit₂ (assocUnit (unitObj B) Y (unitObj B)).symm
          (whiskerRightEquivCounit (lunitCounit Y) (unitObj B))).hom =
      (λ_ _).hom ≫ (ρ_ _).inv := by
  have tri₁ : (assocCounit (unitObj B) Y (unitObj B)).symm.hom ▷ assocInv (unitObj B) Y (unitObj B) ≫
      (α_ _ _ _).hom ≫ assocInv (unitObj B) Y (unitObj B) ◁ (assocUnit (unitObj B) Y (unitObj B)).symm.hom =
      (λ_ _).hom ≫ (ρ_ _).inv :=
    ((assocEquiv B).app (unitObj B, Y, unitObj B)).right_triangle_inv
  exact compUnit₂_left_triangle _ _ _ _ tri₁ (whiskerRightEquiv_left_triangle (lunitUnit Y) (lunitCounit Y)
    ((lunitEquiv B).app Y).adj.left_triangle_explicit (unitObj B))

/-- (P1, weak) The full reversal of `leftTwoUnitorAssocInv Y I` along `a• ⊙ (L_Y ⊗ U_I) ⊣ (L•_Y ⊗ U_I) ⊙ a` and `L_{Y⊗I}` is Stay's `λ` for
`L•` read from the other side (`lunitInvTensor'`): `fullMate_compCounit₂_eq_varTgtLast` with the composite left triangle and the right
triangle of `L_{Y⊗I}`, then the letters' definitions (UnitLoop's `fullMate_leftTwoUnitorAssocInv`, over the weak class). -/
private theorem fullMate_leftTwoUnitorAssocInv_w (Y : B) :
    fullMate (compCounit₂ (assocUnit (unitObj B) Y (unitObj B)).symm
          (whiskerRightEquivCounit (lunitCounit Y) (unitObj B)))
        (lunitUnit (Y ⊗ unitObj B)) (leftTwoUnitorAssocInv Y (unitObj B)) =
      (lunitInvTensor' Y (unitObj B)).symm := by
  have hTg : lunitInv (Y ⊗ unitObj B) ◁ (lunitUnit (Y ⊗ unitObj B)).hom ⊗≫
      (lunitCounit (Y ⊗ unitObj B)).hom ▷ lunitInv (Y ⊗ unitObj B) =
      (ρ_ (lunitInv (Y ⊗ unitObj B))).hom ≫ (λ_ (lunitInv (Y ⊗ unitObj B))).inv :=
    ((lunitEquiv B).app (Y ⊗ unitObj B)).right_triangle_hom
  rw [fullMate_compCounit₂_eq_varTgtLast (assocCounit (unitObj B) Y (unitObj B)).symm
      (assocUnit (unitObj B) Y (unitObj B)).symm (whiskerRightEquivUnit (lunitUnit Y) (unitObj B))
      (whiskerRightEquivCounit (lunitCounit Y) (unitObj B))
      (assocInvLunitTensor_left_triangle_w Y) (lunitUnit (Y ⊗ unitObj B))
      (lunitCounit (Y ⊗ unitObj B)) hTg,
    lunitInvTensor'_symm_eq, lunitInvTensor_eq, lunitAssocInv_eq_w, leftTwoUnitorAssocInv_eq, varTgtFirst_symm]

/-- **The unit loop with `R` for `R•`, at the `B`-level, in `hom` form** (the `a•`-form of SrcUnitCarry's `lunitInvNaturality_runit_eq` /
UnitLoop's `lunitInvNaturality_runitInv_eq`, over the weak class): the naturality of `L•` at `R_Y` is `(runitNat L•_Y)⁻¹`, Stay's `λ`
(`lunitInvTensor Y I`) on the first letter and `rightTwoUnitorAssocInv I Y` on the tail. From UnitLoop's `lunitInvNaturality_symm_eq_vmate`,
`lunitNat_runit_eq`, `runitNat_lunitInv_eq` by mates (`vmate_whiskerRightIso_trans` with `fullMate_leftTwoUnitorAssocInv_w`,
`vmate_trans_whiskerRightIso`, `vmate_compCounit₂_whiskerLeft_w`), the unit of `a` from the composite counit cancelled against the counit of
`a` in `lunitInvTensor'` by the right triangle of `a` (two interchanges). -/
private theorem lunitInvNaturality_runit_hom_w (Y : B) :
    (lunitInvNaturality (runit Y)).hom =
      (runitNat (lunitInv Y)).inv ≫ (lunitInvTensor Y (unitObj B)).hom ▷ runit (unitObj B ⊗ Y) ≫ (α_ _ _ _).hom ≫
        lunitInv (Y ⊗ unitObj B) ◁ (rightTwoUnitorAssocInv (unitObj B) Y).hom := by
  have hTL : (lunitUnit (Y ⊗ unitObj B)).hom ▷ lunit (Y ⊗ unitObj B) ⊗≫
      lunit (Y ⊗ unitObj B) ◁ (lunitCounit (Y ⊗ unitObj B)).hom =
      (λ_ (lunit (Y ⊗ unitObj B))).hom ≫ (ρ_ (lunit (Y ⊗ unitObj B))).inv :=
    ((lunitEquiv B).app (Y ⊗ unitObj B)).left_triangle_hom
  have hTa : assocInv (unitObj B) Y (unitObj B) ◁ (assocUnit (unitObj B) Y (unitObj B)).hom ⊗≫
      (assocCounit (unitObj B) Y (unitObj B)).hom ▷ assocInv (unitObj B) Y (unitObj B) =
      (ρ_ (assocInv (unitObj B) Y (unitObj B))).hom ≫ (λ_ (assocInv (unitObj B) Y (unitObj B))).inv :=
    ((assocEquiv B).app (unitObj B, Y, unitObj B)).right_triangle_hom
  -- `lunitNat_runit_eq` inverted, bracketed for the mate lemmas
  have hs : (lunitNat (runit Y)).symm =
      whiskerRightIso (leftTwoUnitorAssocInv Y (unitObj B)).symm (runit Y) ≪≫
        ((α_ _ _ _ ≪≫ whiskerLeftIso (assocInv (unitObj B) Y (unitObj B)) (runitNat (lunit Y)) ≪≫ (α_ _ _ _).symm) ≪≫
          whiskerRightIso (rightTwoUnitorAssocInv (unitObj B) Y) (lunit Y)) := by
    rw [lunitNat_runit_eq]
    ext
    simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, whiskerRightIso_inv, whiskerRightIso_hom,
      whiskerLeftIso_inv, whiskerLeftIso_hom, Category.assoc]
  have h := lunitInvNaturality_symm_eq_vmate (runit Y)
  rw [hs, vmate_whiskerRightIso_trans _ (compCounit₂ (assocUnit (unitObj B) Y (unitObj B)).symm
        (whiskerRightEquivCounit (lunitCounit Y) (unitObj B))) (lunitUnit (Y ⊗ unitObj B)) hTL,
    Iso.symm_symm_eq, fullMate_leftTwoUnitorAssocInv_w, Iso.symm_symm_eq, vmate_trans_whiskerRightIso,
    vmate_compCounit₂_whiskerLeft_w, ← runitNat_lunitInv_eq] at h
  rw [← Iso.symm_inv (lunitInvNaturality (runit Y)), h]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, lunitInvTensor', varTgtLast,
    Iso.symm_symm_eq, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  congr 1
  calc _ = 𝟙 _ ⊗≫ (lunitInv Y ⊗ₘ 𝟙 (unitObj B)) ◁ ((assocUnit (unitObj B) Y (unitObj B)).hom ▷ runit (unitObj B ⊗ Y)) ⊗≫
          ((lunitInv Y ⊗ₘ 𝟙 (unitObj B)) ◁ (assoc (unitObj B) Y (unitObj B) ◁ (rightTwoUnitorAssocInv (unitObj B) Y).hom) ≫
            (lunitInvTensor Y (unitObj B)).hom ▷ (assoc (unitObj B) Y (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Y))) ⊗≫
          lunitInv (Y ⊗ unitObj B) ◁ ((assocCounit (unitObj B) Y (unitObj B)).hom ▷ (𝟙 (unitObj B) ⊗ₘ runit Y)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (lunitInv Y ⊗ₘ 𝟙 (unitObj B)) ◁ ((assocUnit (unitObj B) Y (unitObj B)).hom ▷ runit (unitObj B ⊗ Y)) ⊗≫
          ((lunitInvTensor Y (unitObj B)).hom ▷ (assoc (unitObj B) Y (unitObj B) ≫ assocInv (unitObj B) Y (unitObj B) ≫ runit (unitObj B ⊗ Y)) ≫
            (lunitInv (Y ⊗ unitObj B) ≫ assocInv (unitObj B) Y (unitObj B)) ◁ (assoc (unitObj B) Y (unitObj B) ◁ (rightTwoUnitorAssocInv (unitObj B) Y).hom)) ⊗≫
          lunitInv (Y ⊗ unitObj B) ◁ ((assocCounit (unitObj B) Y (unitObj B)).hom ▷ (𝟙 (unitObj B) ⊗ₘ runit Y)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((lunitInv Y ⊗ₘ 𝟙 (unitObj B)) ◁ ((assocUnit (unitObj B) Y (unitObj B)).hom ▷ runit (unitObj B ⊗ Y)) ≫
            (lunitInvTensor Y (unitObj B)).hom ▷ ((assoc (unitObj B) Y (unitObj B) ≫ assocInv (unitObj B) Y (unitObj B)) ≫ runit (unitObj B ⊗ Y))) ⊗≫
          lunitInv (Y ⊗ unitObj B) ◁ ((assocInv (unitObj B) Y (unitObj B) ≫ assoc (unitObj B) Y (unitObj B)) ◁ (rightTwoUnitorAssocInv (unitObj B) Y).hom ≫
            (assocCounit (unitObj B) Y (unitObj B)).hom ▷ (𝟙 (unitObj B) ⊗ₘ runit Y)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((lunitInvTensor Y (unitObj B)).hom ▷ (𝟙 _ ≫ runit (unitObj B ⊗ Y)) ≫
            (lunitInv (Y ⊗ unitObj B) ≫ assocInv (unitObj B) Y (unitObj B)) ◁ ((assocUnit (unitObj B) Y (unitObj B)).hom ▷ runit (unitObj B ⊗ Y))) ⊗≫
          lunitInv (Y ⊗ unitObj B) ◁ ((assocCounit (unitObj B) Y (unitObj B)).hom ▷ (assocInv (unitObj B) Y (unitObj B) ≫ runit (unitObj B ⊗ Y)) ≫
            𝟙 _ ◁ (rightTwoUnitorAssocInv (unitObj B) Y).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, whisker_exchange]
    _ = 𝟙 _ ⊗≫ (lunitInvTensor Y (unitObj B)).hom ▷ runit (unitObj B ⊗ Y) ⊗≫
          lunitInv (Y ⊗ unitObj B) ◁ ((assocInv (unitObj B) Y (unitObj B) ◁ (assocUnit (unitObj B) Y (unitObj B)).hom ⊗≫
            (assocCounit (unitObj B) Y (unitObj B)).hom ▷ assocInv (unitObj B) Y (unitObj B)) ▷ runit (unitObj B ⊗ Y)) ⊗≫
          lunitInv (Y ⊗ unitObj B) ◁ (rightTwoUnitorAssocInv (unitObj B) Y).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hTa]; bicategory

end LetterRHelpers

section LetterR

variable {Y W : B}

/-- **The letter `R_Y` on the `L•` side** (the unit loop, G3's `SlotUnitForms.UnitLoop`, lifted into `(−) ⊗ U_W`): `k2Gen W R_Y` is `k9Gen L•_Y W`,
`lunitInvTensor Y I` lifted (`lunitInvTensorLift Y I W`), and `rightTwoUnitorAssocInv I Y` lifted
(`tensorRightComp ≫ ⊗.map₂ (ρ•_{I,Y} ×ₘ 𝟙)`, a cell `(a•_{I,Y,I} ⊗ U_W) ⊙ (R_{I⊗Y} ⊗ U_W) ⟶ (U_I ⊗ R_Y) ⊗ U_W`).

**Plan.** (1) The `B`-level fact, the `a•`-form of SrcUnitCarry's `lunitInvNaturality_runit_eq` over the weak class:
`(lunitInvNaturality (runit Y)).hom = (runitNat (lunitInv Y)).inv ≫ (lunitInvTensor Y I).hom ▷ runit (I ⊗ Y) ≫ (α_ _ _ _).hom ≫
lunitInv (Y ⊗ I) ◁ (rightTwoUnitorAssocInv I Y).hom` — from UnitLoop's four: `lunitInvNaturality_symm_eq_vmate (runit Y)` writes
`(L•-nat R_Y)⁻¹` as the vertical mate of `(lunitNat R_Y)⁻¹` along `lunitCounit (Y ⊗ I)`, `lunitUnit Y`; `lunitNat_runit_eq Y`
writes `(lunitNat R_Y)⁻¹` as `(leftTwoUnitorAssocInv Y I)⁻¹ ▷ R_Y ≫ α ≫ a• ◁ runitNat (lunit Y) ≫ α⁻¹ ≫ rightTwoUnitorAssocInv I Y ▷ L_Y`;
the mate of this pasting by the VerticalMate kit: `vmate_whiskerRightIso_trans` peels `leftTwoUnitorAssocInv⁻¹` into the full mate
`fullMate (compCounit₂ (assocUnit I Y I).symm (whiskerRightEquivCounit (lunitCounit Y) I)) (lunitUnit (Y ⊗ I))
(leftTwoUnitorAssocInv Y I) = (lunitInvTensor' Y I).symm` (the weak twin of UnitLoop's `fullMate_leftTwoUnitorAssocInv`, l. 795:
`fullMate_compCounit₂_eq_varTgtLast` with the composite left triangle `assocInvLunitTensor_left_triangle` (its twin, from
`compUnit₂_left_triangle`, `whiskerRightEquiv_left_triangle`, the triangles of `a` and `L_Y`) and the `rfl` readings `lunitInvTensor'_symm_eq`,
`lunitInvTensor_eq`, `lunitAssocInv_eq`, `leftTwoUnitorAssocInv_eq`), `vmate_trans_whiskerRightIso` peels `rightTwoUnitorAssocInv I Y`, the
vertical mate of `α ≪≫ a• ◁ n ≪≫ α⁻¹` along the composite counit is `a• ⊙ (L_Y ⊗ U_I)`'s counit of `a` cancelled against the vertical mate of `n`
along `whiskerRightEquivCounit (lunitCounit Y) I` (generic, `vmate_hom` + `bicategory`), which `runitNat_lunitInv_eq Y` identifies with
`runitNat (lunitInv Y)`. The `lunitInvTensor'`/`rightTwoUnitor` letters become the `a•`-forms by `varTgtLast`/`varTgtFirst` unfolded (one
`whisker_exchange`). The pattern is UnitLoop's `lunitInvNaturality_runitInv_eq` (l. 829) with `R` for `R•`.
(2) The lift: apply `fun θ => (tensorRightComp (runit Y) (lunitInv Y) W).hom ≫ ⊗.map₂ (θ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp _ _ W).inv` to (1);
`map₂_prod_comp_id`, `tensorRight_map₂_whiskerRight_weak`, `tensorRight_map₂_associator`, `tensorRight_map₂_whiskerLeft_weak`; the adjacent
`tensorRightComp` pairs cancel (`Iso.hom_inv_id_assoc`, `Iso.inv_hom_id_assoc`); `k2Gen`, `k9Gen` (`k9Gen_eq_lift`, `rightStrandLift_hom`) and
`lunitInvTensorLift` unfold to the same atoms; `bicategory`. (The pattern is `frontConv₂_hom_split` in `SortBotLevelsCoevClosing`.) -/
theorem pext_closing_letter_R :
    (k2Gen W (runit Y)).hom = 𝟙 _ ⊗≫ (k9Gen (lunitInv Y) W).hom ⊗≫ (lunitInvTensorLift Y (unitObj B) W).hom ▷ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv (Y ⊗ (unitObj B)) ⊗ₘ 𝟙 W) ◁ (((tensorRightComp (assocInv (unitObj B) Y (unitObj B)) (runit ((unitObj B) ⊗ Y)) W).hom ≫
      (tensorFun B).map₂ ((rightTwoUnitorAssocInv (unitObj B) Y).hom ×ₘ 𝟙 (𝟙 W))) : (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
  -- (2) the lift of the `B`-level loop `lunitInvNaturality_runit_hom_w` into the slot `(−) ⊗ U_W`: `k2Gen` unfolded, the loop inserted,
  -- distributed over the letters by `map₂_prod_comp_id`, `tensorRight_map₂_whiskerRight_weak`, `tensorRight_map₂_associator`,
  -- `tensorRight_map₂_whiskerLeft_weak`, the adjacent tensorators cancelled (the pattern of `frontConv₂_hom_split`)
  have hraw : (k2Gen W (runit Y)).hom =
      (tensorRightComp (runit Y) (lunitInv Y) W).hom ≫
        (tensorFun B).map₂ ((runitNat (lunitInv Y)).inv ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp (lunitInv Y ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B ⊗ Y)) W).inv ≫
        ((tensorFun B).map₂ ((lunitInvTensor Y (unitObj B)).hom ×ₘ 𝟙 (𝟙 W)) ≫
          (tensorRightComp (lunitInv (Y ⊗ unitObj B)) (assocInv (unitObj B) Y (unitObj B)) W).inv) ▷
            (runit (unitObj B ⊗ Y) ⊗ₘ 𝟙 W) ≫
        (α_ _ _ _).hom ≫
        (lunitInv (Y ⊗ unitObj B) ⊗ₘ 𝟙 W) ◁
          ((tensorRightComp (assocInv (unitObj B) Y (unitObj B)) (runit (unitObj B ⊗ Y)) W).hom ≫
            (tensorFun B).map₂ ((rightTwoUnitorAssocInv (unitObj B) Y).hom ×ₘ 𝟙 (𝟙 W))) := by
    have hk : (k2Gen W (runit Y)).hom =
        (tensorRightComp (runit Y) (lunitInv Y) W).hom ≫
          (tensorFun B).map₂ ((lunitInvNaturality (runit Y)).hom ×ₘ 𝟙 (𝟙 W)) ≫
          (tensorRightComp (lunitInv (Y ⊗ unitObj B)) (𝟙 (unitObj B) ⊗ₘ runit Y) W).inv := rfl
    rw [hk, lunitInvNaturality_runit_hom_w, map₂_prod_comp_id, map₂_prod_comp_id, map₂_prod_comp_id,
      tensorRight_map₂_whiskerRight_weak, tensorRight_map₂_associator, tensorRight_map₂_whiskerLeft_weak]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
  rw [hraw, k9Gen_eq_lift, rightStrandLift_hom]
  simp only [lunitInvTensorLift, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  bicategory

end LetterR

section SigmaUnit

variable {Y A₁ A₂ W : B} (E : A₁ ⊗ A₂ ⟶ unitObj B)


section EFGeneric

set_option linter.unusedSectionVars false

variable {C : Type u} [Bicategory.{w, v} C]

/-- The pentagon letter de-mated: `L` is `x₁ ◁ x₂ ◁ η` then `pc ▷ a'`, `pc` is `varSrcLast η' Θ`; whiskering by `a` and closing with
`ε`, then whiskering by `s` and closing with `ε'`, leaves `Θ` (two left triangles, two interchanges). -/
private theorem pent_cancel {A₀ A₁' B₁ B₂ B₃ : C}
    (x₁ : A₀ ⟶ A₁') (x₂ : A₁' ⟶ B₁) (a : B₁ ⟶ B₂) (a' : B₂ ⟶ B₁) (η : 𝟙 B₁ ≅ a ≫ a') (ε : a' ≫ a ≅ 𝟙 B₂)
    (tri : η.hom ▷ a ≫ (α_ a a' a).hom ≫ a ◁ ε.hom = (λ_ a).hom ≫ (ρ_ a).inv)
    (s : B₂ ⟶ B₃) (s' : B₃ ⟶ B₂) (η' : 𝟙 B₂ ≅ s ≫ s') (ε' : s' ≫ s ≅ 𝟙 B₃)
    (tri' : η'.hom ▷ s ≫ (α_ s s' s).hom ≫ s ◁ ε'.hom = (λ_ s).hom ≫ (ρ_ s).inv)
    (y : A₀ ⟶ B₃) (Θ : (x₁ ≫ x₂ ≫ a) ≫ s ⟶ y) (pc : x₁ ≫ x₂ ≫ a ⟶ y ≫ s')
    (hpc : pc = (ρ_ (x₁ ≫ x₂ ≫ a)).inv ≫ (x₁ ≫ x₂ ≫ a) ◁ η'.hom ≫ (α_ (x₁ ≫ x₂ ≫ a) s s').inv ≫ Θ ▷ s')
    (L : x₁ ≫ x₂ ⟶ y ≫ s' ≫ a')
    (hL : L = 𝟙 _ ⊗≫ x₁ ◁ (x₂ ◁ η.hom) ⊗≫ pc ▷ a' ⊗≫ 𝟙 _) :
    (𝟙 _ ⊗≫ L ▷ a ⊗≫ (y ≫ s') ◁ ε.hom ⊗≫ 𝟙 _ : x₁ ≫ x₂ ≫ a ⟶ y ≫ s') ▷ s ≫ (α_ y s' s).hom ≫
        y ◁ ε'.hom ≫ (ρ_ y).hom = Θ := by
  subst hL
  calc _ = (𝟙 _ ⊗≫ ((x₁ ≫ x₂) ◁ (η.hom ▷ a)) ▷ s ⊗≫ (pc ▷ (a' ≫ a) ≫ (y ≫ s') ◁ ε.hom) ▷ s ⊗≫
        ((α_ y s' s).hom ≫ y ◁ ε'.hom ≫ (ρ_ y).hom) : (x₁ ≫ x₂ ≫ a) ≫ s ⟶ y) := by
        bicategory
    _ = (𝟙 _ ⊗≫ ((x₁ ≫ x₂) ◁ (η.hom ▷ a)) ▷ s ⊗≫ ((x₁ ≫ x₂ ≫ a) ◁ ε.hom ≫ pc ▷ 𝟙 _) ▷ s ⊗≫
        ((α_ y s' s).hom ≫ y ◁ ε'.hom ≫ (ρ_ y).hom) : (x₁ ≫ x₂ ≫ a) ≫ s ⟶ y) := by
        rw [← whisker_exchange]
    _ = (𝟙 _ ⊗≫ ((x₁ ≫ x₂) ◁ (η.hom ▷ a ≫ (α_ a a' a).hom ≫ a ◁ ε.hom)) ▷ s ⊗≫ pc ▷ s ⊗≫
        ((α_ y s' s).hom ≫ y ◁ ε'.hom ≫ (ρ_ y).hom) : (x₁ ≫ x₂ ≫ a) ≫ s ⟶ y) := by
        bicategory
    _ = (𝟙 _ ⊗≫ ((x₁ ≫ x₂) ◁ ((λ_ a).hom ≫ (ρ_ a).inv)) ▷ s ⊗≫ pc ▷ s ⊗≫
        ((α_ y s' s).hom ≫ y ◁ ε'.hom ≫ (ρ_ y).hom) : (x₁ ≫ x₂ ≫ a) ≫ s ⟶ y) := by
        rw [tri]
    _ = (𝟙 _ ⊗≫ (x₁ ≫ x₂ ≫ a) ◁ (η'.hom ▷ s) ⊗≫ (Θ ▷ (s' ≫ s) ≫ y ◁ ε'.hom) ⊗≫ 𝟙 _ :
        (x₁ ≫ x₂ ≫ a) ≫ s ⟶ y) := by
        subst hpc
        bicategory
    _ = (𝟙 _ ⊗≫ (x₁ ≫ x₂ ≫ a) ◁ (η'.hom ▷ s) ⊗≫ (((x₁ ≫ x₂ ≫ a) ≫ s) ◁ ε'.hom ≫ Θ ▷ 𝟙 _) ⊗≫ 𝟙 _ :
        (x₁ ≫ x₂ ≫ a) ≫ s ⟶ y) := by
        rw [← whisker_exchange]
    _ = (𝟙 _ ⊗≫ (x₁ ≫ x₂ ≫ a) ◁ (η'.hom ▷ s ≫ (α_ s s' s).hom ≫ s ◁ ε'.hom) ⊗≫ Θ :
        (x₁ ≫ x₂ ≫ a) ≫ s ⟶ y) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (x₁ ≫ x₂ ≫ a) ◁ ((λ_ s).hom ≫ (ρ_ s).inv) ⊗≫ Θ : (x₁ ≫ x₂ ≫ a) ≫ s ⟶ y) := by
        rw [tri']
    _ = Θ := by
        bicategory

/-- The three slot letters compose to the three lifted cells: `ρ•` is `u' ◁ q` closed by `ε'`; `ν` closed by `ε'` is `s' ◁ k`
closed by `ε` (`H2`); `π` closed by `ε` is `p` (`H1`). -/
private theorem slot_cancel {A B₁ B₂ C₁ C₂ D : C}
    (x : A ⟶ B₁) (s : B₁ ⟶ B₂) (s' : B₂ ⟶ B₁) (ε : s' ≫ s ≅ 𝟙 B₂) (y : A ⟶ B₂)
    (e : B₁ ⟶ C₁) (m : B₂ ⟶ C₂) (u : C₁ ⟶ C₂) (u' : C₂ ⟶ C₁) (ε' : u' ≫ u ≅ 𝟙 C₂)
    (r : C₁ ⟶ D) (t : C₂ ⟶ D)
    (π : x ⟶ y ≫ s') (ν : s' ≫ e ⟶ m ≫ u') (p : x ≫ s ⟶ y) (k : e ≫ u ⟶ s ≫ m) (q : r ⟶ u ≫ t)
    (H1 : π ▷ s ≫ (α_ y s' s).hom ≫ y ◁ ε.hom ≫ (ρ_ y).hom = p)
    (H2 : ν ▷ u ≫ (α_ m u' u).hom ≫ m ◁ ε'.hom ≫ (ρ_ m).hom =
      (α_ s' e u).hom ≫ s' ◁ k ≫ (α_ s' s m).inv ≫ ε.hom ▷ m ≫ (λ_ m).hom) :
    (𝟙 _ ⊗≫ π ▷ (e ≫ r) ⊗≫ y ◁ (ν ▷ r) ⊗≫
        (y ≫ m) ◁ (u' ◁ q ≫ (α_ u' u t).inv ≫ ε'.hom ▷ t ≫ (λ_ t).hom) ⊗≫ 𝟙 _ :
      x ≫ e ≫ r ⟶ y ≫ m ≫ t) =
      𝟙 _ ⊗≫ (x ≫ e) ◁ q ⊗≫ x ◁ (k ▷ t) ⊗≫ p ▷ (m ≫ t) ⊗≫ 𝟙 _ := by
  calc _ = (𝟙 _ ⊗≫ π ▷ (e ≫ r) ⊗≫ y ◁ (ν ▷ r ≫ (m ≫ u') ◁ q) ⊗≫
        (y ≫ m) ◁ ((α_ u' u t).inv ≫ ε'.hom ▷ t ≫ (λ_ t).hom) ⊗≫ 𝟙 _ : x ≫ e ≫ r ⟶ y ≫ m ≫ t) := by
        bicategory
    _ = (𝟙 _ ⊗≫ π ▷ (e ≫ r) ⊗≫ y ◁ ((s' ≫ e) ◁ q ≫ ν ▷ (u ≫ t)) ⊗≫
        (y ≫ m) ◁ ((α_ u' u t).inv ≫ ε'.hom ▷ t ≫ (λ_ t).hom) ⊗≫ 𝟙 _ : x ≫ e ≫ r ⟶ y ≫ m ≫ t) := by
        rw [← whisker_exchange]
    _ = (𝟙 _ ⊗≫ (π ▷ (e ≫ r) ≫ (y ≫ s') ◁ (e ◁ q)) ⊗≫ y ◁ (ν ▷ (u ≫ t)) ⊗≫
        (y ≫ m) ◁ ((α_ u' u t).inv ≫ ε'.hom ▷ t ≫ (λ_ t).hom) ⊗≫ 𝟙 _ : x ≫ e ≫ r ⟶ y ≫ m ≫ t) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (x ◁ (e ◁ q) ≫ π ▷ (e ≫ u ≫ t)) ⊗≫ y ◁ (ν ▷ (u ≫ t)) ⊗≫
        (y ≫ m) ◁ ((α_ u' u t).inv ≫ ε'.hom ▷ t ≫ (λ_ t).hom) ⊗≫ 𝟙 _ : x ≫ e ≫ r ⟶ y ≫ m ≫ t) := by
        rw [← whisker_exchange]
    _ = (𝟙 _ ⊗≫ (x ≫ e) ◁ q ⊗≫ π ▷ ((e ≫ u) ≫ t) ⊗≫
        y ◁ ((ν ▷ u ≫ (α_ m u' u).hom ≫ m ◁ ε'.hom ≫ (ρ_ m).hom) ▷ t) ⊗≫ 𝟙 _ :
        x ≫ e ≫ r ⟶ y ≫ m ≫ t) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (x ≫ e) ◁ q ⊗≫ π ▷ ((e ≫ u) ≫ t) ⊗≫
        y ◁ (((α_ s' e u).hom ≫ s' ◁ k ≫ (α_ s' s m).inv ≫ ε.hom ▷ m ≫ (λ_ m).hom) ▷ t) ⊗≫ 𝟙 _ :
        x ≫ e ≫ r ⟶ y ≫ m ≫ t) := by
        rw [H2]
    _ = (𝟙 _ ⊗≫ (x ≫ e) ◁ q ⊗≫ (π ▷ ((e ≫ u) ≫ t) ≫ (y ≫ s') ◁ (k ▷ t)) ⊗≫
        (y ◁ (ε.hom ▷ (m ≫ t))) ⊗≫ 𝟙 _ : x ≫ e ≫ r ⟶ y ≫ m ≫ t) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (x ≫ e) ◁ q ⊗≫ (x ◁ (k ▷ t) ≫ π ▷ ((s ≫ m) ≫ t)) ⊗≫
        (y ◁ (ε.hom ▷ (m ≫ t))) ⊗≫ 𝟙 _ : x ≫ e ≫ r ⟶ y ≫ m ≫ t) := by
        rw [← whisker_exchange]
    _ = (𝟙 _ ⊗≫ (x ≫ e) ◁ q ⊗≫ x ◁ (k ▷ t) ⊗≫
        (π ▷ s ≫ (α_ y s' s).hom ≫ y ◁ ε.hom ≫ (ρ_ y).hom) ▷ (m ≫ t) ⊗≫ 𝟙 _ :
        x ≫ e ≫ r ⟶ y ≫ m ≫ t) := by
        bicategory
    _ = _ := by
        rw [H1]

end EFGeneric

/-! ### The proof of `slotConvCarried_unit_eq`: private helpers (G1 hand EF, text protocol).

Two generic pasting identities of a bicategory (`pent_cancel`, `slot_cancel`); the `B`-level readings of the three cells
(`pentagonCell` as `varSrcLast` of the pentagonator pasting, which is `pentagonInvPair⁻¹`; `lunitPentCell⁻¹`; the modification axiom of
`ε^a` at `(U_I, U_Y, E)`; `rightTwoUnitorAssocInv` as `varTgtFirst`); their transport into the slot `(−) ⊗ U_W` (`map₂_prod_comp_id`,
`tensorRight_map₂_whiskerLeft/Right_weak`, `tensorRight_map₂_associator(_inv)`, the unitor constraints of `tensorRight W`); then the slot
instance of `slot_cancel` against `slotConvCarried` unfolded. The local notations below are the statement's terms, verbatim
(`I = unitObj B`, `⟪x⟫ = x ⊗ₘ 𝟙 W`). -/

set_option quotPrecheck false

local notation "Iu" => (unitObj B)
local notation "a₂i" => (assocInv (unitObj B) (Y ⊗ A₁) A₂)
local notation "A₁i" => (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂)
local notation "a₄" => (assoc ((unitObj B) ⊗ Y) A₁ A₂)
local notation "a₄i" => (assocInv ((unitObj B) ⊗ Y) A₁ A₂)
local notation "eA" => (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂)
local notation "a₅" => (assoc (unitObj B) Y (A₁ ⊗ A₂))
local notation "a₅i" => (assocInv (unitObj B) Y (A₁ ⊗ A₂))
local notation "eE" => (𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E)
local notation "eI" => (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E))
local notation "aYI" => (assoc (unitObj B) Y (unitObj B))
local notation "aYIi" => (assocInv (unitObj B) Y (unitObj B))
local notation "rIY" => (runit ((unitObj B) ⊗ Y))
local notation "rY" => (𝟙 (unitObj B) ⊗ₘ runit Y)
local notation "ε₅" => (assocCounit (unitObj B) Y (A₁ ⊗ A₂))
local notation "η₅" => (assocUnit (unitObj B) Y (A₁ ⊗ A₂))
local notation "ε₄" => (assocCounit ((unitObj B) ⊗ Y) A₁ A₂)
local notation "η₄" => (assocUnit ((unitObj B) ⊗ Y) A₁ A₂)
local notation "εYI" => (assocCounit (unitObj B) Y (unitObj B))
local notation "pip" => (pentagonInvPair (unitObj B) Y A₁ A₂)
local notation "k16" => (k16Gen (unitObj B) Y E)
local notation "rtuB" => (rightTwoUnitor (unitObj B) Y)
local notation "lpc" => (lunitPentCell Y A₁ A₂)
local notation "⟪" x "⟫" => (x ⊗ₘ 𝟙 W)
/-- The statement's `π•`: `lunitPentCell⁻¹` with the counit of `a_{I⊗Y,A₁,A₂}`. -/
local notation "piB" => (𝟙 _ ⊗≫ (lunitPentCell Y A₁ A₂).inv ▷ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫
  ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ◁ (assocCounit ((unitObj B) ⊗ Y) A₁ A₂).hom ⊗≫ 𝟙 _ :
  assocInv (unitObj B) (Y ⊗ A₁) A₂ ≫ (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ≫ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⟶
    (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂))
/-- The statement's `ν•`: `E` carried through `a•_{I,Y,−}`. -/
local notation "nuB" => (assocInv (unitObj B) Y (A₁ ⊗ A₂) ◁ (tensorIdLeft (unitObj B) Y E).inv ≫
  (assocInvNat (𝟙 (unitObj B)) (𝟙 Y) E).inv)
/-- The statement's `π•W`, `ν•W`, `ρ•W`: the three cells lifted into the slot. -/
local notation "piW" => ((tensorRightComp₃ (assocInv (unitObj B) (Y ⊗ A₁) A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂)
    (assoc ((unitObj B) ⊗ Y) A₁ A₂) W).hom ≫
  (tensorFun B).map₂ ((𝟙 _ ⊗≫ (lunitPentCell Y A₁ A₂).inv ▷ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫
    ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ◁ (assocCounit ((unitObj B) ⊗ Y) A₁ A₂).hom ⊗≫ 𝟙 _ :
    assocInv (unitObj B) (Y ⊗ A₁) A₂ ≫ (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ≫ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⟶
      (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ×ₘ 𝟙 (𝟙 W)) ≫
  (tensorRightComp (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) (assocInv (unitObj B) Y (A₁ ⊗ A₂)) W).inv)
local notation "nuW" => ((tensorRightComp (assocInv (unitObj B) Y (A₁ ⊗ A₂)) (𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) W).hom ≫
  (tensorFun B).map₂ ((assocInv (unitObj B) Y (A₁ ⊗ A₂) ◁ (tensorIdLeft (unitObj B) Y E).inv ≫
    (assocInvNat (𝟙 (unitObj B)) (𝟙 Y) E).inv) ×ₘ 𝟙 (𝟙 W)) ≫
  (tensorRightComp (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) (assocInv (unitObj B) Y (unitObj B)) W).inv)
local notation "rhoW" => ((tensorRightComp (assocInv (unitObj B) Y (unitObj B)) (runit ((unitObj B) ⊗ Y)) W).hom ≫
  (tensorFun B).map₂ ((rightTwoUnitorAssocInv (unitObj B) Y).hom ×ₘ 𝟙 (𝟙 W)))
/-- The tensorators of `pentLiftCell`, as the prefix of the lift of `pentagonInvPair⁻¹`. -/
local notation "PRE" => ((assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ◁
    (((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ (tensorRightComp (assoc ((unitObj B) ⊗ Y) A₁ A₂) (assoc (unitObj B) Y (A₁ ⊗ A₂)) W).hom ≫
      (tensorRightComp (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) (assoc ((unitObj B) ⊗ Y) A₁ A₂ ≫ assoc (unitObj B) Y (A₁ ⊗ A₂)) W).hom) ≫
  (tensorRightComp (assocInv (unitObj B) (Y ⊗ A₁) A₂)
    ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ≫ assoc ((unitObj B) ⊗ Y) A₁ A₂ ≫ assoc (unitObj B) Y (A₁ ⊗ A₂)) W).hom)

set_option quotPrecheck true

section EFBLevel

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- `pentagonInvPair⁻¹` at `(I, Y, A₁, A₂)` letter by letter, nested as `Iso.trans_inv` nests it: the specialization of
`pentagonInvPair_inv_eq` (`Weak/ThreeBlockCells/PentVarPentagonInvPair`, not in this module's import closure); definitional. -/
private theorem pip_inv_eq :
    (pip).inv =
      (((a₂i ◁ (((((A₁i ◁ (pentagonator Iu Y A₁ A₂).inv ≫
            (α_ A₁i (assoc Iu Y A₁ ⊗ₘ 𝟙 A₂) (assoc Iu (Y ⊗ A₁) A₂ ≫ eA)).inv) ≫
            (tensorRightComp (assocInv Iu Y A₁) (assoc Iu Y A₁) A₂).hom ▷ (assoc Iu (Y ⊗ A₁) A₂ ≫ eA)) ≫
            (tensorFun B).map₂ ((assocCounit Iu Y A₁).hom ×ₘ 𝟙 (𝟙 A₂)) ▷ (assoc Iu (Y ⊗ A₁) A₂ ≫ eA)) ≫
            ((tensorFun B).mapId (Iu ⊗ (Y ⊗ A₁), A₂)).hom ▷ (assoc Iu (Y ⊗ A₁) A₂ ≫ eA)) ≫
            (λ_ (assoc Iu (Y ⊗ A₁) A₂ ≫ eA)).hom)) ≫
        (α_ a₂i (assoc Iu (Y ⊗ A₁) A₂) eA).inv) ≫
        (assocCounit Iu (Y ⊗ A₁) A₂).hom ▷ eA) ≫ (λ_ eA).hom := rfl

/-- `pentagonCell I Y A₁ A₂` read: `varSrcLast η₅` of the pentagonator pasting, which is `pentagonInvPair⁻¹` (the same atoms:
`π⁻¹`, the counit of `a_{I,Y,A₁}` under `A₂`, the counit of `a_{I,Y⊗A₁,A₂}`). -/
private theorem pentagonCell_hom_eq' :
    (pentagonCell Iu Y A₁ A₂).hom =
      (ρ_ (a₂i ≫ A₁i ≫ a₄)).inv ≫ (a₂i ≫ A₁i ≫ a₄) ◁ (η₅).hom ≫ (α_ (a₂i ≫ A₁i ≫ a₄) a₅ a₅i).inv ≫
        ((α_ a₂i (A₁i ≫ a₄) a₅).hom ≫ a₂i ◁ (α_ A₁i a₄ a₅).hom ≫ (pip).inv) ▷ a₅i := by
  rw [pip_inv_eq]
  simp only [pentagonCell, varSrcLast, whiskerRightEquivCounit, bicategoricalIsoComp, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `lunitPentCell⁻¹`: the unit of `a_{I⊗Y,A₁,A₂}` inserted, then `pentagonCell` whiskered by `a•_{I⊗Y,A₁,A₂}`. -/
private theorem lpc_inv_eq' :
    (lpc).inv = (𝟙 _ ⊗≫ a₂i ◁ (A₁i ◁ (η₄).hom) ⊗≫ (pentagonCell Iu Y A₁ A₂).hom ▷ a₄i ⊗≫ 𝟙 _ :
      a₂i ≫ A₁i ⟶ eA ≫ a₅i ≫ a₄i) := by
  simp only [lunitPentCell, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    Iso.symm_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- (H1, `B`-level) `π•` whiskered by `a_{I,Y,A₁⊗A₂}` and closed by its counit is `pentagonInvPair⁻¹` (re-bracketed). -/
private theorem piB_closed :
    piB ▷ a₅ ≫ (α_ eA a₅i a₅).hom ≫ eA ◁ (ε₅).hom ≫ (ρ_ eA).hom =
      (α_ a₂i (A₁i ≫ a₄) a₅).hom ≫ a₂i ◁ (α_ A₁i a₄ a₅).hom ≫ (pip).inv :=
  pent_cancel a₂i A₁i a₄ a₄i η₄ ε₄ (BraidedMonoidalBicategory.assoc_left_triangle _ _ _) a₅ a₅i η₅ ε₅ (BraidedMonoidalBicategory.assoc_left_triangle _ _ _) eA _ _
    pentagonCell_hom_eq' _ lpc_inv_eq'

/-- (H1, `B`-level, re-bracketed for the lift): `π•` closed by the counit of `a_{I,Y,A₁⊗A₂}` is `pentagonInvPair⁻¹`. -/
private theorem piB_closed' :
    a₂i ◁ (α_ A₁i a₄ a₅).inv ≫ (α_ a₂i (A₁i ≫ a₄) a₅).inv ≫ piB ▷ a₅ ≫ (α_ eA a₅i a₅).hom ≫ eA ◁ (ε₅).hom ≫ (ρ_ eA).hom =
      (pip).inv := by
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    piB_closed]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]

/-- (H2, `B`-level) `ν•` whiskered by `a_{I,Y,I}` and closed by its counit is `k16Gen⁻¹` under `a•_{I,Y,A₁⊗A₂}` closed by the
counit of `a_{I,Y,A₁⊗A₂}`: the modification axiom of `ε^a` at `(U_I, U_Y, E)` (`assocCounit_isModif`). -/
private theorem nuB_closed :
    nuB ▷ aYI ≫ (α_ eI aYIi aYI).hom ≫ eI ◁ (εYI).hom ≫ (ρ_ eI).hom =
      (α_ a₅i eE aYI).hom ≫ a₅i ◁ (k16).inv ≫ (α_ a₅i a₅ eI).inv ≫ (ε₅).hom ▷ eI ≫ (λ_ eI).hom := by
  have h := (assocCounit_isModif (𝟙 (unitObj B)) (𝟙 Y) E).eq
  rw [idNat_hom, compNat_hom] at h
  have h' : eI ◁ (εYI).hom ≫ (ρ_ eI).hom =
      (α_ _ _ _).inv ≫ (assocInvNat (𝟙 (unitObj B)) (𝟙 Y) E).hom ▷ aYI ≫ (α_ _ _ _).hom ≫
        a₅i ◁ (assocNat (𝟙 (unitObj B)) (𝟙 Y) E).hom ≫ (α_ _ _ _).inv ≫ (ε₅).hom ▷ eI ≫ (λ_ eI).hom := by
    rw [← cancel_mono (λ_ eI).inv]
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  rw [h']
  simp only [k16Gen, Iso.trans_inv, whiskerRightIso_inv, Iso.symm_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]
  bicategory

/-- `rightTwoUnitorAssocInv I Y` is `varTgtFirst` of Stay's `ρ_{I,Y}` along the counit of `a_{I,Y,I}`, written out. -/
private theorem rhoB_eq :
    (rightTwoUnitorAssocInv (unitObj B) Y).hom =
      aYIi ◁ (rtuB).hom ≫ (α_ aYIi aYI rY).inv ≫ (εYI).hom ▷ rY ≫ (λ_ rY).hom := by
  simp only [rightTwoUnitorAssocInv, varTgtFirst, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
    Category.assoc]

end EFBLevel

section EFSlot

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- `⊗.map₂ (ρ_f, 𝟙)` in the slot `(−) ⊗ U_W`: the unitor constraint `map₂_right_unitor` of the pseudofunctor `tensorRight W`
(`tensorRight_mapComp_eq`, `tensorRight_mapId`). -/
private theorem map₂_runitor_W {P Q : B} (f : P ⟶ Q) :
    (tensorFun B).map₂ ((ρ_ f).hom ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp f (𝟙 Q) W).inv ≫ (f ⊗ₘ 𝟙 W) ◁ ((tensorFun B).mapId (Q, W)).hom ≫ (ρ_ (f ⊗ₘ 𝟙 W)).hom := by
  have h := (tensorRight W).map₂_right_unitor f
  simp only [tensorRight_map₂, tensorRight_mapComp_eq, tensorRight_mapId, tensorRight_map, Iso.symm_hom] at h
  exact h

/-- `⊗.map₂ (λ_f, 𝟙)` in the slot `(−) ⊗ U_W`: `map₂_left_unitor` of `tensorRight W`. -/
private theorem map₂_lunitor_W {P Q : B} (f : P ⟶ Q) :
    (tensorFun B).map₂ ((λ_ f).hom ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp (𝟙 P) f W).inv ≫ ((tensorFun B).mapId (P, W)).hom ▷ (f ⊗ₘ 𝟙 W) ≫ (λ_ (f ⊗ₘ 𝟙 W)).hom := by
  have h := (tensorRight W).map₂_left_unitor f
  simp only [tensorRight_map₂, tensorRight_mapComp_eq, tensorRight_mapId, tensorRight_map, Iso.symm_hom] at h
  exact h

/-- (S1) `ρ•W` is `rtuLiftCell⁻¹` under `a•_{I,Y,I} ⊗ U_W`, closed by the slot counit of `a_{I,Y,I}`: the lift of `rhoB_eq`. -/
private theorem rhoW_eq :
    rhoW = ⟪aYIi⟫ ◁ (rtuLiftCell Iu Y W).inv ≫ (α_ ⟪aYIi⟫ ⟪aYI⟫ ⟪rY⟫).inv ≫
      (whiskerRightEquivCounit εYI W).hom ▷ ⟪rY⟫ ≫ (λ_ ⟪rY⟫).hom := by
  rw [rhoB_eq, map₂_prod_comp_id, map₂_prod_comp_id, map₂_prod_comp_id, tensorRight_map₂_whiskerLeft_weak,
    tensorRight_map₂_associator_inv, tensorRight_map₂_whiskerRight_weak, map₂_lunitor_W]
  simp only [whiskerRightEquivCounit, rtuLiftCell, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp,
    whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom, whiskerLeft_id,
    Category.id_comp]
  bicategory

/-- (H1, slot) `π•W` whiskered by `a_{I,Y,A₁⊗A₂} ⊗ U_W` and closed by its slot counit is `pentLiftCell⁻¹` (re-bracketed): the lift of
`piB_closed'` through the tensorators of `pentLiftCell`. -/
private theorem piW_closed :
    piW ▷ ⟪a₅⟫ ≫ (α_ ⟪eA⟫ ⟪a₅i⟫ ⟪a₅⟫).hom ≫ ⟪eA⟫ ◁ (whiskerRightEquivCounit ε₅ W).hom ≫ (ρ_ ⟪eA⟫).hom =
      (α_ ⟪a₂i⟫ (⟪A₁i⟫ ≫ ⟪a₄⟫) ⟪a₅⟫).hom ≫ ⟪a₂i⟫ ◁ (α_ ⟪A₁i⟫ ⟪a₄⟫ ⟪a₅⟫).hom ≫ (pentLiftCell Iu Y A₁ A₂ W).inv := by
  calc _ = (α_ ⟪a₂i⟫ (⟪A₁i⟫ ≫ ⟪a₄⟫) ⟪a₅⟫).hom ≫ ⟪a₂i⟫ ◁ (α_ ⟪A₁i⟫ ⟪a₄⟫ ⟪a₅⟫).hom ≫ PRE ≫
        (tensorFun B).map₂ ((a₂i ◁ (α_ A₁i a₄ a₅).inv ≫ (α_ a₂i (A₁i ≫ a₄) a₅).inv ≫ piB ▷ a₅ ≫ (α_ eA a₅i a₅).hom ≫
          eA ◁ (ε₅).hom ≫ (ρ_ eA).hom) ×ₘ 𝟙 (𝟙 W)) := by
        conv_rhs => rw [map₂_prod_comp_id, map₂_prod_comp_id, map₂_prod_comp_id, map₂_prod_comp_id, map₂_prod_comp_id,
          tensorRight_map₂_whiskerLeft_weak, tensorRight_map₂_whiskerLeft_weak, tensorRight_map₂_associator_inv,
          tensorRight_map₂_associator_inv, tensorRight_map₂_associator, tensorRight_map₂_whiskerRight_weak, map₂_runitor_W]
        simp only [tensorRightComp₃, whiskerRightEquivCounit, Iso.trans_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
          Iso.prod_hom, Iso.refl_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
          ← whiskerLeft_comp, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom,
          Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp, Category.comp_id]
        bicategory
    _ = (α_ ⟪a₂i⟫ (⟪A₁i⟫ ≫ ⟪a₄⟫) ⟪a₅⟫).hom ≫ ⟪a₂i⟫ ◁ (α_ ⟪A₁i⟫ ⟪a₄⟫ ⟪a₅⟫).hom ≫ PRE ≫
        (tensorFun B).map₂ ((pip).inv ×ₘ 𝟙 (𝟙 W)) := by
        rw [piB_closed']
    _ = _ := by
        simp only [pentLiftCell, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
          Iso.refl_inv, Category.assoc]

/-- (H2, slot) `ν•W` whiskered by `a_{I,Y,I} ⊗ U_W` and closed by its slot counit is `k16LiftCell⁻¹` under `a•_{I,Y,A₁⊗A₂} ⊗ U_W`
closed by the slot counit of `a_{I,Y,A₁⊗A₂}`: the lift of `nuB_closed`. -/
private theorem nuW_closed :
    nuW ▷ ⟪aYI⟫ ≫ (α_ ⟪eI⟫ ⟪aYIi⟫ ⟪aYI⟫).hom ≫ ⟪eI⟫ ◁ (whiskerRightEquivCounit εYI W).hom ≫ (ρ_ ⟪eI⟫).hom =
      (α_ ⟪a₅i⟫ ⟪eE⟫ ⟪aYI⟫).hom ≫ ⟪a₅i⟫ ◁ (k16LiftCell Iu Y E W).inv ≫ (α_ ⟪a₅i⟫ ⟪a₅⟫ ⟪eI⟫).inv ≫
        (whiskerRightEquivCounit ε₅ W).hom ▷ ⟪eI⟫ ≫ (λ_ ⟪eI⟫).hom := by
  calc _ = (tensorRightComp a₅i eE W).hom ▷ ⟪aYI⟫ ≫ (tensorRightComp (a₅i ≫ eE) aYI W).hom ≫
        (tensorFun B).map₂ ((nuB ▷ aYI ≫ (α_ eI aYIi aYI).hom ≫ eI ◁ (εYI).hom ≫ (ρ_ eI).hom) ×ₘ 𝟙 (𝟙 W)) := by
        conv_rhs => rw [map₂_prod_comp_id, map₂_prod_comp_id, map₂_prod_comp_id, tensorRight_map₂_whiskerRight_weak,
          tensorRight_map₂_associator, tensorRight_map₂_whiskerLeft_weak, map₂_runitor_W]
        simp only [whiskerRightEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc,
          Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp, whiskerLeft_hom_inv_assoc,
          whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom, whiskerLeft_id, Category.id_comp]
        bicategory
    _ = (tensorRightComp a₅i eE W).hom ▷ ⟪aYI⟫ ≫ (tensorRightComp (a₅i ≫ eE) aYI W).hom ≫
        (tensorFun B).map₂ (((α_ a₅i eE aYI).hom ≫ a₅i ◁ (k16).inv ≫ (α_ a₅i a₅ eI).inv ≫ (ε₅).hom ▷ eI ≫ (λ_ eI).hom) ×ₘ
          𝟙 (𝟙 W)) := by
        rw [nuB_closed]
    _ = _ := by
        conv_lhs => rw [map₂_prod_comp_id, map₂_prod_comp_id, map₂_prod_comp_id, map₂_prod_comp_id, tensorRight_map₂_associator,
          tensorRight_map₂_whiskerLeft_weak, tensorRight_map₂_associator_inv, tensorRight_map₂_whiskerRight_weak, map₂_lunitor_W]
        simp only [whiskerRightEquivCounit, k16LiftCell, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom,
          PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
          Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc,
          ← whiskerLeft_comp_assoc, ← whiskerLeft_comp, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv,
          whiskerLeft_inv_hom, whiskerLeft_id, Category.id_comp]
        bicategory

end EFSlot
/-- **The `a•`-forms of the slot cells compose to `σ`**: at the block `I ⊗ Y` in the slot `(−) ⊗ U_W`, the cells the three `L•`-letters leave
behind — `lunitPentCell Y A₁ A₂` with the counit of `a_{I⊗Y,A₁,A₂}` (the `a•`-pentagon `a•_{I,Y⊗A₁,A₂} ⊙ (a•_{I,Y,A₁} ⊗ U) ⊙ a_{I⊗Y,A₁,A₂} ≅
(U_I ⊗ a) ⊙ a•_{I,Y,A₁⊗A₂}`), `E` carried through `a•_{I,Y,−}` (`a• ◁ tensorIdLeft⁻¹ ≫ assocInvNat⁻¹`, (W1)'s slot cell), and
`rightTwoUnitorAssocInv I Y`, each lifted by `tensorRightComp(₃) ≫ ⊗.map₂ (− ×ₘ 𝟙) ≫ tensorRightComp⁻¹` — compose to `slotConvCarried I E`
(`pentLiftCell⁻¹`, `k16LiftCell⁻¹`, `rtuLiftCell⁻¹`: the lifts of `pentagonInvPair⁻¹`, `k16Gen⁻¹`, `rightTwoUnitor`).

**Plan.** (1) At the `B`-level (generic in the block `Bx`, here `Bx = I`): the three `a•`-cells are the mates of the three `a`-cells along
`a_{Bx,Y,I} ⊣ a•_{Bx,Y,I}` and `a_{Bx,Y,A₁⊗A₂} ⊣ a•_{Bx,Y,A₁⊗A₂}`: `rightTwoUnitorAssocInv = varTgtFirst (assocCounit) (rightTwoUnitor)`
(`rfl`: `a• ◁ ρ.hom ≫ α⁻¹ ≫ ε ▷ _ ≫ λ`); `a• ◁ (tensorIdLeft I Y E).inv ≫ (assocInvNat (𝟙 I) (𝟙 Y) E).inv` is `(k16Gen I Y E).inv` with the unit
of `a_{I,Y,I}` inserted and the counit of `a_{I,Y,A₁⊗A₂}` removed (`assocCounit_isModif (𝟙 I) (𝟙 Y) E`, or `assocInvNat_symm_eq_vmate`
(TransportTopJunction) read on `k16Gen = (assocNat 1 1 E).symm ≪≫ whiskerRightIso (tensorIdLeft) _`); `lunitPentCell Y A₁ A₂` is
`pentagonCell I Y A₁ A₂` (= `varSrcLast (assocUnit) (… pentagonator⁻¹ …)`, `Weak/Basic`) with the unit of `a_{I⊗Y,A₁,A₂}` removed
(its definition), and `pentagonInvPair I Y A₁ A₂` is the same pentagonator with the counit (`pentagonInvPair`'s definition): after the
counit of `a_{I⊗Y,A₁,A₂}` in the statement's `π•` the two agree. The composite then equals `σ`'s composite once the unit/counit pairs of
`a_{I,Y,I}` and `a_{I,Y,A₁⊗A₂}` cancel: two triangle identities (`((assocEquiv B).app _).left_triangle_hom`/`right_triangle_hom`),
`whisker_exchange` to bring each pair together, `bicategory`. The pattern is SrcUnitCarry's `blockInterchange_runit_eq_general`
(`IsModif.varTgtFirst (assocCounit_isModif …)`), over the weak class.
(2) The lift of (1) into `(−) ⊗ U_W` as in `pext_closing_letter_R` (`map₂_prod_comp_id`, `tensorRight_map₂_whiskerLeft/Right_weak`,
`tensorRight_map₂_associator(_inv)`, `tensorRightComp₃` split), the `LiftCell`s unfolded (`rtuLiftCell`, `k16LiftCell`, `pentLiftCell`,
`slotConvCarried_inv`-style `simp`), `bicategory`; alternatively prove (1) directly in the slot with `whiskerRightEquivUnit/Counit` and
`whiskerRightEquiv_left_triangle`. -/
theorem slotConvCarried_unit_eq :
    (𝟙 _ ⊗≫ (((tensorRightComp₃ (assocInv (unitObj B) (Y ⊗ A₁) A₂) (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) (assoc ((unitObj B) ⊗ Y) A₁ A₂) W).hom ≫
      (tensorFun B).map₂ ((𝟙 _ ⊗≫ (lunitPentCell Y A₁ A₂).inv ▷ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗≫
        ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ◁ (assocCounit ((unitObj B) ⊗ Y) A₁ A₂).hom ⊗≫ 𝟙 _ :
      assocInv (unitObj B) (Y ⊗ A₁) A₂ ≫ (assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ≫ assoc ((unitObj B) ⊗ Y) A₁ A₂ ⟶
        (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ≫ assocInv (unitObj B) Y (A₁ ⊗ A₂)) ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) (assocInv (unitObj B) Y (A₁ ⊗ A₂)) W).inv) : (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W)) ▷ (((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ◁ ((((tensorRightComp (assocInv (unitObj B) Y (A₁ ⊗ A₂)) (𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) W).hom ≫
      (tensorFun B).map₂ ((assocInv (unitObj B) Y (A₁ ⊗ A₂) ◁ (tensorIdLeft (unitObj B) Y E).inv ≫ (assocInvNat (𝟙 (unitObj B)) (𝟙 Y) E).inv) ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) (assocInv (unitObj B) Y (unitObj B)) W).inv) : (assocInv (unitObj B) Y (A₁ ⊗ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W)) ▷ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫ (((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W)) ◁ (((tensorRightComp (assocInv (unitObj B) Y (unitObj B)) (runit ((unitObj B) ⊗ Y)) W).hom ≫
      (tensorFun B).map₂ ((rightTwoUnitorAssocInv (unitObj B) Y).hom ×ₘ 𝟙 (𝟙 W))) : (assocInv (unitObj B) Y (unitObj B) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
      (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (unitObj B) Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (assoc ((unitObj B) ⊗ Y) A₁ A₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 ((unitObj B) ⊗ Y) ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (runit ((unitObj B) ⊗ Y) ⊗ₘ 𝟙 W) ⟶ ((𝟙 (unitObj B) ⊗ₘ assoc Y A₁ A₂) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ E)) ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) = (slotConvCarried (unitObj B) E).hom := by
  rw [rhoW_eq]
  have key := slot_cancel (⟪a₂i⟫ ≫ ⟪A₁i⟫ ≫ ⟪a₄⟫) ⟪a₅⟫ ⟪a₅i⟫ (whiskerRightEquivCounit ε₅ W) ⟪eA⟫ ⟪eE⟫ ⟪eI⟫ ⟪aYI⟫ ⟪aYIi⟫
    (whiskerRightEquivCounit εYI W) ⟪rIY⟫ ⟪rY⟫ piW nuW _ (k16LiftCell Iu Y E W).inv (rtuLiftCell Iu Y W).inv
    piW_closed (nuW_closed E)
  have key' := congrArg (fun z => (⟪a₂i⟫ ◁ (α_ ⟪A₁i⟫ ⟪a₄⟫ (⟪eE⟫ ≫ ⟪rIY⟫)).inv ≫
    (α_ ⟪a₂i⟫ (⟪A₁i⟫ ≫ ⟪a₄⟫) (⟪eE⟫ ≫ ⟪rIY⟫)).inv) ≫ z) key
  dsimp only at key'
  refine Eq.trans ?_ (Eq.trans key' ?_)
  · bicategory
  · simp only [slotConvCarried, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.symm_hom, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory


end SigmaUnit

end Cattrace.MonoidalBicategory
