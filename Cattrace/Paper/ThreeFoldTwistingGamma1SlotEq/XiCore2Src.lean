import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.BricksA
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcAcross
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkSlideHelpers
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNatSink
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkSlideCore
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif

/-!
# `XiCore2Src`: G4's stacked transport brick is JumpBundle's `srcAcrossBlock₂T` at the instance (hK)

`g1eASrcAcross2_eq_srcAcrossBlock₂T : g1eASrcAcross2 d M N P = srcAcrossBlock₂T A d.dual A d.dual (A ⊗ d.dual) d.evDual`
— G4's side-A brick `g1eASrcAcross2 = srcAcrossRest d (A ⊗ A*)` (BricksA; the `compNat` chain of `srcAcrossL1`, the three
middle bricks at `evZ = 𝟙 A ⊗ₘ 𝟙 A*`, `srcAcrossL7`) is the generic stacked brick of JumpBundle (`srcAcrossCore` at
`U_{w₁} ⊗ srcIns_{w₄} E` with the end cells `srcAcrossBlock₂T_h₁/h₇`) at `(z₁ z₂ w₁ v₁ v₂ w₄) = (A, A*, A, A*, A, A*)`,
`T = A ⊗ A*`, `E = d.evDual`. It is the one input of the XiCore2 body (`lem_gamma1_slot_eq_xi_core_2`, `g1eAXiCore2`)
besides L1''(T): `g1eAXiCore2` = `xiCore2_generic` (SlotUnitForms.XiCore) applied to `jumpsUnderSource_eq_srcAcrossT`
(JumpXiStretchT) after rewriting the brick by this theorem — the stacked twin of XiCore1's `g1eASrcAcross1_eq_srcAcrossBlock₂`.

**Proof** (G4, 2026-10-26; delivered as `lean/.sandbox/G4/xicore2_hK/XiCore2_hK_G4.lean`, md5
df235e770c67fd70b6c5ae28c3cca986, against G3's frozen statement file `XiCore2_hK_stmt.lean`, md5
b0f4f692041afc212e7585d14ca3814d; statement and docstring unchanged): the three middle bricks `assocInvNat`,
`braidNat` (whiskered), `assocNat` are conjugated from `evZ = 𝟙 A ⊗ₘ 𝟙 A*` to `𝟙 (A ⊗ A*)` by the unit-constraint cells
`hk_θ₁ … hk_θ₄` (`hk_N2`, `hk_N3`, `hk_N4`, moved by `compNat_conj_first/middle/last`); the first end cell by
`e8RegroupInv d T = tlComp₂₂ A (srcRegroupInv_sq …)` (rfl), `srcRegroupInv_sq_eq`, `hk_tlComp₂₂_lunit`,
`hk_compNat_split_letter` (`hk_E1`); the last end cell by `assocNat_natural₃'` and `DualPair.tensorLeftComp_natural_left`
(`hk_E7`); finish by `compNat_assoc` and `bicategory`. The `hk_`-prefixed helpers are statement-specific; the generic facts
come from the landed modules (`map₂_id_prod_leftUnitor_inv` of SinkSlideHelpers, `whiskerRightIso_symm_self` of Modif,
`tlWhisk_trans_assoc`, `tlComp₂₂_lunitInv_eq'`, `whiskerNatRight_conj_edges` of Hex25Unit, `trWhisk_symm_eq` of
SinkSlideCore, `whiskerNatRight_whiskerLeftIso` of BrickNatSink, `whiskerRightIso_trans'` of SlotUnitForms).
Axioms: `propext`, `Classical.choice`, `Quot.sound`. Authors: proof G4; statement, freeze and this module G3.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
noncomputable section


section hkHelpers

variable (d : TwoDualizableData A)


/-- The unit-constraint cells conjugating G4's middle bricks (`evZ = U_A ⊗ U_{A*}`) into the generic ones (`evZ = U_{A⊗A*}`). -/
abbrev hk_θ₁ : (𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ ((𝟙 A ⊗ₘ e8Ins d) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≅
    𝟙 (A ⊗ d.dual) ⊗ₘ ((𝟙 A ⊗ₘ e8Ins d) ⊗ₘ 𝟙 (A ⊗ d.dual)) :=
  (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapId (A, d.dual))
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A ⊗ₘ e8Ins d)) (Iso.refl (𝟙 (A ⊗ d.dual))))))

abbrev hk_θ₂ : ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (𝟙 A ⊗ₘ e8Ins d)) ⊗ₘ 𝟙 (A ⊗ d.dual) ≅
    (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ e8Ins d)) ⊗ₘ 𝟙 (A ⊗ d.dual) :=
  (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapId (A, d.dual)) (Iso.refl (𝟙 A ⊗ₘ e8Ins d))))
    (Iso.refl (𝟙 (A ⊗ d.dual))))

abbrev hk_θ₃ : ((𝟙 A ⊗ₘ e8Ins d) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual) ≅
    ((𝟙 A ⊗ₘ e8Ins d) ⊗ₘ 𝟙 (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual) :=
  (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A ⊗ₘ e8Ins d)) ((tensorFun B).mapId (A, d.dual))))
    (Iso.refl (𝟙 (A ⊗ d.dual))))

abbrev hk_θ₄ : (𝟙 A ⊗ₘ e8Ins d) ⊗ₘ ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≅
    (𝟙 A ⊗ₘ e8Ins d) ⊗ₘ (𝟙 (A ⊗ d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A ⊗ₘ e8Ins d))
    ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapId (A, d.dual)) (Iso.refl (𝟙 (A ⊗ d.dual))))))

/-- The `a•`-naturality brick with `evZ = U_A ⊗ U_{A*}` is the generic one conjugated by the unit constraints. -/
theorem hk_N2 :
    assocInvNat (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 A ⊗ₘ e8Ins d) (𝟙 (A ⊗ d.dual)) =
      whiskerRightIso (hk_θ₁ d) (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual)) ≪≫
        assocInvNat (𝟙 (A ⊗ d.dual)) (𝟙 A ⊗ₘ e8Ins d) (𝟙 (A ⊗ d.dual)) ≪≫
        whiskerLeftIso (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual)) (hk_θ₂ d).symm := by
  have h : (hk_θ₁ d).hom ▷ assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) ≫
        (assocInvNat (𝟙 (A ⊗ d.dual)) (𝟙 A ⊗ₘ e8Ins d) (𝟙 (A ⊗ d.dual))).hom =
      (assocInvNat (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 A ⊗ₘ e8Ins d) (𝟙 (A ⊗ d.dual))).hom ≫
        assocInv (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual) ◁ (hk_θ₂ d).hom :=
    assocInvNat_natural ((tensorFun B).mapId (A, d.dual)).hom (𝟙 (𝟙 A ⊗ₘ e8Ins d)) (𝟙 (𝟙 (A ⊗ d.dual)))
  ext
  rw [Iso.trans_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, ← Category.assoc, h,
    Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- The braiding brick, likewise (`braidNat_natural`). -/
theorem hk_N3b :
    braidNat (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 A ⊗ₘ e8Ins d) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapId (A, d.dual)) (Iso.refl (𝟙 A ⊗ₘ e8Ins d))))
          (braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≪≫
        braidNat (𝟙 (A ⊗ d.dual)) (𝟙 A ⊗ₘ e8Ins d) ≪≫
        whiskerLeftIso (braid (A ⊗ d.dual) (A ⊗ d.dual))
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A ⊗ₘ e8Ins d)) ((tensorFun B).mapId (A, d.dual)))).symm := by
  have h : ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapId (A, d.dual)) (Iso.refl (𝟙 A ⊗ₘ e8Ins d)))).hom ▷
        braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (braidNat (𝟙 (A ⊗ d.dual)) (𝟙 A ⊗ₘ e8Ins d)).hom =
      (braidNat (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 A ⊗ₘ e8Ins d)).hom ≫ braid (A ⊗ d.dual) (A ⊗ d.dual) ◁
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A ⊗ₘ e8Ins d)) ((tensorFun B).mapId (A, d.dual)))).hom :=
    braidNat_natural ((tensorFun B).mapId (A, d.dual)).hom (𝟙 (𝟙 A ⊗ₘ e8Ins d))
  ext
  rw [Iso.trans_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, ← Category.assoc, h,
    Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- The `a`-naturality brick, likewise (the naturality of `a_{(f,g,h)}` in its second argument). -/
theorem hk_N4 :
    assocNat (𝟙 A ⊗ₘ e8Ins d) (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 (A ⊗ d.dual)) =
      whiskerRightIso (hk_θ₃ d) (assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (A ⊗ d.dual)) ≪≫
        assocNat (𝟙 A ⊗ₘ e8Ins d) (𝟙 (A ⊗ d.dual)) (𝟙 (A ⊗ d.dual)) ≪≫
        whiskerLeftIso (assoc (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual)) (hk_θ₄ d).symm := by
  have h : (hk_θ₃ d).hom ▷ assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (A ⊗ d.dual) ≫
        (assocNat (𝟙 A ⊗ₘ e8Ins d) (𝟙 (A ⊗ d.dual)) (𝟙 (A ⊗ d.dual))).hom =
      (assocNat (𝟙 A ⊗ₘ e8Ins d) (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 (A ⊗ d.dual))).hom ≫
        assoc (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual) ◁ (hk_θ₄ d).hom :=
    (assocEquiv B).hom.naturality_naturality (a := (A ⊗ d.dual, A ⊗ d.dual, A ⊗ d.dual))
      (b := (A ⊗ (d.dual ⊗ (A ⊗ d.dual)), A ⊗ d.dual, A ⊗ d.dual))
      (f := (𝟙 A ⊗ₘ e8Ins d) ×ₘ ((𝟙 A ⊗ₘ 𝟙 d.dual) ×ₘ 𝟙 (A ⊗ d.dual)))
      (g := (𝟙 A ⊗ₘ e8Ins d) ×ₘ (𝟙 (A ⊗ d.dual) ×ₘ 𝟙 (A ⊗ d.dual)))
      (𝟙 (𝟙 A ⊗ₘ e8Ins d) ×ₘ (((tensorFun B).mapId (A, d.dual)).hom ×ₘ 𝟙 (𝟙 (A ⊗ d.dual))))
  ext
  rw [Iso.trans_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, ← Category.assoc, h,
    Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- `− ⊗ U_T` on a square conjugated on its target side (the twin of `whiskerNatRight_whiskerRightIso`). -/
theorem hk_whiskerNatRight_whiskerLeftIso {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y} {y y' : Y ⟶ Y'}
    (n : x ≫ s' ≅ s ≫ y) (φ : y ≅ y') (T : B) :
    whiskerNatRight (n ≪≫ whiskerLeftIso s φ) (𝟙 T) =
      whiskerNatRight n (𝟙 T) ≪≫ whiskerLeftIso (s ⊗ₘ 𝟙 T) (trWhisk φ T) :=
  whiskerNatRight_whiskerLeftIso n φ (𝟙 T)

theorem hk_N3 :
    whiskerNatRight (braidNat (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 A ⊗ₘ e8Ins d)) (𝟙 (A ⊗ d.dual)) =
      whiskerRightIso (hk_θ₂ d) (braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≪≫
        whiskerNatRight (braidNat (𝟙 (A ⊗ d.dual)) (𝟙 A ⊗ₘ e8Ins d)) (𝟙 (A ⊗ d.dual)) ≪≫
        whiskerLeftIso (braid (A ⊗ d.dual) (A ⊗ d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) (hk_θ₃ d).symm := by
  rw [hk_N3b, ← Iso.trans_assoc, hk_whiskerNatRight_whiskerLeftIso, whiskerNatRight_whiskerRightIso, trWhisk_symm_eq,
    Iso.trans_assoc]

theorem hk_θ₁_eq : hk_θ₁ d = tensorIdLeft A d.dual ((𝟙 A ⊗ₘ e8Ins d) ⊗ₘ 𝟙 (A ⊗ d.dual)) := by
  ext
  simp only [hk_θ₁, tensorIdLeft, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  congr 2
  exact (tensorFun B).map₂_id ((𝟙 A ⊗ₘ e8Ins d) ×ₘ 𝟙 (A ⊗ d.dual))

theorem hk_tlComp₁₂_symm (X : B) {Y Z' W : B} {a : Y ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W} (h : a ≅ a' ≫ b') :
    (tlComp₁₂ X h).symm = tlComp₂₁ X h.symm :=
  Iso.ext rfl

/-- `U_W ⊗ −` on a 2 ↦ 1 letter followed by the trivial split `c ≅ U ⊙ c`: the 2 ↦ 1 brick, the unitor and the unit constraint
(Hex25Unit's `tlComp₂₂_lunitInv_eq'`, not imported here). -/
theorem hk_tlComp₂₂_lunit (W : B) {Y Z V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {c : Y ⟶ V} (k : a ≫ b ≅ c) :
    tlComp₂₂ W (k ≪≫ (λ_ c).symm) =
      (tlComp₂₁ W k ≪≫ (λ_ (𝟙 W ⊗ₘ c)).symm) ≪≫ whiskerRightIso ((tensorFun B).mapId (W, Y)).symm (𝟙 W ⊗ₘ c) := by
  ext
  simp only [tlComp₂₂, tlComp₂₁, tlWhisk, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Category.assoc]
  rw [map₂_id_prod_comp, map₂_id_prod_leftUnitor_inv]
  simp

/-- A 2 ↦ 1 letter written as a 2 ↦ 2 square with the trivial letter `U` and pasted with a square, the `U` removed by the unit
constraint and the unitor, is the letter whiskered and the square. -/
theorem hk_compNat_split_letter {P Q R S T : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {c : P ⟶ R} (K : x ≫ s₁ ≅ c) {u : P ⟶ P}
    (ι : u ≅ 𝟙 P) {s₂ : R ⟶ S} {t : P ⟶ T} {y : T ⟶ S} (N : c ≫ s₂ ≅ t ≫ y) :
    compNat ((K ≪≫ (λ_ c).symm) ≪≫ whiskerRightIso ι.symm c) N ≪≫ whiskerRightIso (whiskerRightIso ι t ≪≫ λ_ t) y =
      (α_ x s₁ s₂).symm ≪≫ whiskerRightIso K s₂ ≪≫ N := by
  ext
  simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc]
  calc _ = (α_ x s₁ s₂).inv ≫ K.hom ▷ s₂ ≫ (λ_ (c ≫ s₂)).inv ≫ (ι.inv ▷ (c ≫ s₂) ≫ u ◁ N.hom ≫ ι.hom ▷ (t ≫ y)) ≫
          (λ_ (t ≫ y)).hom := by bicategory
    _ = (α_ x s₁ s₂).inv ≫ K.hom ▷ s₂ ≫ (λ_ (c ≫ s₂)).inv ≫ (ι.inv ▷ (c ≫ s₂) ≫ ι.hom ▷ (c ≫ s₂) ≫ 𝟙 P ◁ N.hom) ≫
          (λ_ (t ≫ y)).hom := by rw [whisker_exchange]
    _ = _ := by
        rw [inv_hom_whiskerRight_assoc]
        bicategory

theorem hk_e8RegroupInv_eq (T : B) : e8RegroupInv d T = tlComp₂₂ A (srcRegroupInv_sq d.evDual d.dual T) := rfl

/-- The inner cell of G4's letter 1 is the generic one: the 2 ↦ 1 regrouping letter whiskered and the `a•`-naturality. -/
theorem hk_inner :
    srcL1Inner d (A ⊗ d.dual) =
      (α_ _ _ _).symm ≪≫
        whiskerRightIso (tlComp₂₁ A (srcRegroupInv d.evDual d.dual (A ⊗ d.dual)).symm)
          (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) ≪≫
        assocInvNat (𝟙 A) (srcIns d.dual d.evDual) (𝟙 (A ⊗ d.dual)) := by
  rw [srcL1Inner, hk_e8RegroupInv_eq, srcRegroupInv_sq_eq, hk_tlComp₂₂_lunit, hk_compNat_split_letter]

/-- The first end cell: G4's letter 1 with the `a•`-naturality at `(U_A, U_{A*}, −)` and the unit constraint is the generic one. -/
theorem hk_E1 :
    compNat (srcAcrossL1 d (A ⊗ d.dual)) (assocInvNat (𝟙 A) (𝟙 d.dual) ((𝟙 A ⊗ₘ e8Ins d) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≪≫
        whiskerLeftIso ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual))) ≫ assocInv A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))
          (hk_θ₁ d) =
      srcAcrossBlock₂T_h₁ A d.dual A d.dual (A ⊗ d.dual) d.evDual := by
  rw [srcAcrossL1, hk_inner, hk_θ₁_eq, srcAcrossBlock₂T_h₁, compNat]
  simp only [Iso.trans_assoc]


/-- The unit-constraint cell `(U_A ⊗ U_{A*}) ⊗ U_T ≅ U_{(A⊗A*)⊗T}` under `ins ⊗ −` and under `U_A ⊗ (ins ⊗ −)`. -/
abbrev hk_ψ : (𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual) ≅ 𝟙 ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) :=
  tensorIdLeft A d.dual (𝟙 (A ⊗ d.dual)) ≪≫ (tensorFun B).mapId (A ⊗ d.dual, A ⊗ d.dual)

abbrev hk_φ : e8Ins d ⊗ₘ ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≅ e8Ins d ⊗ₘ 𝟙 ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (e8Ins d)) (hk_ψ d))

abbrev hk_Ψ₁ : (𝟙 A ⊗ₘ e8Ins d) ⊗ₘ ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≅ (𝟙 A ⊗ₘ e8Ins d) ⊗ₘ 𝟙 ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) :=
  (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (Iso.refl (e8Ins d)))) (hk_ψ d))

abbrev hk_Ψ₂ : 𝟙 A ⊗ₘ (e8Ins d ⊗ₘ ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≅ 𝟙 A ⊗ₘ (e8Ins d ⊗ₘ 𝟙 ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (hk_φ d))

/-- The `a`-naturality at `(U_A, ins, −)` with the third argument `(U_A ⊗ U_{A*}) ⊗ U_T` is the one at `U_{(A⊗A*)⊗T}` conjugated. -/
theorem hk_N5 :
    assocNat (𝟙 A) (e8Ins d) ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) =
      whiskerRightIso (hk_Ψ₁ d) (assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) ≪≫
        assocNat (𝟙 A) (e8Ins d) (𝟙 ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) ≪≫
        whiskerLeftIso (assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) (hk_Ψ₂ d).symm := by
  have h : (hk_Ψ₁ d).hom ▷ assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ≫
        (assocNat (𝟙 A) (e8Ins d) (𝟙 ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))).hom =
      (assocNat (𝟙 A) (e8Ins d) ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))).hom ≫
        assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ◁ (hk_Ψ₂ d).hom :=
    assocNat_natural₃' (𝟙 A) (e8Ins d) (hk_ψ d).hom
  ext
  rw [Iso.trans_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, ← Category.assoc, h,
    Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

omit [SymmetricMonoidalBicategory B] in
theorem hk_wR_trans {a b c : B} {f g k : a ⟶ b} (e : f ≅ g) (e' : g ≅ k) (h : b ⟶ c) :
    whiskerRightIso e h ≪≫ whiskerRightIso e' h = whiskerRightIso (e ≪≫ e') h :=
  (whiskerRightIso_trans' e e' h).symm

theorem hk_Ψ₂_symm : (hk_Ψ₂ d).symm = tlWhisk A (hk_φ d).symm := Iso.ext rfl

/-- `θ₄⁻¹` followed by `Ψ₁` is the unit constraint `tensorIdRight` of the generic brick. -/
theorem hk_θ₄Ψ₁ : (hk_θ₄ d).symm ≪≫ hk_Ψ₁ d = tensorIdRight (𝟙 A ⊗ₘ e8Ins d) (A ⊗ d.dual) (A ⊗ d.dual) := by
  ext
  simp only [hk_θ₄, hk_Ψ₁, hk_ψ, tensorIdRight, tensorIdLeft, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  have e : (((tensorFun B).mapId (A, d.dual)).inv ×ₘ 𝟙 (𝟙 (A ⊗ d.dual))) ≫
      (((tensorFun B).mapId (A, d.dual)).hom ×ₘ 𝟙 (𝟙 (A ⊗ d.dual))) = 𝟙 (𝟙 (A ⊗ d.dual) ×ₘ 𝟙 (A ⊗ d.dual)) :=
    Prod.ext (by simp) (by simp)
  refine Prod.ext ?_ ?_
  · show 𝟙 _ ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ 𝟙 (e8Ins d)) = 𝟙 (𝟙 A ⊗ₘ e8Ins d)
    rw [Category.id_comp]
    exact map₂_mkHom_id_id (𝟙 A) (e8Ins d)
  · show (tensorFun B).map₂ (((tensorFun B).mapId (A, d.dual)).inv ×ₘ 𝟙 (𝟙 (A ⊗ d.dual))) ≫
        ((tensorFun B).map₂ (((tensorFun B).mapId (A, d.dual)).hom ×ₘ 𝟙 (𝟙 (A ⊗ d.dual))) ≫
          ((tensorFun B).mapId (A ⊗ d.dual, A ⊗ d.dual)).hom) = ((tensorFun B).mapId (A ⊗ d.dual, A ⊗ d.dual)).hom
    rw [← Category.assoc, ← PrelaxFunctor.map₂_comp, e, PrelaxFunctor.map₂_id, Category.id_comp]

theorem hk_tlc_nat (W : B) {X' Y' Z : B} {x x' : X' ⟶ Y'} (e : x ≅ x') (y : Y' ⟶ Z) :
    whiskerRightIso (tlWhisk W e) (𝟙 W ⊗ₘ y) ≪≫ tensorLeftComp W x' y =
      tensorLeftComp W x y ≪≫ tlWhisk W (whiskerRightIso e y) := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, tlWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact DualPair.tensorLeftComp_natural_left W e.hom y

/-- The inner square of letter 7 with `φ⁻¹` on the event is the generic inner square (the unit constraint passes the tail letters
by the interchange law and cancels against `φ ▷ Φ`). -/
theorem hk_inner7 :
    whiskerRightIso (hk_φ d).symm
        (assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ≫
          (𝟙 d.dual ⊗ₘ (assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual)))))) ≪≫
      (whiskerLeftIso (e8Ins d ⊗ₘ ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)))
          (whiskerLeftIso (assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))
            (tensorLeftComp d.dual (assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))
              (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual)))).symm) ≪⊗≫
        whiskerRightIso
          (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (e8Ins d))
              (tensorIdLeft A d.dual (𝟙 (A ⊗ d.dual)) ≪≫ (tensorFun B).mapId (A ⊗ d.dual, A ⊗ d.dual))))
              (rhoNest d ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) ≪≫
            (srcRegroup d.evDual d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))).symm)
          (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual))))) ≪≫
      (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual))).symm =
    whiskerLeftIso (srcIns d.dual d.evDual ⊗ₘ 𝟙 ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))
          (whiskerLeftIso (assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))
            (tensorLeftComp d.dual (assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))
              (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual)))).symm) ≪⊗≫
        whiskerRightIso (srcRegroup d.evDual d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))).symm
          (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual)))) ≪⊗≫
        (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual))).symm := by
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, id_whiskerRight]
  bicategory


/-- The last end cell, inner part: `Ψ₂⁻¹` on the event followed by G4's letter 7 is the generic `U_A ⊗ −` of the inner square. -/
theorem hk_L7 :
    whiskerRightIso (hk_Ψ₂ d).symm
        (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ≫
          (𝟙 d.dual ⊗ₘ (assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual))))))) ≪≫
        srcAcrossL7 d (A ⊗ d.dual) =
      tlComp₂₂ A
        (whiskerLeftIso (srcIns d.dual d.evDual ⊗ₘ 𝟙 ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))
          (whiskerLeftIso (assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))
            (tensorLeftComp d.dual (assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))
              (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual)))).symm) ≪⊗≫
          whiskerRightIso (srcRegroup d.evDual d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))).symm
            (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual)))) ≪⊗≫
          (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual))).symm) := by
  rw [hk_Ψ₂_symm, srcAcrossL7, ← tlComp₂₂_symm, ← Iso.trans_assoc, hk_tlc_nat, Iso.trans_assoc, tlWhisk_trans_assoc,
    tlComp₂₂, Iso.symm_self_id_assoc, tlWhisk_trans_assoc]
  simp only [Iso.trans_assoc]
  rw [hk_inner7 d]
  rfl

/-- The last end cell: the unit constraint, G4's `a`-naturality at `(U_A, ins, −)` and letter 7 are the generic one. -/
theorem hk_E7 :
    whiskerRightIso (hk_θ₄ d).symm
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ≫
          (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ≫
            (𝟙 d.dual ⊗ₘ (assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual)))))))) ≪≫
        compNat (assocNat (𝟙 A) (e8Ins d) ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) (srcAcrossL7 d (A ⊗ d.dual)) =
      srcAcrossBlock₂T_h₇ A d.dual A d.dual (A ⊗ d.dual) d.evDual := by
  rw [hk_N5, compNat_conj_first, compNat_conj_middle, hk_L7, ← Iso.trans_assoc, hk_wR_trans, hk_θ₄Ψ₁,
    srcAcrossBlock₂T_h₇, compNat]

end hkHelpers

/-- **(hK)** G4's stacked transport brick `g1eASrcAcross2` (= `srcAcrossRest d (A ⊗ A*)`, BricksA) is JumpBundle's generic
stacked brick `srcAcrossBlock₂T` at `(z₁ z₂ w₁ v₁ v₂ w₄) = (A, A*, A, A*, A, A*)`, `T = A ⊗ A*`, `E = d.evDual`; consumed
by the XiCore2 body `g1eAXiCore2_of d M N P hK hL` (`XiCore2_body.lean`). Route in the module docstring. -/
theorem g1eASrcAcross2_eq_srcAcrossBlock₂T (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eASrcAcross2 d M N P = srcAcrossBlock₂T A d.dual A d.dual (A ⊗ d.dual) d.evDual := by
  unfold g1eASrcAcross2 srcAcrossRest srcAcrossBlock₂T srcAcrossCore
  rw [hk_N2, hk_N3, hk_N4]
  -- the inner (last) factor: `wR θ₃ ≪≫ N4' ≪≫ wL θ₄⁻¹` against `compNat N5 L7`
  rw [← Iso.trans_assoc (whiskerRightIso (hk_θ₃ d) _), compNat_conj_middle (e := (hk_θ₄ d).symm),
    compNat_conj_first (e := hk_θ₃ d)]
  -- the middle factor: `N3' ≪≫ wL θ₃⁻¹` against `wR θ₃ ≪≫ …`
  rw [← Iso.trans_assoc (whiskerRightIso (hk_θ₂ d) _), compNat_conj_middle (e := (hk_θ₃ d).symm),
    ← Iso.trans_assoc (whiskerRightIso (hk_θ₃ d).symm _), whiskerRightIso_symm_self, Iso.refl_trans, compNat_conj_first (e := hk_θ₂ d)]
  -- the first factor: `wR θ₁ ≪≫ N2' ≪≫ wL θ₂⁻¹` against `wR θ₂ ≪≫ …`
  rw [← Iso.trans_assoc (whiskerRightIso (hk_θ₁ d) _), compNat_conj_last (e := (hk_θ₂ d).symm),
    ← compNat_conj_middle (e := hk_θ₁ d), compNat_conj_middle (e := (hk_θ₂ d).symm),
    ← Iso.trans_assoc (whiskerRightIso (hk_θ₂ d).symm _), whiskerRightIso_symm_self, Iso.refl_trans]
  rw [hk_E1, hk_E7]
  conv_rhs => rw [compNat_assoc]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc]
  bicategory

end
end Cattrace.TwoDualizableData
