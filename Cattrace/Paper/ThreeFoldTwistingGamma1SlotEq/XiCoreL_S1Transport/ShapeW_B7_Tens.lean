import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW_B7_Mate
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW3

/-! # `XiCoreL_S1Transport.ShapeW_B7_Tens`: the tensorator part of the last end of the W brick

HELPER MODULE (G1 worker, B7 taker, 2026-10-27/30; prefix `xcLS1_tw_B7_`; no `sorry`). Lemma II, tensorator part: the junction `ξ₆` (the
composition constraints `Obj.homComp` and the conversion `Obj.homMapIso ℓIso` on the target stacking `u ⊗ ((Z₁ ⊗ Z₂) ⊗ T)`, where the idle
rest is `e_Y`) is the merge `tensorRightComp₃` of the three sink letters under `⊗ U_Y` and the conversion `trIso ℓIso Y`, conjugated by the
idle unit `c : e_Y ≅ U_Y` on every leg (`xcLS1_tw_B7_tens`); and the middle identity `xcLS1_tw_B7_mid`: the sink form at `U_Y` followed by
the inverse of the sink form at `e_Y` is the conversion `cR` (zam's cocycle `xcLS1_tw_sinkBr_cocycle`, ShapeW3). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

section Tens
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z₁ Z₂ W T : B)

/-- `map₂` of `⊗` at the idle pair is the identity (two strands). -/
theorem xcLS1_tw_B7_homMap_rest {X X' : B} {f f' : X ⟶ X'} (θ : f ⟶ f') :
    Obj.homMap θ (((Obj.atom (some Z₁)).tensor (Obj.atom (some Z₂))).tensor (Obj.atom (some T))) =
      𝟙 (xcLS1_tw_B7_eY Z₁ Z₂ T) := by
  show (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 Z₁) ×ₘ 𝟙 (𝟙 Z₂)) ×ₘ 𝟙 (𝟙 T)) = 𝟙 ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ 𝟙 T)
  rw [xcLS1_tw_B7_map₂_idL_id, xcLS1_tw_B7_map₂_idL_id]

/-- **`Obj.homMapIso` on the target stacking `u ⊗ ((Z₁ ⊗ Z₂) ⊗ T)`**: the 2-cell on the hole, `⊗ U_Y`, conjugated by the idle unit `c`. -/
theorem xcLS1_tw_B7_hmY_eq {X X' : B} {f f' : X ⟶ X'} (φ : f ≅ f') :
    Obj.homMapIso φ (xcLS1_tw_B7_mt Z₁ Z₂ T) =
      xcLS1_tw_ins f (xcLS1_tw_B7_c Z₁ Z₂ T) ≪≫ trIso φ ((Z₁ ⊗ Z₂) ⊗ T) ≪≫ (xcLS1_tw_ins f' (xcLS1_tw_B7_c Z₁ Z₂ T)).symm := by
  have hr := xcLS1_tw_B7_homMap_rest Z₁ Z₂ T φ.hom
  ext
  simp only [Obj.homMapIso]
  rw [show Obj.homMap φ.hom (xcLS1_tw_B7_mt Z₁ Z₂ T) = (tensorFun B).map₂ (φ.hom ×ₘ
    Obj.homMap φ.hom (((Obj.atom (some Z₁)).tensor (Obj.atom (some Z₂))).tensor (Obj.atom (some T)))) from rfl, hr]
  simp only [trIso, xcLS1_tw_ins, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 1
  refine Prod.ext ?_ ?_
  · show φ.hom = 𝟙 f ≫ φ.hom ≫ 𝟙 f'
    simp
  · show 𝟙 _ = (xcLS1_tw_B7_c Z₁ Z₂ T).hom ≫ 𝟙 _ ≫ (xcLS1_tw_B7_c Z₁ Z₂ T).inv
    rw [Category.id_comp, Iso.hom_inv_id]

/-- The composition constraint of a hole-free tensor stacking from those of its two halves (the step of the recursion): `λ⁻¹`
conjugated by the unit constraint `xcLS1_tιTens cS cT`. Source: `Pseudofunctor.map₂_whisker_left/right`, `mapComp_id_left_hom`,
`leftUnitor_inv_naturality`, `whisker_exchange`. -/
theorem xcLS1_tw_B7_homComp_step {S T' : B} {eS : S ⟶ S} {eT : T' ⟶ T'} (cS : eS ≅ 𝟙 S) (cT : eT ≅ 𝟙 T')
    (hS : eS ≅ eS ≫ eS) (hT : eT ≅ eT ≫ eT)
    (eqS : hS = cS ≪≫ (λ_ (𝟙 S)).symm ≪≫ whiskerRightIso cS.symm (𝟙 S) ≪≫ whiskerLeftIso eS cS.symm)
    (eqT : hT = cT ≪≫ (λ_ (𝟙 T')).symm ≪≫ whiskerRightIso cT.symm (𝟙 T') ≪≫ whiskerLeftIso eT cT.symm) :
    (tensorFun B).map₂Iso (Iso.prod hS hT) ≪≫ (tensorFun B).mapComp (eS ×ₘ eT) (eS ×ₘ eT) =
      (xcLS1_tιTens cS cT) ≪≫ (λ_ (𝟙 (S ⊗ T'))).symm ≪≫ whiskerRightIso (xcLS1_tιTens cS cT).symm (𝟙 (S ⊗ T')) ≪≫
        whiskerLeftIso (eS ⊗ₘ eT) (xcLS1_tιTens cS cT).symm := by
  subst eqS eqT
  ext
  simp only [xcLS1_tιTens, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc]
  have hsplit : ((cS.hom ≫ (λ_ (𝟙 S)).inv ≫ cS.inv ▷ 𝟙 S ≫ eS ◁ cS.inv) ×ₘ
      (cT.hom ≫ (λ_ (𝟙 T')).inv ≫ cT.inv ▷ 𝟙 T' ≫ eT ◁ cT.inv) : (eS ×ₘ eT : (S, T') ⟶ (S, T')) ⟶ (eS ×ₘ eT) ≫ (eS ×ₘ eT)) =
      (cS.hom ×ₘ cT.hom) ≫ (λ_ (𝟙 (S, T'))).inv ≫
        ((cS.inv ×ₘ cT.inv : (𝟙 (S, T') : (S, T') ⟶ (S, T')) ⟶ (eS ×ₘ eT)) ▷ 𝟙 (S, T')) ≫
        ((eS ×ₘ eT) ◁ (cS.inv ×ₘ cT.inv : (𝟙 (S, T') : (S, T') ⟶ (S, T')) ⟶ (eS ×ₘ eT))) := rfl
  rw [hsplit, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [Pseudofunctor.mapComp_id_left_hom]
  simp only [Category.assoc, ← PrelaxFunctor.map₂_comp_assoc, Iso.inv_hom_id, PrelaxFunctor.map₂_id, Category.id_comp]
  rw [leftUnitor_inv_naturality_assoc]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, whiskerLeft_hom_inv_assoc]
  rfl

/-- The composition constraint of an atom strand in the form of the step. -/
theorem xcLS1_tw_B7_homComp_atom {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') (P : B) :
    Obj.homComp f g (Obj.atom (some P)) =
      Iso.refl (𝟙 P) ≪≫ (λ_ (𝟙 P)).symm ≪≫ whiskerRightIso (Iso.refl (𝟙 P)).symm (𝟙 P) ≪≫
        whiskerLeftIso (𝟙 P) (Iso.refl (𝟙 P)).symm := by
  show (λ_ (𝟙 P)).symm = _
  ext; simp

/-- **The composition constraint of the hole-free rest stacking `(Z₁ ⊗ Z₂) ⊗ T`**: `λ⁻¹` conjugated by the idle unit `c`. -/
theorem xcLS1_tw_B7_homComp_rest {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') :
    Obj.homComp f g (((Obj.atom (some Z₁)).tensor (Obj.atom (some Z₂))).tensor (Obj.atom (some T))) =
      xcLS1_tw_B7_c Z₁ Z₂ T ≪≫ (λ_ (𝟙 ((Z₁ ⊗ Z₂) ⊗ T))).symm ≪≫
        whiskerRightIso (xcLS1_tw_B7_c Z₁ Z₂ T).symm (𝟙 ((Z₁ ⊗ Z₂) ⊗ T)) ≪≫
        whiskerLeftIso (xcLS1_tw_B7_eY Z₁ Z₂ T) (xcLS1_tw_B7_c Z₁ Z₂ T).symm := by
  have h12 : Obj.homComp f g ((Obj.atom (some Z₁)).tensor (Obj.atom (some Z₂))) =
      xcLS1_tιTens (Iso.refl (𝟙 Z₁)) (Iso.refl (𝟙 Z₂)) ≪≫ (λ_ (𝟙 (Z₁ ⊗ Z₂))).symm ≪≫
        whiskerRightIso (xcLS1_tιTens (Iso.refl (𝟙 Z₁)) (Iso.refl (𝟙 Z₂))).symm (𝟙 (Z₁ ⊗ Z₂)) ≪≫
        whiskerLeftIso (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (xcLS1_tιTens (Iso.refl (𝟙 Z₁)) (Iso.refl (𝟙 Z₂))).symm :=
    xcLS1_tw_B7_homComp_step (Iso.refl (𝟙 Z₁)) (Iso.refl (𝟙 Z₂)) _ _ (xcLS1_tw_B7_homComp_atom f g Z₁)
      (xcLS1_tw_B7_homComp_atom f g Z₂)
  exact xcLS1_tw_B7_homComp_step (xcLS1_tιTens (Iso.refl (𝟙 Z₁)) (Iso.refl (𝟙 Z₂))) (Iso.refl (𝟙 T)) _ _ h12
    (xcLS1_tw_B7_homComp_atom f g T)

/-- The composition constraint on `hole ⊗ rest` with an idle rest `e ≅ U_Y`: the tensorator at `U_Y` conjugated by the unit constraint. -/
theorem xcLS1_tw_B7_homComp_conj {X X' X'' Y : B} (f : X ⟶ X') (g : X' ⟶ X'') {e : Y ⟶ Y} (c : e ≅ 𝟙 Y) :
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (f ≫ g))
        (c ≪≫ (λ_ (𝟙 Y)).symm ≪≫ whiskerRightIso c.symm (𝟙 Y) ≪≫ whiskerLeftIso e c.symm)) ≪≫
      (tensorFun B).mapComp (f ×ₘ e) (g ×ₘ e) =
    xcLS1_tw_ins (f ≫ g) c ≪≫ (tensorRightComp f g Y).symm ≪≫ whiskerRightIso (xcLS1_tw_ins f c).symm (g ⊗ₘ 𝟙 Y) ≪≫
      whiskerLeftIso (f ⊗ₘ e) (xcLS1_tw_ins g c).symm := by
  have hsplit : ((𝟙 (f ≫ g) ×ₘ (c.hom ≫ (λ_ (𝟙 Y)).inv ≫ c.inv ▷ 𝟙 Y ≫ e ◁ c.inv)) :
      ((f ≫ g) ×ₘ e : (X, Y) ⟶ (X'', Y)) ⟶ ((f ≫ g) ×ₘ (e ≫ e))) =
      (𝟙 (f ≫ g) ×ₘ c.hom) ≫ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 Y)).inv) ≫
        ((𝟙 f ×ₘ c.inv : (f ×ₘ 𝟙 Y : (X, Y) ⟶ (X', Y)) ⟶ (f ×ₘ e)) ▷ (g ×ₘ 𝟙 Y)) ≫
        ((f ×ₘ e) ◁ (𝟙 g ×ₘ c.inv : (g ×ₘ 𝟙 Y : (X', Y) ⟶ (X'', Y)) ⟶ (g ×ₘ e))) := by
    refine Prod.ext ?_ ?_
    · show 𝟙 (f ≫ g) = 𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g) ≫ 𝟙 f ▷ g ≫ f ◁ 𝟙 g
      simp
    · rfl
  ext
  simp only [tensorRightComp, xcLS1_tw_ins, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [hsplit, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

/-- **`Obj.homComp` on the target stacking `u ⊗ ((Z₁ ⊗ Z₂) ⊗ T)`**: the inverse tensorator `tensorRightComp` at `U_Y`, conjugated by
the idle unit `c` on its three legs. -/
theorem xcLS1_tw_B7_hcY_eq {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') :
    Obj.homComp f g (xcLS1_tw_B7_mt Z₁ Z₂ T) =
      xcLS1_tw_ins (f ≫ g) (xcLS1_tw_B7_c Z₁ Z₂ T) ≪≫ (tensorRightComp f g ((Z₁ ⊗ Z₂) ⊗ T)).symm ≪≫
        whiskerRightIso (xcLS1_tw_ins f (xcLS1_tw_B7_c Z₁ Z₂ T)).symm (g ⊗ₘ 𝟙 ((Z₁ ⊗ Z₂) ⊗ T)) ≪≫
        whiskerLeftIso (f ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T) (xcLS1_tw_ins g (xcLS1_tw_B7_c Z₁ Z₂ T)).symm := by
  rw [← xcLS1_tw_B7_homComp_conj f g (xcLS1_tw_B7_c Z₁ Z₂ T), ← xcLS1_tw_B7_homComp_rest Z₁ Z₂ T f g]
  rfl

/-- The junction `ξ₆` evaluated on the strands: the three conversions of `xcLS1_tw_B7_hcY_eq`, `xcLS1_tw_B7_hmY_eq` (tensorators at `U_Y`
conjugated by the idle unit `c`). Not ShapeW4's `xcLS1_tw_B7_ξ₆_eq`, which only renames the three constraints (`xcLS1_tw_hcY`, `xcLS1_tw_hmY`)
and is `rfl`: this statement follows from that one by unfolding `xcLS1_tw_hcY`, `xcLS1_tw_hmY` and rewriting with `xcLS1_tw_B7_hcY_eq` (twice)
and `xcLS1_tw_B7_hmY_eq`; the converse is definitional. -/
theorem xcLS1_tw_B7_ξ₆_eq_ins :
    xcLS1_tw_B7_ξ₆ F Z₁ Z₂ W T =
      (xcLS1_tw_ins (assocInv y₁ y₂ W ≫ (F ⊗ₘ 𝟙 W) ≫ lunit W) (xcLS1_tw_B7_c Z₁ Z₂ T) ≪≫
        (tensorRightComp (assocInv y₁ y₂ W) ((F ⊗ₘ 𝟙 W) ≫ lunit W) ((Z₁ ⊗ Z₂) ⊗ T)).symm ≪≫
        whiskerRightIso (xcLS1_tw_ins (assocInv y₁ y₂ W) (xcLS1_tw_B7_c Z₁ Z₂ T)).symm _ ≪≫
        whiskerLeftIso (assocInv y₁ y₂ W ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T)
          (xcLS1_tw_ins ((F ⊗ₘ 𝟙 W) ≫ lunit W) (xcLS1_tw_B7_c Z₁ Z₂ T)).symm) ≪≫
      whiskerLeftIso (assocInv y₁ y₂ W ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T)
        ((xcLS1_tw_ins ((F ⊗ₘ 𝟙 W) ≫ lunit W) (xcLS1_tw_B7_c Z₁ Z₂ T) ≪≫
          (tensorRightComp (F ⊗ₘ 𝟙 W) (lunit W) ((Z₁ ⊗ Z₂) ⊗ T)).symm ≪≫
          whiskerRightIso (xcLS1_tw_ins (F ⊗ₘ 𝟙 W) (xcLS1_tw_B7_c Z₁ Z₂ T)).symm _ ≪≫
          whiskerLeftIso ((F ⊗ₘ 𝟙 W) ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T) (xcLS1_tw_ins (lunit W) (xcLS1_tw_B7_c Z₁ Z₂ T)).symm) ≪≫
        whiskerLeftIso ((F ⊗ₘ 𝟙 W) ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T)
          (xcLS1_tw_ins (xcLS1_tw_B7_ℓ W) (xcLS1_tw_B7_c Z₁ Z₂ T) ≪≫ trIso (xcLS1_tw_B7_ℓIso W) ((Z₁ ⊗ Z₂) ⊗ T) ≪≫
            (xcLS1_tw_ins (lunit W) (xcLS1_tw_B7_c Z₁ Z₂ T)).symm).symm) := by
  unfold xcLS1_tw_B7_ξ₆
  rw [xcLS1_tw_B7_hcY_eq, xcLS1_tw_B7_hcY_eq, xcLS1_tw_B7_hmY_eq]
  rfl

/-- **The tensorator part of Lemma II.** -/
theorem xcLS1_tw_B7_tens :
    xcLS1_tw_B7_ξ₆ F Z₁ Z₂ W T ≪≫
        whiskerRightIso (xcLS1_tw_ins (assocInv y₁ y₂ W) (xcLS1_tw_B7_c Z₁ Z₂ T)) _ ≪≫
        whiskerLeftIso (assocInv y₁ y₂ W ⊗ₘ 𝟙 ((Z₁ ⊗ Z₂) ⊗ T)) (xcLS1_tw_B7_cL F Z₁ Z₂ W T) =
      xcLS1_tw_ins (sinkAtF F W) (xcLS1_tw_B7_c Z₁ Z₂ T) ≪≫
        (tensorRightComp₃ (assocInv y₁ y₂ W) (F ⊗ₘ 𝟙 W) (lunit W) ((Z₁ ⊗ Z₂) ⊗ T)).symm ≪≫
        whiskerLeftIso (assocInv y₁ y₂ W ⊗ₘ 𝟙 ((Z₁ ⊗ Z₂) ⊗ T))
          (whiskerLeftIso ((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 ((Z₁ ⊗ Z₂) ⊗ T)) (trIso (xcLS1_tw_ℓIso W) ((Z₁ ⊗ Z₂) ⊗ T)).symm) := by
  rw [xcLS1_tw_B7_ξ₆_eq_ins]
  ext
  simp only [tensorRightComp₃, xcLS1_tw_B7_cL, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, Category.assoc, whiskerLeft_comp, whiskerLeft_inv_hom_assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    inv_hom_whiskerRight_assoc]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [whisker_exchange_assoc, inv_hom_whiskerRight_assoc]
  simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom, Category.comp_id]

/-- **The middle identity of Lemma II**: the sink form at `U_Y` then the inverse sink form at `e_Y` is `cR`. -/
theorem xcLS1_tw_B7_mid :
    xcLS1_tw_sf0 W ((Z₁ ⊗ Z₂) ⊗ T) F ≪≫
        (xcLS1_tSinkBr F (𝟙 W ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T) (xcLS1_tw_B7_ι₆ Z₁ Z₂ W T)).symm =
      xcLS1_tw_B7_cR F Z₁ Z₂ W T := by
  have h : xcLS1_tw_B7_ι₆ Z₁ Z₂ W T =
      xcLS1_tw_ins (𝟙 W) (xcLS1_tw_B7_c Z₁ Z₂ T) ≪≫ (tensorFun B).mapId (W, (Z₁ ⊗ Z₂) ⊗ T) := rfl
  rw [h, xcLS1_tw_sinkBr_cocycle]
  unfold xcLS1_tw_sf0
  ext
  simp only [xcLS1_tw_B7_cR, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, Iso.hom_inv_id_assoc, xcLS1_tw_ins]
  exact whisker_exchange _ _

end Tens
end
end TwoDualizableData
end Cattrace
