import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCarry

/-!
# The transport square of an event across a block crossing (part `SlotUnitForms.AcrossSq`)

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (G3 worker a36fb, 2026-10-26; carved out of the JumpBundle v2
scratch for the right identity's bridges). An event `G : W ⟶ W'` on the strands below a block crossing `⟦Z ▷ W⟧ =
a• ⊙ b_{Z,W} ⊙ s₃` is carried across it by one square per letter: `slotKappaInv z₁ z₂ G` (across `a•`), `braidNat (𝟙 Z) G`
(across the braid) and a tail square `C` for the letters after the braid; `acrossSq z₁ z₂ G C` is their `compNat`.

* `acrossSq_comp`: the square of a composite event is the `squarePaste` of the two squares (with `tensorRightComp`,
  `tlComp₂₁`/`tensorLeftComp` on the two sides);
* `acrossSq_natural`: a 2-cell `μ : G' ≅ G` of the event passes through (`tlWhisk z₁ (tlWhisk z₂ μ)` before, `trWhisk μ Z` on
  the tail square after);
* `acrossSq_conj_last`: a 2-cell on the tail's last letter passes through;
* `braidNat_comp_conj`, `braidNat_id_comp`, `braidNat_id_conj`, `slotKappaInv_conj`: the compositionality and naturality
  of the two first letters' squares;
* `tailAssoc`, `crossBlock₃_assoc`: the instance at the event `U_{w₁} ⊗ a_{v₁,v₂,w₄}`: `crossBlock₃ z₁ z₂ w₁ (v₁⊗v₂) w₄ ⊙
  (U_{w₁} ⊗ a_{v₁,v₂,w₄⊗Z}) ≅ (𝟙 Z ⊗ (U_{w₁} ⊗ a)) ⊙ crossBlock₄ z₁ z₂ w₁ v₁ v₂ w₄` (the letter `a` carried back across the
  block crossing of `w₁` over the bundle `v₁ ⊗ v₂`, whose tail is `assocNat (𝟙 w₁) a (𝟙 Z)` and the pentagonator under `w₁`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

noncomputable section


/-- `braidNat` at composites written through isos `u ≅ f ⊙ f'`, `v ≅ g ⊙ g'` (the twin of `assocNat_comp_conj`). -/
theorem braidNat_comp_conj {X X' X'' Y Y' Y'' : B} {f : X ⟶ X'} {f' : X' ⟶ X''} {g : Y ⟶ Y'} {g' : Y' ⟶ Y''}
    {u : X ⟶ X''} {v : Y ⟶ Y''} (I₁ : u ≅ f ≫ f') (I₂ : v ≅ g ≫ g') :
    braidNat u v =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod I₁ I₂) ≪≫ (tensorFun B).mapComp (f ×ₘ g) (f' ×ₘ g'))
          (braid X'' Y'') ≪≫
        squarePaste (braidNat f g) (braidNat f' g') ≪≫
        whiskerLeftIso (braid X Y)
          ((tensorFun B).map₂Iso (Iso.prod I₂ I₁) ≪≫ (tensorFun B).mapComp (g ×ₘ f) (g' ×ₘ f')).symm := by
  have hn := braidNat_natural I₁.hom I₂.hom
  rw [braidNat_comp] at hn
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at hn
  rw [← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom, ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom] at hn
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [← cancel_mono (braid X Y ◁ ((tensorFun B).map₂Iso (Iso.prod I₂ I₁)).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  exact hn.symm

/-- `braidNat (𝟙 Z) (g ⊙ g')` is the pasting of `braidNat (𝟙 Z) g` and `braidNat (𝟙 Z) g'` between the tensorators. -/
theorem braidNat_id_comp (Z : B) {Y Y' Y'' : B} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    braidNat (𝟙 Z) (g ≫ g') =
      whiskerRightIso (tensorLeftComp Z g g').symm (braid Z Y'') ≪≫
        squarePaste (braidNat (𝟙 Z) g) (braidNat (𝟙 Z) g') ≪≫
        whiskerLeftIso (braid Z Y) (tensorRightComp g g' Z) := by
  rw [braidNat_comp_conj (λ_ (𝟙 Z)).symm (Iso.refl (g ≫ g'))]
  rfl

/-- `braidNat (𝟙 Z) −` is natural in the event: along `μ : G' ≅ G` it is conjugated by `tlWhisk Z μ` and `trWhisk μ Z`. -/
theorem braidNat_id_conj (Z : B) {W W' : B} {G' G : W ⟶ W'} (μ : G' ≅ G) :
    braidNat (𝟙 Z) G =
      whiskerRightIso (tlWhisk Z μ).symm (braid Z W') ≪≫ braidNat (𝟙 Z) G' ≪≫
        whiskerLeftIso (braid Z W) (trWhisk μ Z) := by
  have hn := braidNat_natural (𝟙 (𝟙 Z)) μ.hom
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, tlWhisk, trWhisk,
    PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_inv, Iso.prod_hom, Iso.refl_inv, Iso.refl_hom]
  rw [← hn, ← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
  have : (𝟙 (𝟙 Z) ×ₘ μ.inv) ≫ (𝟙 (𝟙 Z) ×ₘ μ.hom) = 𝟙 _ := Prod.ext (by simp) (by simp)
  rw [this, PrelaxFunctor.map₂_id, Bicategory.id_whiskerRight, Category.id_comp]

/-- `slotKappaInv` is natural in the event: along `μ : G' ≅ G` it is conjugated by `tlWhisk z₁ (tlWhisk z₂ μ)` and
`tlWhisk (z₁ ⊗ z₂) μ`. -/
theorem slotKappaInv_conj (z₁ z₂ : B) {W W' : B} {G' G : W ⟶ W'} (μ : G' ≅ G) :
    slotKappaInv z₁ z₂ G =
      whiskerRightIso (tlWhisk z₁ (tlWhisk z₂ μ)).symm (assocInv z₁ z₂ W') ≪≫ slotKappaInv z₁ z₂ G' ≪≫
        whiskerLeftIso (assocInv z₁ z₂ W) (tlWhisk (z₁ ⊗ z₂) μ) := by
  have hn := assocInvNat_natural (𝟙 (𝟙 z₁)) (𝟙 (𝟙 z₂)) μ.hom
  ext
  simp only [slotKappaInv, tensorIdLeft, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, tlWhisk,
    PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_inv, Iso.prod_hom, Iso.refl_inv, Iso.refl_hom,
    Category.assoc]
  have h2 : assocInv z₁ z₂ W ◁ (tensorFun B).map₂ ((((tensorFun B).mapId (z₁, z₂)).hom ×ₘ 𝟙 G' :
        ((𝟙 z₁ ⊗ₘ 𝟙 z₂) ×ₘ G') ⟶ (𝟙 (z₁ ⊗ z₂) ×ₘ G'))) ≫
      assocInv z₁ z₂ W ◁ (tensorFun B).map₂ ((𝟙 (𝟙 (z₁ ⊗ z₂)) ×ₘ μ.hom :
        (𝟙 (z₁ ⊗ z₂) ×ₘ G') ⟶ (𝟙 (z₁ ⊗ z₂) ×ₘ G))) =
      assocInv z₁ z₂ W ◁ (tensorFun B).map₂ (((tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ 𝟙 (𝟙 z₂)) ×ₘ μ.hom :
        ((𝟙 z₁ ⊗ₘ 𝟙 z₂) ×ₘ G') ⟶ ((𝟙 z₁ ⊗ₘ 𝟙 z₂) ×ₘ G))) ≫
        assocInv z₁ z₂ W ◁ (tensorFun B).map₂ ((((tensorFun B).mapId (z₁, z₂)).hom ×ₘ 𝟙 G :
          ((𝟙 z₁ ⊗ₘ 𝟙 z₂) ×ₘ G) ⟶ (𝟙 (z₁ ⊗ z₂) ×ₘ G))) := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
    congr 2
    rw [show (tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ 𝟙 (𝟙 z₂)) = 𝟙 (𝟙 z₁ ⊗ₘ 𝟙 z₂) from by
      rw [← (tensorFun B).map₂_id (𝟙 z₁ ×ₘ 𝟙 z₂)]; rfl]
    exact Prod.ext (by simp) (by simp)
  rw [h2, ← reassoc_of% hn, ← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
  have : ((𝟙 (𝟙 z₁) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 z₂) ×ₘ μ.inv) :
        (𝟙 z₁ ×ₘ (𝟙 z₂ ⊗ₘ G)) ⟶ (𝟙 z₁ ×ₘ (𝟙 z₂ ⊗ₘ G')))) ≫
      ((𝟙 (𝟙 z₁) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 z₂) ×ₘ μ.hom) :
        (𝟙 z₁ ×ₘ (𝟙 z₂ ⊗ₘ G')) ⟶ (𝟙 z₁ ×ₘ (𝟙 z₂ ⊗ₘ G)))) = 𝟙 _ := by
    refine Prod.ext (by simp) ?_
    simp only [CategoryTheory.prod_comp_snd, CategoryTheory.prod_id]
    rw [← PrelaxFunctor.map₂_comp]
    have : (𝟙 (𝟙 z₂) ×ₘ μ.inv) ≫ (𝟙 (𝟙 z₂) ×ₘ μ.hom) = 𝟙 _ := Prod.ext (by simp) (by simp)
    rw [this, PrelaxFunctor.map₂_id]
  rw [this, PrelaxFunctor.map₂_id, Bicategory.id_whiskerRight, Category.id_comp]

/-- The generic transport square of an event `G : W ⟶ W'` across the crossing `⟦Z ▷ W⟧`: `κ⁻` at `G`, `braidNat (𝟙 Z) G`,
and a tail square `C` for the letters after the braid (the bricks `srcAcrossBlock₂`, `srcAcrossBlockOne`,
`crossBlock₃_assoc` are its inverse at their events and tails). -/
def acrossSq (z₁ z₂ : B) {W W' Q Q' : B} (G : W ⟶ W') {s₃ : W' ⊗ (z₁ ⊗ z₂) ⟶ Q'} {t₃ : W ⊗ (z₁ ⊗ z₂) ⟶ Q} {z : Q ⟶ Q'}
    (C : (G ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ s₃ ≅ t₃ ≫ z) :
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ G)) ≫ (assocInv z₁ z₂ W' ≫ (braid (z₁ ⊗ z₂) W' ≫ s₃)) ≅
      (assocInv z₁ z₂ W ≫ (braid (z₁ ⊗ z₂) W ≫ t₃)) ≫ z :=
  compNat (slotKappaInv z₁ z₂ G) (compNat (braidNat (𝟙 (z₁ ⊗ z₂)) G) C)

/-- The transport square at a composite event is the pasting of the two squares (`slotKappaInv_comp`,
`braidNat_id_comp`, the interchange `compNat_squarePaste`). -/
theorem acrossSq_comp (z₁ z₂ : B) {W W' W'' Q Q' Q'' : B} (G₁ : W ⟶ W') (G₂ : W' ⟶ W'')
    {s₃ : W'' ⊗ (z₁ ⊗ z₂) ⟶ Q''} {s₃' : W' ⊗ (z₁ ⊗ z₂) ⟶ Q'} {t₃ : W ⊗ (z₁ ⊗ z₂) ⟶ Q} {z₁' : Q ⟶ Q'} {z₂' : Q' ⟶ Q''}
    (C₁ : (G₁ ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ s₃' ≅ t₃ ≫ z₁') (C₂ : (G₂ ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ s₃ ≅ s₃' ≫ z₂') :
    acrossSq z₁ z₂ (G₁ ≫ G₂) (whiskerRightIso (tensorRightComp G₁ G₂ (z₁ ⊗ z₂)).symm s₃ ≪≫ squarePaste C₁ C₂) =
      whiskerRightIso (tlComp₂₁ z₁ (tensorLeftComp z₂ G₁ G₂)).symm _ ≪≫
        squarePaste (acrossSq z₁ z₂ G₁ C₁) (acrossSq z₁ z₂ G₂ C₂) := by
  unfold acrossSq
  rw [slotKappaInv_comp, braidNat_id_comp]
  rw [← Iso.trans_assoc (whiskerRightIso (tlComp₂₁ z₁ (tensorLeftComp z₂ G₁ G₂)).symm _), compNat_conj_middle,
    compNat_conj_first, compNat_conj_first, ← Iso.trans_assoc (whiskerRightIso (tensorLeftComp (z₁ ⊗ z₂) G₁ G₂) _),
    ← whiskerRightIso_trans', Iso.self_symm_id, whiskerRightIso_refl', Iso.refl_trans, compNat_conj_middle,
    ← Iso.trans_assoc (whiskerRightIso (tensorRightComp G₁ G₂ (z₁ ⊗ z₂)) s₃), ← whiskerRightIso_trans',
    Iso.self_symm_id, whiskerRightIso_refl', Iso.refl_trans, compNat_squarePaste, compNat_squarePaste]

/-- The transport square is natural in the event: along `μ : G' ≅ G`, the square at `G` is the square at `G'` with the
tail transported, conjugated by `tlWhisk z₁ (tlWhisk z₂ μ)`. -/
theorem acrossSq_natural (z₁ z₂ : B) {W W' Q Q' : B} {G' G : W ⟶ W'} (μ : G' ≅ G) {s₃ : W' ⊗ (z₁ ⊗ z₂) ⟶ Q'}
    {t₃ : W ⊗ (z₁ ⊗ z₂) ⟶ Q} {z : Q ⟶ Q'} (C : (G ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ s₃ ≅ t₃ ≫ z) :
    acrossSq z₁ z₂ G C =
      whiskerRightIso (tlWhisk z₁ (tlWhisk z₂ μ)).symm _ ≪≫
        acrossSq z₁ z₂ G' (whiskerRightIso (trWhisk μ (z₁ ⊗ z₂)) s₃ ≪≫ C) := by
  unfold acrossSq
  rw [slotKappaInv_conj z₁ z₂ μ, braidNat_id_conj (z₁ ⊗ z₂) μ,
    ← Iso.trans_assoc (whiskerRightIso (tlWhisk z₁ (tlWhisk z₂ μ)).symm _), compNat_conj_middle, compNat_conj_first,
    compNat_conj_first, ← Iso.trans_assoc (whiskerRightIso (tlWhisk (z₁ ⊗ z₂) μ) _), ← whiskerRightIso_trans',
    Iso.self_symm_id, whiskerRightIso_refl', Iso.refl_trans, compNat_conj_middle]

/-- A `whiskerLeftIso` at the end of the tail comes out of the transport square (`compNat_conj_last` twice). -/
theorem acrossSq_conj_last (z₁ z₂ : B) {W W' Q Q' : B} (G : W ⟶ W') {s₃ : W' ⊗ (z₁ ⊗ z₂) ⟶ Q'} {t₃ : W ⊗ (z₁ ⊗ z₂) ⟶ Q}
    {z z' : Q ⟶ Q'} (C : (G ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ s₃ ≅ t₃ ≫ z) (e : z ≅ z') :
    acrossSq z₁ z₂ G (C ≪≫ whiskerLeftIso t₃ e) =
      acrossSq z₁ z₂ G C ≪≫ whiskerLeftIso (assocInv z₁ z₂ W ≫ (braid (z₁ ⊗ z₂) W ≫ t₃)) e := by
  unfold acrossSq
  rw [compNat_conj_last, compNat_conj_last]

section AssocBrick

variable {z₁ z₂ : B} (w₁ w₄ : B)


/-- The tail of the `assoc`-brick `crossBlock₃_assoc`. -/
def tailAssoc (v₁ v₂ : B) :
    ((𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄) ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫
        (assoc w₁ (v₁ ⊗ (v₂ ⊗ w₄)) (z₁ ⊗ z₂) ≫
          (𝟙 w₁ ⊗ₘ (assoc v₁ (v₂ ⊗ w₄) (z₁ ⊗ z₂) ≫ (𝟙 v₁ ⊗ₘ assoc v₂ w₄ (z₁ ⊗ z₂))))) ≅
      (assoc w₁ ((v₁ ⊗ v₂) ⊗ w₄) (z₁ ⊗ z₂) ≫ (𝟙 w₁ ⊗ₘ assoc (v₁ ⊗ v₂) w₄ (z₁ ⊗ z₂))) ≫
        (𝟙 w₁ ⊗ₘ assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂))) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocNat (𝟙 w₁) (assoc v₁ v₂ w₄) (𝟙 (z₁ ⊗ z₂)))
      (𝟙 w₁ ⊗ₘ (assoc v₁ (v₂ ⊗ w₄) (z₁ ⊗ z₂) ≫ (𝟙 v₁ ⊗ₘ assoc v₂ w₄ (z₁ ⊗ z₂)))) ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (assoc w₁ ((v₁ ⊗ v₂) ⊗ w₄) (z₁ ⊗ z₂))
      (tlComp₂₁ w₁ (pentagonator v₁ v₂ w₄ (z₁ ⊗ z₂)) ≪≫ (tensorLeftComp w₁ _ _).symm) ≪≫
    (α_ _ _ _).symm

variable (v₁ v₂ : B)


/-- `a_{v₁,v₂,w₄}` under `w₁` carried backwards across the block crossing `⟦Z ▷ (w₁ (v₁v₂) w₄)⟧`, which becomes
`⟦Z ▷ (w₁ v₁ v₂ w₄)⟧`: `braidNat (𝟙 Z) (U_{w₁} ⊗ a)` with `assocInvNat`, `tensorIdLeft`, `assocNat U_{w₁} a U_Z` and
the pentagonator at `(v₁, v₂, w₄, Z)` under `w₁`. -/
def crossBlock₃_assoc :
    crossBlock₃ z₁ z₂ w₁ (v₁ ⊗ v₂) w₄ ≫ (𝟙 w₁ ⊗ₘ assoc v₁ v₂ (w₄ ⊗ (z₁ ⊗ z₂))) ≅
      (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄))) ≫ crossBlock₄ z₁ z₂ w₁ v₁ v₂ w₄ :=
  Iso.refl _ ≪⊗≫ (acrossSq z₁ z₂ (𝟙 w₁ ⊗ₘ assoc v₁ v₂ w₄) (tailAssoc w₁ w₄ v₁ v₂)).symm ≪⊗≫ Iso.refl _

end AssocBrick

end

end BraidedMonoidalBicategory
end Cattrace
