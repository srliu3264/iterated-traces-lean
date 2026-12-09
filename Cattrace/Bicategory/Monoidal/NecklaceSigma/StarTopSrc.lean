import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidFaces
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools

/-!
# The Σ-commutation library, part 9: a source crossing a strand (`star_top_src`)
(G1 hand, 2026-10-31; the TOP-src heads of the jump steps, G4's Σ hand's verdict STARTOPSRC_VERDICT.md.) A source `S : 𝟙 ⟶ z₁ ⊗ z₂`
inserted at the top of a strand `w` and moved past a partner letter `k : R ⟶ R'` on the strands above, on the two sides of the
crossing by which the source's pair jumps under `w`: on the A side the source sits one strand deeper (`tlComp₂₂ w (srcBottomPast S k)`),
on the B side the inert strand `w` is absorbed into the partner (`srcBottomPast S (𝟙 w ⊗ₘ k)`) and the crossing
`a• ⊙ a• ⊙ (b_{z₁ ⊗ z₂, w} ⊗ 𝟙 R') ⊙ a ⊙ (𝟙 w ⊗ a)` follows. The two cells are conjugate by casts up to that crossing: `star_core_g`
with the SOURCE as the slot (`g₁ = S ⊗ₘ 𝟙 w`, `g₂ = S`), the jumped strand as the A-side nest `[w]`, the crossings `b_{𝟙, w}`
(a cast) and `b_{z₁ ⊗ z₂, w}`, the slide `braid_natural_id_snd S`, the rows of §7 of BraidSlide (`heq_srcBottom_*`,
`heq_srcBottomPast_inv`) and `braidSlide_rows_of_partner`. The insertion twin `star_top_src_ins`: the partner is a unit-born
insertion `runitInv w ≫ (𝟙 w ⊗ ε)` on the strand `w` itself; the A side is then `srcEmptyPast ε S` under `w`, conjugated by the
engine's `α_ ≪≫ whiskerLeftIso (runitInv w) − ≪≫ α_.symm`, and the B side `srcBottomPast S` at the insertion (`braidSlide_rows_insertion`).
Both are stated under a common prefix list `P` of strands below.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ## §1 Bookkeeping of the depth wrappers -/

/-- `nestComp₂₂` commutes with `symm` (`tlComp₂₂_symm` strand by strand). -/
theorem nestComp₂₂_symm (P : List B) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    (σ : a ≫ b ≅ a' ≫ b') : nestComp₂₂ P σ.symm = (nestComp₂₂ P σ).symm := by
  induction P with
  | nil => rfl
  | cons x xs ih => simp only [nestComp₂₂, ih, tlComp₂₂_symm]

/-- The identity nested under strands is the identity (`id_tensorHom_id` strand by strand). -/
theorem nestHom_id (P : List B) (X : B) : nestHom P (𝟙 X) = 𝟙 (nestObj P X) := by
  induction P with
  | nil => rfl
  | cons x xs ih => simp only [nestHom, nestObj, ih, id_tensorHom_id]

/-- **A conjugation inside the depth wrapper comes out as a whisker**: the engine's `α_ ≪≫ whiskerLeftIso u X ≪≫ α_.symm` nested under
`P` is conjugate to `nestHom P u ◁ (nestComp₂₂ P X).hom` (`tlComp₂₂_whiskerLeft_lift` strand by strand; the associators casts). -/
theorem nestComp₂₂_conj_whiskerLeft (P : List B) {Y Y₀ Z Z' W : B} (u : Y ⟶ Y₀) {a : Y₀ ⟶ Z} {b : Z ⟶ W} {a' : Y₀ ⟶ Z'}
    {b' : Z' ⟶ W} (X : a ≫ b ≅ a' ≫ b') :
    CastConj (nestComp₂₂ P (α_ u a b ≪≫ whiskerLeftIso u X ≪≫ (α_ u a' b').symm)).hom (nestHom P u ◁ (nestComp₂₂ P X).hom) := by
  induction P with
  | nil =>
    simp only [nestComp₂₂, nestHom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    exact (CastConj.comp_left (IsCastIso.associator _ _ _)
      (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _).inv)).symm
  | cons x xs ih => exact CastConj.tlComp₂₂_whiskerLeft_lift x (nestHom xs u) ih

/-- The crossing by which a pair `z₁ ⊗ z₂` jumps under the strand `w` with the rest `R` above (`jumpUnderStrand`'s letter) is the flat braid
`b_{z₁ ⊗ z₂, w} ⊗ 𝟙 R` (the associators casts). -/
theorem heq_jumpCross_braid (z₁ z₂ w R : B) :
    HEq (assocInv z₁ z₂ (w ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w R ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R) ≫ assoc w (z₁ ⊗ z₂) R ≫
        (𝟙 w ⊗ₘ assoc z₁ z₂ R))
      (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R) := by
  have h₁ : z₁ ⊗ (z₂ ⊗ (w ⊗ R)) = ((z₁ ⊗ z₂) ⊗ w) ⊗ R := by simp only [tensorObj_assoc]
  have h₂ : (w ⊗ (z₁ ⊗ z₂)) ⊗ R = w ⊗ (z₁ ⊗ (z₂ ⊗ R)) := by simp only [tensorObj_assoc]
  have e : assocInv z₁ z₂ (w ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w R ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R) ≫ assoc w (z₁ ⊗ z₂) R ≫
      (𝟙 w ⊗ₘ assoc z₁ z₂ R) = eqToHom h₁ ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R) ≫ eqToHom h₂ := by
    simp only [assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans, eqToHom_trans_assoc]
  rw [e]; exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-! ## §2 The plain variant: a partner letter on the strands above -/

/-- **`star_top_src`**: the κ-square of a source `S : 𝟙 ⟶ z₁ ⊗ z₂` moved past the partner `k : R ⟶ R'` on the strands above, on the two
sides of its jump under the strand `w`, under the common prefix `P`: the A side's cell (the source one strand deeper, partner `k`) is
conjugate to the B side's cell (the inert strand absorbed into the partner `𝟙 w ⊗ k`) followed by the crossing with the rest `R'`.
`star_core_g` with the source as the slot (`g₁ = S ⊗ₘ 𝟙 w`, `g₂ = S`, nests `[]` and `[w]`), the crossings `b_{𝟙, w}` and `b_{z₁ ⊗ z₂, w}`
(`braid_natural_id_snd S`, QS.3), the §7 rows and `braidSlide_rows_of_partner`; the B-side crossing letter `c₁e = 𝟙` (a cast) is dropped. -/
theorem star_top_src (P : List B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (w : B) {R R' : B} (k : R ⟶ R') :
    CastConj (nestComp₂₂ P (tlComp₂₂ w (srcBottomPast S k))).hom
      ((nestComp₂₂ P (srcBottomPast S (𝟙 w ⊗ₘ k))).hom ▷
        nestHom P (assocInv z₁ z₂ (w ⊗ R') ≫ assocInv (z₁ ⊗ z₂) w R' ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R') ≫ assoc w (z₁ ⊗ z₂) R' ≫
          (𝟙 w ⊗ₘ assoc z₁ z₂ R'))) := by
  have rows := braidSlide_rows_of_partner S k (M := w) (R := w ⊗ R) (R' := w ⊗ R') rfl rfl (𝟙 w ⊗ₘ k) HEq.rfl
  obtain ⟨hb, eb⟩ := IsCastHom.braid_unit_fst w
  have hX : (unitObj B ⊗ w) ⊗ R = w ⊗ R := by simp only [unit_tensorObj]
  have hY : (w ⊗ unitObj B) ⊗ R = w ⊗ R := by simp only [tensorObj_unit]
  have hc : eqToHom hX.symm ≫ (braid (unitObj B) w ⊗ₘ 𝟙 R) ≫ eqToHom hY = 𝟙 (w ⊗ R) := by
    rw [eb, eqToHom_tensorHom_id]; simp only [eqToHom_trans, eqToHom_refl]
  have star := star_core_g P [] [w] (S ⊗ₘ 𝟙 w) S k (braid (unitObj B) w) (braid (z₁ ⊗ z₂) w)
    (by simp only [nestHom]; exact braid_natural_id_snd S) (isCast_blockInterchange_braid_fst k)
    (isCast_blockInterchange_braid_fst k)
    (srcBottomPast S (𝟙 w ⊗ₘ k)).symm (by simp only [unit_tensorObj]) (by simp only [tensorObj_assoc])
    ((heq_srcBottom_tgt S (𝟙 w ⊗ₘ k)).symm.trans rows.2.1) ((heq_srcBottom_src S (𝟙 w ⊗ₘ k)).symm.trans rows.2.2)
    ((heq_srcBottomPast_inv S (𝟙 w ⊗ₘ k)).trans (interchanger_tensorHom_id_id_tensorHom_heq S w k).symm)
    (srcBottomPast S k).symm (by simp only [unit_tensorObj]) (by simp only [tensorObj_assoc])
    (heq_srcBottom_tgt S k).symm (heq_srcBottom_src S k).symm (heq_srcBottomPast_inv S k)
    (𝟙 (w ⊗ R)) (heq_of_eq_conj hX hY hc.symm).symm
    _ (heq_jumpCross_braid z₁ z₂ w R')
  simp only [nestComp₂₂, nestHom, nestComp₂₂_symm, tlComp₂₂_symm, Iso.symm_hom] at star
  have star' := CastConj.inv (W := (whiskerRightIso (nestComp₂₂ P (srcBottomPast S (𝟙 w ⊗ₘ k))) _).symm)
    (e := (whiskerLeftIso (nestHom P (𝟙 (w ⊗ R))) (nestComp₂₂ P (tlComp₂₂ w (srcBottomPast S k)))).symm)
    (by simpa only [Iso.symm_hom, whiskerRightIso_inv, whiskerLeftIso_inv] using star)
  simp only [Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom] at star'
  have hnest : CastConj (nestHom P (𝟙 (w ⊗ R)) ◁ (nestComp₂₂ P (tlComp₂₂ w (srcBottomPast S k))).hom)
      (nestComp₂₂ P (tlComp₂₂ w (srcBottomPast S k))).hom := by
    rw [nestHom_id]; exact CastConj.id_whiskerLeft_castConj _
  exact CastConj.trans star'.symm hnest.symm

/-! ## §3 The insertion variant: the partner a unit-born insertion on the jumped strand itself -/

/-- `star_top_src` with the partner the unit-born insertion `runitInv w ≫ (𝟙 w ⊗ ε)` on the strand `w` itself: the A side is then the
swap of the two sources `srcEmptyPast ε S` under `w`, whiskered by `runitInv w` (the engine's `whiskerLeftIso (runitInv w)` wrapper, here
as the whisker of the depth wrapper); the B side `srcBottomPast S` at the insertion (`braidSlide_rows_insertion`). -/
theorem star_top_src_ins_whisker (P : List B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (w : B) {E : B} (ε : unitObj B ⟶ E) :
    CastConj (nestHom P (runitInv w) ◁ (nestComp₂₂ P (tlComp₂₂ w (srcEmptyPast ε S))).hom)
      ((nestComp₂₂ P (srcBottomPast S (runitInv w ≫ (𝟙 w ⊗ₘ ε)))).hom ▷
        nestHom P (assocInv z₁ z₂ (w ⊗ E) ≫ assocInv (z₁ ⊗ z₂) w E ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 E) ≫ assoc w (z₁ ⊗ z₂) E ≫
          (𝟙 w ⊗ₘ assoc z₁ z₂ E))) := by
  have rows := braidSlide_rows_insertion [] S w ε
  have r1 := rows.1
  rw [blockInterchange_inv_eq_interchanger_hom] at r1
  obtain ⟨hb, eb⟩ := IsCastHom.braid_unit_fst w
  have hX : (unitObj B ⊗ w) ⊗ unitObj B = w := by simp only [unit_tensorObj, tensorObj_unit]
  have hY : (w ⊗ unitObj B) ⊗ unitObj B = w ⊗ unitObj B := by simp only [tensorObj_unit]
  have hc : eqToHom hX.symm ≫ (braid (unitObj B) w ⊗ₘ 𝟙 (unitObj B)) ≫ eqToHom hY = runitInv w := by
    rw [eb, eqToHom_tensorHom_id, runitInv_eqToHom]; simp only [eqToHom_trans]
  have star := star_core_g P [] [w] (S ⊗ₘ 𝟙 w) S ε (braid (unitObj B) w) (braid (z₁ ⊗ z₂) w)
    (by simp only [nestHom]; exact braid_natural_id_snd S) (isCast_blockInterchange_braid_fst ε)
    (isCast_blockInterchange_braid_fst ε)
    (srcBottomPast S (runitInv w ≫ (𝟙 w ⊗ₘ ε))).symm (by simp only [unit_tensorObj, tensorObj_unit])
    (by simp only [tensorObj_assoc])
    ((heq_srcBottom_tgt S _).symm.trans rows.2.1) ((heq_srcBottom_src S _).symm.trans rows.2.2)
    ((heq_srcBottomPast_inv S _).trans r1)
    (srcEmptyPast ε S).symm (by simp only [unit_tensorObj]) (by simp only [tensorObj_assoc])
    (heq_srcEmpty_tgt ε S).symm (heq_srcEmpty_src ε S).symm (heq_srcEmptyPast_inv ε S)
    (runitInv w) (heq_of_eq_conj hX hY hc.symm).symm
    _ (heq_jumpCross_braid z₁ z₂ w E)
  simp only [nestComp₂₂, nestHom, nestComp₂₂_symm, tlComp₂₂_symm, Iso.symm_hom] at star
  have star' := CastConj.inv (W := (whiskerRightIso (nestComp₂₂ P (srcBottomPast S (runitInv w ≫ (𝟙 w ⊗ₘ ε)))) _).symm)
    (e := (whiskerLeftIso (nestHom P (runitInv w)) (nestComp₂₂ P (tlComp₂₂ w (srcEmptyPast ε S)))).symm)
    (by simpa only [Iso.symm_hom, whiskerRightIso_inv, whiskerLeftIso_inv] using star)
  simpa only [Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom] using star'.symm

/-- **`star_top_src_ins`**: the insertion variant in the engine's spelling — the A side's cell `α_ ≪≫ whiskerLeftIso (runitInv w)
(tlComp₂₂ w (srcEmptyPast ε S)) ≪≫ α_.symm` nested under `P` (`nestComp₂₂_conj_whiskerLeft`). -/
theorem star_top_src_ins (P : List B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (w : B) {E : B} (ε : unitObj B ⟶ E) :
    CastConj (nestComp₂₂ P (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv w) (tlComp₂₂ w (srcEmptyPast ε S)) ≪≫ (α_ _ _ _).symm)).hom
      ((nestComp₂₂ P (srcBottomPast S (runitInv w ≫ (𝟙 w ⊗ₘ ε)))).hom ▷
        nestHom P (assocInv z₁ z₂ (w ⊗ E) ≫ assocInv (z₁ ⊗ z₂) w E ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 E) ≫ assoc w (z₁ ⊗ z₂) E ≫
          (𝟙 w ⊗ₘ assoc z₁ z₂ E))) :=
  CastConj.trans (star_top_src_ins_whisker P S w ε)
    (nestComp₂₂_conj_whiskerLeft P (runitInv w) (tlComp₂₂ w (srcEmptyPast ε S)))

end Cattrace.MonoidalBicategory
