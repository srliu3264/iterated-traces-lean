import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTop
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidFaces
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SortProper2
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# The sink slid over the top strand into the top-empty form (`sinkTopEmptyPast`)

G4's κ-runs spell the Σ of two sinks in two ways: the bottom form `sinkBottomPast F (sinkUnder Z E₀)` (the pair `(y₁, y₂)` at the bottom,
the rest `Z ⊗ T`, the other sink `E₀ : T ⟶ I` under `Z` with its `runit Z`), and, after the pair has slid over `Z` (`slideBlock`), the top-empty
form `tlComp₂₂Top Z (sinkTopEmptyPast F E₀)` (the pair under `Z`, `E₀` on the strands above it, `F` on the pair with nothing above). The face
`sinkTopEmptyPast_slide_core` is the conjugacy of the two spellings; it is `slideOverT_core` for the event `𝟙 Z ⊗ₘ E₀` with the unit tail
`runit Z` carried along (`sinkBottomPast_whiskerRight_runit`) and the two forms of the Σ on the slid pair identified by G4's
`CastConj.sinkTopEmptyPast_vs_bottom` (SortProper2). `heq_sinkTopEmptyPast_hom` (`sinkTopEmptyPast F E` is `Σ_{F,E}` up to casts) and
`sinkTopEmptyPast_src_eq` are the HEq rows of that identification, kept as Σ-library rows.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **`sinkTopEmptyPast F E` is `Σ_{F,E}` up to casts** (the mirror of `heq_sinkBottomPast_hom`): every factor of
`sinkTopEmptyPast_hom_eq_sigma` other than `blockInterchange F E` is a cast. -/
theorem heq_sinkTopEmptyPast_hom {y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ unitObj B) :
    HEq (sinkTopEmptyPast F E).hom (blockInterchange F E).hom := by
  rw [sinkTopEmptyPast_hom_eq_sigma]
  refine (heq_cast_comp (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _).inv _) _).trans ?_
  refine (heq_cast_comp (IsCastIso.associator _ _ _) _).trans ?_
  refine (heq_cast_comp (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_rightTwoUnitorAssocInv _ _).inv _)) _).trans ?_
  refine (heq_cast_comp (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) _).trans ?_
  refine (heq_cast_comp (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_runitNat _).inv)) _).trans ?_
  refine (heq_cast_comp (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ isCast_lunitIsoRunitUnit.inv))) _).trans ?_
  refine (heq_cast_comp (IsCastIso.associator _ _ _).inv _).trans ?_
  refine (heq_cast_comp (IsCast.whiskerRight (isCast_assocInvNat _ _ _) _) _).trans ?_
  refine (heq_cast_comp (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tensorIdLeft _ _ _)) _) _).trans ?_
  refine (heq_cast_comp (IsCastIso.associator _ _ _) _).trans ?_
  refine (heq_cast_comp (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) _).trans ?_
  refine (heq_comp_cast _ (IsCast.comp (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))
    (IsCast.comp (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_lunitNat _)))
      (IsCast.comp (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) (IsCastIso.associator _ _ _).inv)))).trans ?_
  rw [assocInv_eqToHom, lunit_eqToHom]
  exact (heq_eqToHom_whiskerLeft _ _).trans (heq_whiskerRight_eqToHom _ _)


/-- The source 1-cell of `sinkTopEmptyPast F E` is that of `sinkBottomPast F E` (the sink over the empty rest): the unit tail `runit y₂`
against `a• ⊙ (F ⊗ U_I) ⊙ L_I`, all casts. -/
theorem sinkTopEmptyPast_src_eq {y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ unitObj B) :
    (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E) ≫ runit y₂)) ≫ F =
      (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ≫ (assocInv y₁ y₂ (unitObj B) ≫ (F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) := by
  have e : F ⊗ₘ 𝟙 (unitObj B) = eqToHom (tensorObj_unit (y₁ ⊗ y₂)) ≫ F ≫ eqToHom (tensorObj_unit (unitObj B)).symm :=
    (conj_eqToHom_iff_heq _ _ (tensorObj_unit (y₁ ⊗ y₂)) (tensorObj_unit (unitObj B))).2 (heq_tensorHom_id_unit F)
  rw [id_tensorHom_comp, e, runit_eqToHom, assocInv_eqToHom, lunit_eqToHom, id_tensorHom_eqToHom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]

/-- The sink mover with the unit cast `runit Z` appended to its event is the mover whiskered by the cast (GM2 in the second slot,
`Σ_{F, R_Z}` a cast). -/
theorem sinkBottomPast_whiskerRight_runit {R Z y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ Z ⊗ unitObj B) :
    CastConj ((sinkBottomPast F E).hom ▷ runit Z) (sinkBottomPast F (E ≫ runit Z)).hom := by
  have h2 : CastConj ((blockInterchange F E).hom ▷ (𝟙 (unitObj B) ⊗ₘ runit Z)) (blockInterchange F (E ≫ runit Z)).hom :=
    (CastConj.blockInterchange_comp_right_castConj F E (runit Z)).trans
      (CastConj.comp_left (IsCast.whiskerLeft _ (isCast_blockInterchange_runit_snd F Z))
        (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.refl _)))
  have h3 : HEq ((blockInterchange F E).hom ▷ (𝟙 (unitObj B) ⊗ₘ runit Z)) ((sinkBottomPast F E).hom ▷ runit Z) :=
    heq_whiskerRight_congr (tensorObj_assoc y₁ y₂ R) (unit_tensorObj _) (unit_tensorObj Z) (heq_sink_tgt F E) (heq_sink_src F E)
      (heq_sinkBottomPast_hom F E).symm (heq_id_unit_tensorHom (runit Z))
  refine CastConj.of_heq_same ?_ (Category.assoc _ _ _)
    (((heq_sinkBottomPast_hom F (E ≫ runit Z)).trans (heq_of_castConj h2)).trans h3)
  have h₁ : (y₁ ⊗ y₂) ⊗ (Z ⊗ unitObj B) = (y₁ ⊗ y₂) ⊗ Z := by rw [tensorObj_unit]
  have h₂ : unitObj B ⊗ (Z ⊗ unitObj B) = unitObj B ⊗ Z := by rw [tensorObj_unit]
  have e : F ⊗ₘ 𝟙 (Z ⊗ unitObj B) = eqToHom h₁ ≫ (F ⊗ₘ 𝟙 Z) ≫ eqToHom h₂.symm :=
    (conj_eqToHom_iff_heq _ _ h₁ h₂).2 (heq_tensorHom_congr F (tensorObj_unit Z) (tensorObj_unit Z) (heq_id' (tensorObj_unit Z)))
  simp only [id_tensorHom_comp, runit_eqToHom, id_tensorHom_eqToHom, assocInv_eqToHom, lunit_eqToHom, e, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]

/-- **The Σ-core of a sink sliding over the top strand into the top-empty form.** The bottom form of the Σ of the pair's sink `F` with the
sink `E₀` under `Z` (`sinkUnder Z E₀`, the rest `Z ⊗ T`) is conjugate to the slide block followed by the top-empty form under `Z`
(`tlComp₂₂Top Z (sinkTopEmptyPast F E₀)`): `slideOverT_core` at the event `𝟙 Z ⊗ₘ E₀`, the unit tail carried along. -/
theorem sinkTopEmptyPast_slide_core {y₁ y₂ t₁ t₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z : B) (E₀ : t₁ ⊗ t₂ ⟶ unitObj B) :
    CastConj (slideBlock y₁ y₂ Z (t₁ ⊗ t₂) ◁ (tlComp₂₂Top Z (sinkTopEmptyPast F E₀)).hom)
      (sinkBottomPast F (sinkUnder Z E₀)).hom := by
  have S := CastConj.inv (W := whiskerLeftIso (slideBlock y₁ y₂ Z (t₁ ⊗ t₂)) (tlComp₂₂ Z (sinkBottomPast F E₀).symm))
    (e := (sinkBottomPast F (𝟙 Z ⊗ₘ E₀)).symm) (slideOverT_core F Z E₀)
  simp only [whiskerLeftIso_inv, tlComp₂₂_symm_inv, Iso.symm_inv] at S
  have hT : CastConj (tlComp₂₂ Z (sinkBottomPast F E₀)).hom (tlComp₂₂ Z (sinkTopEmptyPast F E₀)).hom :=
    CastConj.tlComp₂₂_congr Z (CastConj.sinkTopEmptyPast_vs_bottom F E₀)
  simp only [tlComp₂₂Top, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  refine CastConj.trans (sinkBottomPast_whiskerRight_runit F (𝟙 Z ⊗ₘ E₀)) ?_
  refine CastConj.trans (S.whiskerRight _) ?_
  refine CastConj.trans ((hT.symm.whiskerLeft _).whiskerRight _) ?_
  refine CastConj.trans (CastConj.whiskerLeft_whiskerRight _ _ _) ?_
  refine CastConj.whiskerLeft _ ?_
  exact CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right (CastConj.refl _) (IsCastIso.associator _ _ _))

end Cattrace.MonoidalBicategory
