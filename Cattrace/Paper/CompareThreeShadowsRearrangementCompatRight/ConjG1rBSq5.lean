import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSq1
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core2
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TransportCast

/-!
# `ConjG1rBSq5`: the slot-pass square of step 21 of `rcR_conjG1rB` (G3 RESIDUE_R, 2026-10-31)

Step 21: the content `Zs` passes the crossing letter `G1` (`slotPast Z G`, under the nest `A, d*, A`) against its four events passing
it in turn. `G1` is a braid word, so the slot move and the four events' moves are all casts (QS.2/QS.3: the slot move is `Σ_{Z, G}` with
unit/associativity glue, the events' moves are `Word.transport`s and `sinkBottomPast`/`srcBottomPast` at a braid letter): the square is
`rcR_cj_of_casts` with the words' 1-cell equation — the slot-move statement `slotPast_four` is NOT needed for this step.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The letter `G1` (`c1`'s crossing on the rest `d* ⊗ (d* ⊗ A)`) as a `Word`. -/
abbrev rcR_cjB_wG1 (d : TwoDualizableData A) :=
  Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))
    (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))

/-- The slot move `slotPast` at the content and the crossing letter `G1` is a cast (QS.2/QS.3: `Σ_{Z, G}` at a braid word). -/
theorem rcR_cjB_isCast_slotPastG (d : TwoDualizableData A) :
    IsCastIso (slotPast (pentRZ0 d) (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))) := by
  unfold slotPast
  try simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso]
  kit_closure

/-- Step 21 of `g1rB` (the content passes the crossing `G1`) is a cast. -/
theorem rcR_cjB_isCast_step21 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (g1rBStep21 d M N P (pentRZ0 d)) := by
  unfold g1rBStep21
  show IsCast _
  simp only [whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  repeat refine IsCast.whiskerLeft _ ?_
  refine IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.comp (IsCast.whiskerRight ?_ _) (IsCastIso.associator _ _ _))
  exact isCast_tlComp₂₂_of _ _ (isCast_tlComp₂₂_of _ _ (isCast_tlComp₂₂_of _ _ (rcR_cjB_isCast_slotPastG d)))

/-- Step 27 of the replay (`b` passes `G1`: a transport) is a cast. -/
theorem rcR_cjB_isCast_step27 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRg1rBOpStep27 d M N P) := by
  unfold rcRg1rBOpStep27
  show IsCast _
  simp only [whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  repeat refine IsCast.whiskerLeft _ ?_
  refine IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.comp (IsCast.whiskerRight ?_ _) (IsCastIso.associator _ _ _))
  exact isCast_tlComp₂₂_of _ _ (isCast_tlComp₂₂_of _ _ (isCast_tlComp₂₂_of _ _ (by unfold rcRg1rBOpAux4; exact Word.transport_isCast _ _)))

/-- Step 28 of the replay (`E_6` passes `G1`: a sink at a braid letter) is a cast. -/
theorem rcR_cjB_isCast_step28 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRg1rBOpStep28 d M N P) := by
  unfold rcRg1rBOpStep28
  show IsCast _
  simp only [whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  repeat refine IsCast.whiskerLeft _ ?_
  refine IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.comp (IsCast.whiskerRight ?_ _) (IsCastIso.associator _ _ _))
  exact isCast_tlComp₂₂_of _ _ (isCast_tlComp₂₂_of _ _ (isCast_tlComp₂₂_of _ _ (isCast_sinkBottomPast_braid d.ev (rcR_cjB_wG1 d))))

/-- Step 29 of the replay (`E*_y` passes `G1`: a source at a braid letter) is a cast. -/
theorem rcR_cjB_isCast_step29 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRg1rBOpStep29 d M N P) := by
  unfold rcRg1rBOpStep29
  show IsCast _
  simp only [whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  repeat refine IsCast.whiskerLeft _ ?_
  refine IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.comp (IsCast.whiskerRight ?_ _) (IsCastIso.associator _ _ _))
  exact isCast_tlComp₂₂_of _ _ (isCast_tlComp₂₂_of _ _ (isCast_tlComp₂₂_of _ _ (isCast_srcBottomPast_braid d.evDual (rcR_cjB_wG1 d))))

/-- Step 30 of the replay (`b'` passes `G1`: a transport) is a cast. -/
theorem rcR_cjB_isCast_step30 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRg1rBOpStep30 d M N P) := by
  unfold rcRg1rBOpStep30
  show IsCast _
  simp only [whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  repeat refine IsCast.whiskerLeft _ ?_
  refine IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.comp (IsCast.whiskerRight ?_ _) (IsCastIso.associator _ _ _))
  exact isCast_tlComp₂₂_of _ _ (isCast_tlComp₂₂_of _ _ (isCast_tlComp₂₂_of _ _ (by unfold rcRg1rBOpAux5; exact Word.transport_isCast _ _)))

/-- The opened word 26 is the slotted word 20 at `pentRZ0 d` (the content's letter against its four events). -/
theorem rcR_cjB_word26_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRg1rBOpWord26 d M N P = g1rBWord20 d M N P (pentRZ0 d) := by
  unfold rcRg1rBOpWord26 g1rBWord20
  rw [rcR_cjB_Zeq3 d]
  simp only [Category.assoc]

/-- Step 21 of `g1rB` against steps 27–30 of the replay: casts on both sides. -/
theorem rcR_cjB_sq21 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep21 d M N P (pentRZ0 d)).hom
      ((rcRg1rBOpStep27 d M N P).hom ≫ ((rcRg1rBOpStep28 d M N P).hom ≫ ((rcRg1rBOpStep29 d M N P).hom ≫ (rcRg1rBOpStep30 d M N P).hom))) :=
  rcR_cj_of_casts (rcR_cjB_isCast_step21 d M N P)
    (IsCast.comp (rcR_cjB_isCast_step27 d M N P) (IsCast.comp (rcR_cjB_isCast_step28 d M N P)
      (IsCast.comp (rcR_cjB_isCast_step29 d M N P) (rcR_cjB_isCast_step30 d M N P))))
    (rcR_cjB_word26_eq d M N P)

end TwoDualizableData

end Cattrace
