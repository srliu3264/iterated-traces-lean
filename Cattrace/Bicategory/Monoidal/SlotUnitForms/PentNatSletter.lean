import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpSquares
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossNat

/-!
# The pentagonator's naturality at a letter, in the `a•`-form

A 1-cell letter `f : X ⟶ X'` crossing the associators of three rests `r`, `Y`, `T`: the modification axiom of the pentagonator
`π` at `(f, U_r, U_Y, U_T)` (`pentagonator_naturality`), rewritten for the pentagon with every letter inverted (the interface
cell `st_pent`, `pentMate₃` with the unit `assocUnitWhisk` removed) and for the `a•`-naturalities `assocInvNat` of the letters with
their unit constraints `tensorIdRight` — the form in which the hand stages read it. Everything is under `[MonoidalBicategory B]`.

* `st_pent X Y Z W`: the interface cell, one definition for G2, G3 (`sinkTop_core`'s `st_F`) and G4 (`lowerOpen_srcBlock`'s `sh_S`,
  `sh_pent := st_pent`).
* The squares of the letter: `pentNatSletter_N1`, `_N2` (through `a•_{X,r⊗Y,T}`, `a•_{X,r,Y} ⊗ U_T`), `_M1`, `_M2`, `_M3`
  (through `U_X ⊗ a_{r,Y,T}`, `a•_{X,r,Y⊗T}`, `a•_{X⊗r,Y,T}`), and forwards `_K`, `_A2`, `_B1`, `_B2` (through `a_{X,r,Y} ⊗ U_T`,
  `a_{X,r⊗Y,T}`, `a_{X⊗r,Y,T}`, `a_{X,r,Y⊗T}`).
* `pentNatSletter_src_eq`, `pentNatSletter_tgt_eq`: `pentSrcNat`/`pentTgtNat` at `(f, U, U, U)` in these square forms (the generic
  twins of JumpSquares' `sletterIII_src_eq`, `sletterIII_tgt_eq`).
* The modification axioms at `(f, U_r, U_Y, U_T)`: of the pentagonator in square form (`pentNatSletter_pent_isModif`), of
  `pentMate₁` and `pentMate₃` (`pentNatSletter_pentMate₁_isModif`, `pentNatSletter_pentMate₃_isModif`, pasted from the axioms of
  the units and counits of `a` and their whiskerings), and of `st_pent` (`pentNatSletter_isModif`).
* The law `pentNat_sletter_aInv f r Y T` in the frozen `⊗≫` form (G2/G3/G4's `st_F_generic`).

The pastings use `IsModif.trans`, `IsModif.bicategoricalIsoComp`, `IsModif.whiskerLeft/whiskerRight`, `IsModif.preWhisker/postWhisker`,
`IsModif.congr_sq`, `compNat_conj_middle`, `compNat_cancel_mid`; the coherence between the pieces is `bicategory`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

noncomputable section

/-- **The interface cell: the pentagonator with every letter inverted** (G4's `sh_pent`, same body):
`a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ U_W) ≅ (U_X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W} ⊙ a•_{X⊗Y,Z,W}` — `pentMate₃ X Y Z W` backwards, its last
letter `a_{X,Y,Z} ⊗ U_W` cancelled against `a•_{X,Y,Z} ⊗ U_W` by `assocUnitWhisk`. -/
def st_pent (X Y Z W : B) :
    assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≅
      (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W :=
  whiskerRightIso (pentMate₃ X Y Z W).symm (assocInv X Y Z ⊗ₘ 𝟙 W) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) (assocUnitWhisk X Y Z W).symm ≪⊗≫
    Iso.refl ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W)

section Letter

variable {X X' : B} (f : X ⟶ X') (r Y T : B)

/-- The `f` letter through `a•_{·,r⊗Y,T}`: `assocInvNat f U_{r⊗Y} U_T` with the unit constraint `tensorIdRight f (r⊗Y) T`. -/
def pentNatSletter_N1 : (f ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ≫ assocInv X' (r ⊗ Y) T ≅ assocInv X (r ⊗ Y) T ≫ ((f ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) :=
  whiskerRightIso (tensorIdRight f (r ⊗ Y) T).symm _ ≪≫ assocInvNat f (𝟙 (r ⊗ Y)) (𝟙 T)

/-- The `f` letter through `a•_{·,r,Y} ⊗ U_T`: `assocInvNat f U_r U_Y` under `− ⊗ U_T`, entered through the unit constraint
`tensorIdRight f r Y` (whiskered). -/
def pentNatSletter_N2 : ((f ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ≫ (assocInv X' r Y ⊗ₘ 𝟙 T) ≅
    (assocInv X r Y ⊗ₘ 𝟙 T) ≫ (((f ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) :=
  whiskerRightIso (trWhisk (tensorIdRight f r Y) T).symm (assocInv X' r Y ⊗ₘ 𝟙 T) ≪≫
    whiskerNatRight (assocInvNat f (𝟙 r) (𝟙 Y)) (𝟙 T)

/-- The `f` letter through `U ⊗ a_{r,Y,T}`: the interchange. -/
def pentNatSletter_M1 : (f ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ≫ (𝟙 X' ⊗ₘ (assoc r Y T)) ≅ (𝟙 X ⊗ₘ (assoc r Y T)) ≫ (f ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) :=
  (blockInterchange f (assoc r Y T)).symm

/-- The `f` letter through `a•_{·,r,Y⊗T}`. -/
def pentNatSletter_M2 : (f ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) ≫ assocInv X' r (Y ⊗ T) ≅ assocInv X r (Y ⊗ T) ≫ ((f ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 (Y ⊗ T)) :=
  whiskerRightIso (tensorIdRight f r (Y ⊗ T)).symm _ ≪≫ assocInvNat f (𝟙 r) (𝟙 (Y ⊗ T))

/-- The `f ⊗ U_r` letter through `a•_{·⊗r,Y,T}`. -/
def pentNatSletter_M3 : ((f ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assocInv (X' ⊗ r) Y T ≅
    assocInv (X ⊗ r) Y T ≫ (((f ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) :=
  whiskerRightIso (tensorIdRight (f ⊗ₘ 𝟙 r) Y T).symm _ ≪≫ assocInvNat (f ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T)

/-- The `f` letter through `a_{·,r,Y} ⊗ U_T` (forwards), ending at the mover of `pentNatSletter_N2`. -/
def pentNatSletter_K : (((f ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc X' r Y ⊗ₘ 𝟙 T) ≅
    (assoc X r Y ⊗ₘ 𝟙 T) ≫ ((f ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) :=
  whiskerNatRight (assocNat f (𝟙 r) (𝟙 Y)) (𝟙 T) ≪≫ whiskerLeftIso (assoc X r Y ⊗ₘ 𝟙 T) (trWhisk (tensorIdRight f r Y) T)

/-- The `f` letter through `a_{·,r⊗Y,T}` (forwards). -/
def pentNatSletter_A2 : ((f ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc X' (r ⊗ Y) T ≅ assoc X (r ⊗ Y) T ≫ (f ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) :=
  assocNat f (𝟙 (r ⊗ Y)) (𝟙 T) ≪≫ whiskerLeftIso (assoc X (r ⊗ Y) T) (tensorIdRight f (r ⊗ Y) T)

/-- The `f ⊗ U_r` letter through `a_{·⊗r,Y,T}` (forwards). -/
def pentNatSletter_B1 : (((f ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ assoc (X' ⊗ r) Y T ≅
    assoc (X ⊗ r) Y T ≫ ((f ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 (Y ⊗ T)) :=
  assocNat (f ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T) ≪≫ whiskerLeftIso (assoc (X ⊗ r) Y T) (tensorIdRight (f ⊗ₘ 𝟙 r) Y T)

/-- The `f` letter through `a_{·,r,Y⊗T}` (forwards). -/
def pentNatSletter_B2 : ((f ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc X' r (Y ⊗ T) ≅ assoc X r (Y ⊗ T) ≫ (f ⊗ₘ 𝟙 (r ⊗ (Y ⊗ T))) :=
  assocNat f (𝟙 r) (𝟙 (Y ⊗ T)) ≪≫ whiskerLeftIso (assoc X r (Y ⊗ T)) (tensorIdRight f r (Y ⊗ T))



/-- **The source side of the pentagonator's naturality at `(f, U_r, U_Y, U_T)` in square form** (the generic twin of
JumpSquares' `sletterIII_src_eq`): `whiskerNatRight (assocNat f U_r U_Y) U_T`, then `assocNat f U_{r⊗Y} U_T` with the unit
constraints `tensorIdRight f r Y` (whiskered) and `tensorIdRight f (r⊗Y) T`, then `blockInterchange f a_{r,Y,T}`, pasted, is `pentSrcNat`
followed by the unit constraint of the carried letter. -/
theorem pentNatSletter_src_eq :
    compNat (whiskerNatRight (assocNat f (𝟙 r) (𝟙 Y)) (𝟙 T))
        (compNat (whiskerLeftIso (assoc X (r ⊗ Y) T) (tensorIdRight f (r ⊗ Y) T).symm ≪≫
            (assocNat f (𝟙 (r ⊗ Y)) (𝟙 T)).symm ≪≫
            whiskerRightIso (trWhisk (tensorIdRight f r Y).symm T) (assoc X' (r ⊗ Y) T)).symm
          (blockInterchange f (assoc r Y T)).symm) =
      pentSrcNat f (𝟙 r) (𝟙 Y) (𝟙 T) ≪≫ whiskerLeftIso (pentSrc X r Y T)
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f)
          (tlWhisk r ((tensorFun B).mapId (Y, T)) ≪≫ (tensorFun B).mapId (r, Y ⊗ T)))) := by
  have eP : (whiskerLeftIso (assoc X (r ⊗ Y) T) (tensorIdRight f (r ⊗ Y) T).symm ≪≫
        (assocNat f (𝟙 (r ⊗ Y)) (𝟙 T)).symm ≪≫
        whiskerRightIso (trWhisk (tensorIdRight f r Y).symm T) (assoc X' (r ⊗ Y) T)).symm =
      assocNat f (𝟙 r ⊗ₘ 𝟙 Y) (𝟙 T) ≪≫ whiskerLeftIso (assoc X (r ⊗ Y) T)
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f)
          (tensorIdLeft r Y (𝟙 T) ≪≫ (tensorFun B).mapId (r ⊗ Y, T)))) := by
    rw [map₂Iso_refl_prod_trans, whiskerLeftIso_trans', ← Iso.trans_assoc (assocNat f (𝟙 r ⊗ₘ 𝟙 Y) (𝟙 T)),
      ← assocNat_tensorIdLeft_second]
    ext
    simp [trWhisk, tensorIdRight]
  have hsym : (tensorFun B).map₂Iso (Iso.prod (Iso.refl f)
        (tlWhisk r ((tensorFun B).mapId (Y, T)) ≪≫ (tensorFun B).mapId (r, Y ⊗ T)).symm :
          (f ×ₘ 𝟙 (r ⊗ (Y ⊗ T))) ≅ (f ×ₘ (𝟙 r ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T)))) =
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f)
        (tlWhisk r ((tensorFun B).mapId (Y, T)) ≪≫ (tensorFun B).mapId (r, Y ⊗ T)) :
          (f ×ₘ (𝟙 r ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T))) ≅ (f ×ₘ 𝟙 (r ⊗ (Y ⊗ T))))).symm := Iso.ext rfl
  rw [eP, compNat_conj_middle, pentSrcNat, compNat_whiskerLeft, compNat_whiskerLeft, whiskerNatLeft_assocNat_id, hsym]
  simp only [Iso.trans_assoc]
  rw [whiskerLeftIso_symm_self, Iso.trans_refl]

/-- **The target side of the pentagonator's naturality at `(f, U_r, U_Y, U_T)` in square form** (the generic twin of
JumpSquares' `sletterIII_tgt_eq`): `f ⊗ U_r` across `a_{·⊗r,Y,T}` (`sqLeft` backwards), then `assocNat f U_r U_{Y⊗T}` with
`tensorIdRight f r (Y⊗T)`, pasted, is `pentTgtNat` followed by the unit constraint of the carried letter. -/
theorem pentNatSletter_tgt_eq :
    compNat (sqLeft Y T (f ⊗ₘ 𝟙 r)).symm
        (assocNat f (𝟙 r) (𝟙 (Y ⊗ T)) ≪≫
          whiskerLeftIso (assoc X r (Y ⊗ T)) (tensorIdRight f r (Y ⊗ T))) =
      pentTgtNat f (𝟙 r) (𝟙 Y) (𝟙 T) ≪≫ whiskerLeftIso (pentTgt X r Y T)
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f)
          (tlWhisk r ((tensorFun B).mapId (Y, T)) ≪≫ (tensorFun B).mapId (r, Y ⊗ T)))) := by
  rw [sqLeft_symm_eq, compNat_conj_middle, ← Iso.trans_assoc, assocNat_tensorIdRight_third, pentTgtNat,
    compNat_whiskerLeft, Iso.trans_assoc, ← whiskerLeftIso_trans']
  simp only [tensorIdRight]
  rw [← map₂Iso_refl_prod_trans]

/-- **The pentagonator modification at `(f, U_r, U_Y, U_T)` in the square forms of `sh_S`**: `pentagonator_isModif`
with `pentNatSletter_src_eq`, `pentNatSletter_tgt_eq` (JumpSquares). -/
theorem pentNatSletter_pent_isModif :
    IsModif (compNat (pentNatSletter_K f r Y T) (compNat (pentNatSletter_A2 f r Y T) (pentNatSletter_M1 f r Y T)))
      (compNat (pentNatSletter_B1 f r Y T) (pentNatSletter_B2 f r Y T))
      (pentagonator X' r Y T).hom (pentagonator X r Y T).hom := by
  have h := IsModif.postWhisker (pentagonator_isModif f (𝟙 r) (𝟙 Y) (𝟙 T)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f)
    (tlWhisk r ((tensorFun B).mapId (Y, T)) ≪≫ (tensorFun B).mapId (r, Y ⊗ T))))
  refine IsModif.congr_sq h ?_ ?_
  · rw [← pentNatSletter_src_eq, pentNatSletter_K, compNat_conj_middle]
    ext
    simp only [compNat_hom, pentNatSletter_A2, pentNatSletter_M1, trWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
      whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory
  · rw [← pentNatSletter_tgt_eq, sqLeft_symm_eq]
    rfl


/-- **The modification axiom of `pentMate₁` at `(f, U_r, U_Y, U_T)`**: mover `f ⊗ U_{(r⊗Y)⊗T}` before `U ⊗ a_{r,Y,T}`,
`f ⊗ U_{r⊗(Y⊗T)}` after; the counit `ε_{·,r⊗Y,T}`, the whiskered counit of `a_{·,r,Y}` and the pentagonator, pasted. -/
theorem pentNatSletter_pentMate₁_isModif :
    IsModif (pentNatSletter_M1 f r Y T)
      (compNat (pentNatSletter_N1 f r Y T)
        (compNat (pentNatSletter_N2 f r Y T) (compNat (pentNatSletter_B1 f r Y T) (pentNatSletter_B2 f r Y T))))
      (pentMate₁ X' r Y T).hom (pentMate₁ X r Y T).hom := by
  have hε : IsModif (idNat (f ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T))) (compNat (pentNatSletter_N1 f r Y T) (pentNatSletter_A2 f r Y T))
      (assocCounit X' (r ⊗ Y) T).inv (assocCounit X (r ⊗ Y) T).inv := by
    have h0 := IsModif.symm (θ := assocCounit X' (r ⊗ Y) T) (θ' := assocCounit X (r ⊗ Y) T)
      (assocCounit_isModif f (𝟙 (r ⊗ Y)) (𝟙 T))
    have h1 := IsModif.postWhisker (IsModif.preWhisker h0 (tensorIdRight f (r ⊗ Y) T).symm) (tensorIdRight f (r ⊗ Y) T)
    refine IsModif.congr_sq h1 ?_ ?_
    · ext
      simp only [idNat, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
        rightUnitor_naturality_assoc, ← leftUnitor_inv_naturality, Iso.inv_hom_id_assoc]
    · ext
      simp only [compNat_hom, pentNatSletter_N1, pentNatSletter_A2, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Category.assoc, whiskerLeft_comp, comp_whiskerRight]
      bicategory
  have hw : IsModif (idNat ((f ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T)) (compNat (pentNatSletter_N2 f r Y T) (pentNatSletter_K f r Y T))
      (whiskerRightEquivCounit (assocCounit X' r Y) T).inv (whiskerRightEquivCounit (assocCounit X r Y) T).inv := by
    have h0 := IsModif.symm (θ := whiskerRightEquivCounit (assocCounit X' r Y) T)
      (θ' := whiskerRightEquivCounit (assocCounit X r Y) T)
      (BraidedMonoidalBicategory.whiskerRightEquivCounit_isModif (assocCounit_isModif f (𝟙 r) (𝟙 Y)) (𝟙 T))
    have h1 := IsModif.postWhisker (IsModif.preWhisker h0 (trWhisk (tensorIdRight f r Y) T).symm)
      (trWhisk (tensorIdRight f r Y) T)
    refine IsModif.congr_sq h1 ?_ ?_
    · ext
      simp only [idNat, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
        rightUnitor_naturality_assoc, ← leftUnitor_inv_naturality, Iso.inv_hom_id_assoc]
    · ext
      simp only [compNat_hom, pentNatSletter_N2, pentNatSletter_K, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Category.assoc, whiskerLeft_comp, comp_whiskerRight]
      bicategory
  have p1 : IsModif (pentNatSletter_M1 f r Y T) (compNat (idNat (f ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T))) (pentNatSletter_M1 f r Y T))
      (λ_ (𝟙 X' ⊗ₘ (assoc r Y T))).symm.hom (λ_ (𝟙 X ⊗ₘ (assoc r Y T))).symm.hom :=
    IsModif.leftUnitor_inv (pentNatSletter_M1 f r Y T)
  have p2 : IsModif (compNat (idNat (f ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T))) (pentNatSletter_M1 f r Y T))
      (compNat (compNat (pentNatSletter_N1 f r Y T) (pentNatSletter_A2 f r Y T)) (pentNatSletter_M1 f r Y T))
      (whiskerRightIso (assocCounit X' (r ⊗ Y) T).symm (𝟙 X' ⊗ₘ (assoc r Y T))).hom
      (whiskerRightIso (assocCounit X (r ⊗ Y) T).symm (𝟙 X ⊗ₘ (assoc r Y T))).hom :=
    hε.whiskerRight (pentNatSletter_M1 f r Y T)
  have p34 : IsModif (compNat (pentNatSletter_N1 f r Y T) (compNat (pentNatSletter_A2 f r Y T) (pentNatSletter_M1 f r Y T)))
      (compNat (pentNatSletter_N1 f r Y T)
        (compNat (compNat (pentNatSletter_N2 f r Y T) (pentNatSletter_K f r Y T))
          (compNat (pentNatSletter_A2 f r Y T) (pentNatSletter_M1 f r Y T))))
      (whiskerLeftIso (assocInv X' (r ⊗ Y) T) ((λ_ (assoc X' (r ⊗ Y) T ≫ (𝟙 X' ⊗ₘ (assoc r Y T)))).symm ≪≫
        whiskerRightIso (whiskerRightEquivCounit (assocCounit X' r Y) T).symm
          (assoc X' (r ⊗ Y) T ≫ (𝟙 X' ⊗ₘ (assoc r Y T))))).hom
      (whiskerLeftIso (assocInv X (r ⊗ Y) T) ((λ_ (assoc X (r ⊗ Y) T ≫ (𝟙 X ⊗ₘ (assoc r Y T)))).symm ≪≫
        whiskerRightIso (whiskerRightEquivCounit (assocCounit X r Y) T).symm
          (assoc X (r ⊗ Y) T ≫ (𝟙 X ⊗ₘ (assoc r Y T))))).hom :=
    IsModif.whiskerLeft (pentNatSletter_N1 f r Y T)
      (IsModif.trans (IsModif.leftUnitor_inv (compNat (pentNatSletter_A2 f r Y T) (pentNatSletter_M1 f r Y T)))
        (hw.whiskerRight (compNat (pentNatSletter_A2 f r Y T) (pentNatSletter_M1 f r Y T))))
  have p5 : IsModif (compNat (pentNatSletter_N1 f r Y T)
        (compNat (pentNatSletter_N2 f r Y T) (compNat (pentNatSletter_K f r Y T)
          (compNat (pentNatSletter_A2 f r Y T) (pentNatSletter_M1 f r Y T)))))
      (compNat (pentNatSletter_N1 f r Y T)
        (compNat (pentNatSletter_N2 f r Y T) (compNat (pentNatSletter_B1 f r Y T) (pentNatSletter_B2 f r Y T))))
      (whiskerLeftIso (assocInv X' (r ⊗ Y) T) (whiskerLeftIso (assocInv X' r Y ⊗ₘ 𝟙 T) (pentagonator X' r Y T))).hom
      (whiskerLeftIso (assocInv X (r ⊗ Y) T) (whiskerLeftIso (assocInv X r Y ⊗ₘ 𝟙 T) (pentagonator X r Y T))).hom :=
    IsModif.whiskerLeft (pentNatSletter_N1 f r Y T)
      (IsModif.whiskerLeft (pentNatSletter_N2 f r Y T) (pentNatSletter_pent_isModif f r Y T))
  unfold pentMate₁
  refine IsModif.trans p1 (IsModif.bicategoricalIsoComp p2 ?_ (IsModif.bicategoricalIsoComp p34 ?_ p5))
  all_goals
    unfold IsModif
    simp only [compNat_hom, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, Category.assoc, whiskerLeft_comp,
      comp_whiskerRight]
    bicategory

/-- **The modification axiom of `pentMate₃` at `(f, U_r, U_Y, U_T)`**: mover `f ⊗ U_{(r⊗Y)⊗T}` before, `(f ⊗ U_{r⊗Y}) ⊗ U_T`
after; `pentMate₁`, the two units of `a_{·,r,Y⊗T}`, `a_{·⊗r,Y,T}` removed, the whiskered counit of `a_{·,r,Y}`. -/
theorem pentNatSletter_pentMate₃_isModif :
    IsModif (compNat (pentNatSletter_M1 f r Y T) (compNat (pentNatSletter_M2 f r Y T)
        (compNat (pentNatSletter_M3 f r Y T) (pentNatSletter_K f r Y T))))
      (pentNatSletter_N1 f r Y T) (pentMate₃ X' r Y T).hom (pentMate₃ X r Y T).hom := by
  have hη₂ : IsModif (compNat (pentNatSletter_B2 f r Y T) (pentNatSletter_M2 f r Y T)) (idNat ((f ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 (Y ⊗ T)))
      (assocUnit X' r (Y ⊗ T)).inv (assocUnit X r (Y ⊗ T)).inv := by
    have h0 := IsModif.symm (θ := assocUnit X' r (Y ⊗ T)) (θ' := assocUnit X r (Y ⊗ T))
      (assocUnit_isModif f (𝟙 r) (𝟙 (Y ⊗ T)))
    refine IsModif.congr_sq h0 ?_ rfl
    rw [pentNatSletter_B2, pentNatSletter_M2]
    exact (compNat_cancel_mid _ (tensorIdRight f r (Y ⊗ T)).symm _).symm
  have hη₁ : IsModif (compNat (pentNatSletter_B1 f r Y T) (pentNatSletter_M3 f r Y T)) (idNat (((f ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T))
      (assocUnit (X' ⊗ r) Y T).inv (assocUnit (X ⊗ r) Y T).inv := by
    have h0 := IsModif.symm (θ := assocUnit (X' ⊗ r) Y T) (θ' := assocUnit (X ⊗ r) Y T)
      (assocUnit_isModif (f ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T))
    refine IsModif.congr_sq h0 ?_ rfl
    rw [pentNatSletter_B1, pentNatSletter_M3]
    exact (compNat_cancel_mid _ (tensorIdRight (f ⊗ₘ 𝟙 r) Y T).symm _).symm
  have hw : IsModif (compNat (pentNatSletter_N2 f r Y T) (pentNatSletter_K f r Y T)) (idNat ((f ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T))
      (whiskerRightEquivCounit (assocCounit X' r Y) T).hom (whiskerRightEquivCounit (assocCounit X r Y) T).hom := by
    have h0 := BraidedMonoidalBicategory.whiskerRightEquivCounit_isModif (assocCounit_isModif f (𝟙 r) (𝟙 Y)) (𝟙 T)
    have h1 := IsModif.postWhisker (IsModif.preWhisker h0 (trWhisk (tensorIdRight f r Y) T).symm)
      (trWhisk (tensorIdRight f r Y) T)
    refine IsModif.congr_sq h1 ?_ ?_
    · ext
      simp only [compNat_hom, pentNatSletter_N2, pentNatSletter_K, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Category.assoc, whiskerLeft_comp, comp_whiskerRight]
      bicategory
    · ext
      simp only [idNat, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
        rightUnitor_naturality_assoc, ← leftUnitor_inv_naturality, Iso.inv_hom_id_assoc]
  have r1 : IsModif (compNat (pentNatSletter_M1 f r Y T) (compNat (pentNatSletter_M2 f r Y T)
        (compNat (pentNatSletter_M3 f r Y T) (pentNatSletter_K f r Y T))))
      (compNat (compNat (pentNatSletter_N1 f r Y T)
          (compNat (pentNatSletter_N2 f r Y T) (compNat (pentNatSletter_B1 f r Y T) (pentNatSletter_B2 f r Y T))))
        (compNat (pentNatSletter_M2 f r Y T) (compNat (pentNatSletter_M3 f r Y T) (pentNatSletter_K f r Y T))))
      (whiskerRightIso (pentMate₁ X' r Y T)
        (assocInv X' r (Y ⊗ T) ≫ assocInv (X' ⊗ r) Y T ≫ (assoc X' r Y ⊗ₘ 𝟙 T))).hom
      (whiskerRightIso (pentMate₁ X r Y T)
        (assocInv X r (Y ⊗ T) ≫ assocInv (X ⊗ r) Y T ≫ (assoc X r Y ⊗ₘ 𝟙 T))).hom :=
    (pentNatSletter_pentMate₁_isModif f r Y T).whiskerRight _
  have r2 : IsModif (compNat (compNat (pentNatSletter_N1 f r Y T) (compNat (pentNatSletter_N2 f r Y T) (pentNatSletter_B1 f r Y T)))
        (compNat (compNat (pentNatSletter_B2 f r Y T) (pentNatSletter_M2 f r Y T))
          (compNat (pentNatSletter_M3 f r Y T) (pentNatSletter_K f r Y T))))
      (compNat (compNat (pentNatSletter_N1 f r Y T) (compNat (pentNatSletter_N2 f r Y T) (pentNatSletter_B1 f r Y T)))
        (compNat (idNat ((f ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 (Y ⊗ T))) (compNat (pentNatSletter_M3 f r Y T) (pentNatSletter_K f r Y T))))
      (whiskerLeftIso (assocInv X' (r ⊗ Y) T ≫ (assocInv X' r Y ⊗ₘ 𝟙 T) ≫ assoc (X' ⊗ r) Y T)
        (whiskerRightIso (assocUnit X' r (Y ⊗ T)).symm (assocInv (X' ⊗ r) Y T ≫ (assoc X' r Y ⊗ₘ 𝟙 T)))).hom
      (whiskerLeftIso (assocInv X (r ⊗ Y) T ≫ (assocInv X r Y ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ r) Y T)
        (whiskerRightIso (assocUnit X r (Y ⊗ T)).symm (assocInv (X ⊗ r) Y T ≫ (assoc X r Y ⊗ₘ 𝟙 T)))).hom :=
    IsModif.whiskerLeft _ (hη₂.whiskerRight _)
  have r3 : IsModif (compNat (compNat (pentNatSletter_N1 f r Y T) (pentNatSletter_N2 f r Y T))
        (compNat (compNat (pentNatSletter_B1 f r Y T) (pentNatSletter_M3 f r Y T)) (pentNatSletter_K f r Y T)))
      (compNat (compNat (pentNatSletter_N1 f r Y T) (pentNatSletter_N2 f r Y T))
        (compNat (idNat (((f ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) (pentNatSletter_K f r Y T)))
      (whiskerLeftIso (assocInv X' (r ⊗ Y) T ≫ (assocInv X' r Y ⊗ₘ 𝟙 T))
        (whiskerRightIso (assocUnit (X' ⊗ r) Y T).symm (assoc X' r Y ⊗ₘ 𝟙 T))).hom
      (whiskerLeftIso (assocInv X (r ⊗ Y) T ≫ (assocInv X r Y ⊗ₘ 𝟙 T))
        (whiskerRightIso (assocUnit (X ⊗ r) Y T).symm (assoc X r Y ⊗ₘ 𝟙 T))).hom :=
    IsModif.whiskerLeft _ (hη₁.whiskerRight _)
  have r4 : IsModif (compNat (pentNatSletter_N1 f r Y T) (compNat (pentNatSletter_N2 f r Y T) (pentNatSletter_K f r Y T)))
      (compNat (pentNatSletter_N1 f r Y T) (idNat ((f ⊗ₘ 𝟙 (r ⊗ Y)) ⊗ₘ 𝟙 T)))
      (whiskerLeftIso (assocInv X' (r ⊗ Y) T) (whiskerRightEquivCounit (assocCounit X' r Y) T)).hom
      (whiskerLeftIso (assocInv X (r ⊗ Y) T) (whiskerRightEquivCounit (assocCounit X r Y) T)).hom :=
    IsModif.whiskerLeft _ hw
  have r5 : IsModif (pentNatSletter_N1 f r Y T) (pentNatSletter_N1 f r Y T)
      (Iso.refl (assocInv X' (r ⊗ Y) T)).hom (Iso.refl (assocInv X (r ⊗ Y) T)).hom := IsModif.id _
  unfold pentMate₃
  refine IsModif.bicategoricalIsoComp r1 ?_ (IsModif.bicategoricalIsoComp r2 ?_
    (IsModif.bicategoricalIsoComp r3 ?_ (IsModif.bicategoricalIsoComp r4 ?_ r5)))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left_iso,
      BicategoricalCoherence.right_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

/-- **The modification axiom of `st_pent` at `(f, U_r, U_Y, U_T)`**: `pentMate₃` backwards, the unit `assocUnitWhisk` removed. -/
theorem pentNatSletter_isModif :
    IsModif (compNat (pentNatSletter_N1 f r Y T) (pentNatSletter_N2 f r Y T))
      (compNat (pentNatSletter_M1 f r Y T) (compNat (pentNatSletter_M2 f r Y T) (pentNatSletter_M3 f r Y T)))
      (st_pent X' r Y T).hom (st_pent X r Y T).hom := by
  have hu : IsModif (compNat (pentNatSletter_K f r Y T) (pentNatSletter_N2 f r Y T)) (idNat (((f ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T))
      (assocUnitWhisk X' r Y T).symm.hom (assocUnitWhisk X r Y T).symm.hom := by
    have h0 := whiskerRightEquivUnit_isModif (assocUnit_isModif f (𝟙 r) (𝟙 Y)) T
    refine IsModif.symm (θ := whiskerRightEquivUnit (assocUnit X' r Y) T) (θ' := whiskerRightEquivUnit (assocUnit X r Y) T)
      (IsModif.congr_sq h0 rfl ?_)
    rw [pentNatSletter_K, pentNatSletter_N2]
    exact (compNat_cancel_mid _ (trWhisk (tensorIdRight f r Y) T).symm _).symm
  have s1 : IsModif (compNat (pentNatSletter_N1 f r Y T) (pentNatSletter_N2 f r Y T))
      (compNat (compNat (pentNatSletter_M1 f r Y T) (compNat (pentNatSletter_M2 f r Y T)
        (compNat (pentNatSletter_M3 f r Y T) (pentNatSletter_K f r Y T)))) (pentNatSletter_N2 f r Y T))
      (whiskerRightIso (pentMate₃ X' r Y T).symm (assocInv X' r Y ⊗ₘ 𝟙 T)).hom
      (whiskerRightIso (pentMate₃ X r Y T).symm (assocInv X r Y ⊗ₘ 𝟙 T)).hom :=
    (IsModif.symm (θ := pentMate₃ X' r Y T) (θ' := pentMate₃ X r Y T)
      (pentNatSletter_pentMate₃_isModif f r Y T)).whiskerRight _
  have s2 : IsModif (compNat (compNat (pentNatSletter_M1 f r Y T) (compNat (pentNatSletter_M2 f r Y T) (pentNatSletter_M3 f r Y T)))
        (compNat (pentNatSletter_K f r Y T) (pentNatSletter_N2 f r Y T)))
      (compNat (compNat (pentNatSletter_M1 f r Y T) (compNat (pentNatSletter_M2 f r Y T) (pentNatSletter_M3 f r Y T)))
        (idNat (((f ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)))
      (whiskerLeftIso ((𝟙 X' ⊗ₘ (assoc r Y T)) ≫ assocInv X' r (Y ⊗ T) ≫ assocInv (X' ⊗ r) Y T) (assocUnitWhisk X' r Y T).symm).hom
      (whiskerLeftIso ((𝟙 X ⊗ₘ (assoc r Y T)) ≫ assocInv X r (Y ⊗ T) ≫ assocInv (X ⊗ r) Y T) (assocUnitWhisk X r Y T).symm).hom :=
    IsModif.whiskerLeft _ hu
  have s3 : IsModif (compNat (pentNatSletter_M1 f r Y T) (compNat (pentNatSletter_M2 f r Y T) (pentNatSletter_M3 f r Y T)))
      (compNat (pentNatSletter_M1 f r Y T) (compNat (pentNatSletter_M2 f r Y T) (pentNatSletter_M3 f r Y T)))
      (Iso.refl ((𝟙 X' ⊗ₘ (assoc r Y T)) ≫ assocInv X' r (Y ⊗ T) ≫ assocInv (X' ⊗ r) Y T)).hom
      (Iso.refl ((𝟙 X ⊗ₘ (assoc r Y T)) ≫ assocInv X r (Y ⊗ T) ≫ assocInv (X ⊗ r) Y T)).hom := IsModif.id _
  unfold st_pent
  refine IsModif.bicategoricalIsoComp s1 ?_ (IsModif.bicategoricalIsoComp s2 ?_ s3)
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.right_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

end Letter

/-- **The letter law: `pentagonator_naturality f U_r U_Y U_T` in the `a•`-form** (the statement frozen with G3 and G4 as
`st_F_generic`; instances: G4's `sh_S` at `(I, z₁ ⊗ z₂, S)`, G3's `st_F` at `(y₁ ⊗ y₂, I, F)`). Left: `f` crosses `a•_{X,r,Y} ⊗ U_T`
(`assocInvNat f U_r U_Y` backwards under `− ⊗ U_T`, the unit constraint `tensorIdRight f r Y`), then `a•_{X,r⊗Y,T}`
(`assocInvNat f U_{r⊗Y} U_T` backwards, `tensorIdRight f (r⊗Y) T`), and the two `a•` letters it has crossed turn into the three of the
target by `st_pent X' r Y T`. Right: `st_pent X r Y T` first, then `f ⊗ U_r` crosses `a•_{X⊗r,Y,T}`, `f` crosses `a•_{X,r,Y⊗T}`
(with their unit constraints), and `f ⊗ U` crosses `U_X ⊗ a_{r,Y,T}` (`blockInterchange f a_{r,Y,T}`). Both sides:
`a•_{X,r⊗Y,T} ⊙ (a•_{X,r,Y} ⊗ U_T) ⊙ (((f ⊗ U_r) ⊗ U_Y) ⊗ U_T) ⟶ (f ⊗ U_{(r⊗Y)⊗T}) ⊙ (U_{X'} ⊗ a_{r,Y,T}) ⊙ a•_{X',r,Y⊗T} ⊙ a•_{X'⊗r,Y,T}`.
Proof: the modification axiom `pentNatSletter_isModif` of `st_pent` at `(f, U_r, U_Y, U_T)`, its squares unfolded
(`whiskerNatRight_id_inv`, `tensorRightComp_inv_natural_left`), both sides brought to the `⊗≫` form by `bicategory`. -/
theorem pentNat_sletter_aInv {X X' : B} (f : X ⟶ X') (r Y T : B) :
    𝟙 (assocInv X (r ⊗ Y) T ≫ (assocInv X r Y ⊗ₘ 𝟙 T) ≫ (((f ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫
      assocInv X (r ⊗ Y) T ◁ (tensorRightComp (assocInv X r Y) ((f ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) T).hom ⊗≫
      assocInv X (r ⊗ Y) T ◁ (tensorFun B).map₂ ((assocInvNat f (𝟙 r) (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 T)) ⊗≫
      assocInv X (r ⊗ Y) T ◁ (tensorFun B).map₂ (((tensorIdRight f r Y).hom ▷ assocInv X' r Y) ×ₘ 𝟙 (𝟙 T)) ⊗≫
      assocInv X (r ⊗ Y) T ◁ (tensorRightComp (f ⊗ₘ 𝟙 (r ⊗ Y)) (assocInv X' r Y) T).inv ⊗≫
      (assocInvNat f (𝟙 (r ⊗ Y)) (𝟙 T)).inv ▷ (assocInv X' r Y ⊗ₘ 𝟙 T) ⊗≫
      (tensorIdRight f (r ⊗ Y) T).hom ▷ (assocInv X' (r ⊗ Y) T ≫ (assocInv X' r Y ⊗ₘ 𝟙 T)) ⊗≫
      (f ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (st_pent X' r Y T).hom ⊗≫
      𝟙 ((f ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ≫ (𝟙 X' ⊗ₘ assoc r Y T) ≫ assocInv X' r (Y ⊗ T) ≫ assocInv (X' ⊗ r) Y T) =
    𝟙 (assocInv X (r ⊗ Y) T ≫ (assocInv X r Y ⊗ₘ 𝟙 T) ≫ (((f ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫
      (st_pent X r Y T).hom ▷ (((f ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ⊗≫
      ((𝟙 X ⊗ₘ assoc r Y T) ≫ assocInv X r (Y ⊗ T)) ◁ (assocInvNat (f ⊗ₘ 𝟙 r) (𝟙 Y) (𝟙 T)).inv ⊗≫
      ((𝟙 X ⊗ₘ assoc r Y T) ≫ assocInv X r (Y ⊗ T)) ◁ ((tensorIdRight (f ⊗ₘ 𝟙 r) Y T).hom ▷ assocInv (X' ⊗ r) Y T) ⊗≫
      (𝟙 X ⊗ₘ assoc r Y T) ◁ ((assocInvNat f (𝟙 r) (𝟙 (Y ⊗ T))).inv ▷ assocInv (X' ⊗ r) Y T) ⊗≫
      (𝟙 X ⊗ₘ assoc r Y T) ◁ (((tensorIdRight f r (Y ⊗ T)).hom ▷ assocInv X' r (Y ⊗ T)) ▷ assocInv (X' ⊗ r) Y T) ⊗≫
      (blockInterchange f (assoc r Y T)).hom ▷ (assocInv X' r (Y ⊗ T) ≫ assocInv (X' ⊗ r) Y T) ⊗≫
      𝟙 ((f ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ≫ (𝟙 X' ⊗ₘ assoc r Y T) ≫ assocInv X' r (Y ⊗ T) ≫ assocInv (X' ⊗ r) Y T) := by
  have h := pentNatSletter_isModif f r Y T
  unfold IsModif at h
  have e : (compNat (pentNatSletter_N1 f r Y T) (pentNatSletter_N2 f r Y T)).inv ≫ (f ⊗ₘ 𝟙 ((r ⊗ Y) ⊗ T)) ◁ (st_pent X' r Y T).hom =
      (st_pent X r Y T).hom ▷ (((f ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫
        (compNat (pentNatSletter_M1 f r Y T) (compNat (pentNatSletter_M2 f r Y T) (pentNatSletter_M3 f r Y T))).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [compNat, pentNatSletter_N1, pentNatSletter_N2, pentNatSletter_M1, pentNatSletter_M2, pentNatSletter_M3, whiskerNatRight_id_inv, trWhisk, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc] at e
  rw [← tensorRightComp_inv_natural_left] at e
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc] at e
  simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp,
    id_whiskerRight, Category.assoc]
  refine Eq.trans ?_ (Eq.trans (congrArg (fun z => (α_ (assocInv X (r ⊗ Y) T) (assocInv X r Y ⊗ₘ 𝟙 T)
    (((f ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)).inv ≫ z) e) ?_) <;> bicategory

end

end MonoidalBicategory

end Cattrace
