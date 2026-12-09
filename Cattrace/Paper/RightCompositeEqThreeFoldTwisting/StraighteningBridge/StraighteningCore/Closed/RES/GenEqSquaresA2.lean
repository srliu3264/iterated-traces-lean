import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.GenEqTransport
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.GenEqErase

/-!
# (GEN_eq) step (C), kind 1 — transport squares, A side, part 2: `pentRnAStep36–58` (all BELOW, `transport_square_below`), with GEN's `esRAux9–11` as the landed `pentRnAAux6–8 (𝟙 X)` (`rfl`).

G1 hand RS, 2026-11-17 (node `lem_rcg_head_transport_squares`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory RcrRES

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

theorem rcgAux_pentRnAAux6 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAAux6 d M N P (𝟙 (A ⊗ d.dual)) = esRAux9 d M N P := rfl
theorem rcgAux_pentRnAAux7 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAAux7 d M N P (𝟙 (A ⊗ d.dual)) = esRAux10 d M N P := rfl
theorem rcgAux_pentRnAAux8 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAAux8 d M N P (𝟙 (A ⊗ d.dual)) = esRAux11 d M N P := rfl

/-- BELOW: `pentRnAStep36` at `Z := 𝟙 X` (SIGMA, P past Ed) is `rcgStep28` (SIGMA) up to the slot erasures of `A35` and `A36`. -/
theorem rcgSq_A36 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep36 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA35 d M N P) ≫ (rcgStep28 d M N P).hom ≫ eqToHom (rcgEraseA36 d M N P).symm := by
  simp only [pentRnAStep36, rcgStep28, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep37` at `Z := 𝟙 X` (SIGMA, P past Ca) is `rcgStep29` (SIGMA) up to the slot erasures of `A36` and `A37`. -/
theorem rcgSq_A37 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep37 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA36 d M N P) ≫ (rcgStep29 d M N P).hom ≫ eqToHom (rcgEraseA37 d M N P).symm := by
  simp only [pentRnAStep37, rcgStep29, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep38` at `Z := 𝟙 X` (JMOVE, P past jEb) is `rcgStep30` (CAST_SIGMACROSS) up to the slot erasures of `A37` and `A38`. -/
theorem rcgSq_A38 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep38 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA37 d M N P) ≫ (rcgStep30 d M N P).hom ≫ eqToHom (rcgEraseA38 d M N P).symm := by
  simp only [pentRnAStep38, rcgStep30, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep39` at `Z := 𝟙 X` (BRAIDCROSS, P past bp) is `rcgStep31` (CAST_SIGMACROSS) up to the slot erasures of `A38` and `A39`. -/
theorem rcgSq_A39 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep39 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA38 d M N P) ≫ (rcgStep31 d M N P).hom ≫ eqToHom (rcgEraseA39 d M N P).symm := by
  simp only [pentRnAStep39, rcgStep31, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep40` at `Z := 𝟙 X` (JMOVE, P past jEy) is `rcgStep32` (CAST_SIGMACROSS) up to the slot erasures of `A39` and `A40`. -/
theorem rcgSq_A40 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep40 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA39 d M N P) ≫ (rcgStep32 d M N P).hom ≫ eqToHom (rcgEraseA40 d M N P).symm := by
  simp only [pentRnAStep40, rcgStep32, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep41` at `Z := 𝟙 X` (BRAIDCROSS, C2 past b) is `rcgStep33` (CAST) up to the slot erasures of `A40` and `A41`. -/
theorem rcgSq_A41 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep41 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA40 d M N P) ≫ (rcgStep33 d M N P).hom ≫ eqToHom (rcgEraseA41 d M N P).symm := by
  simp only [pentRnAStep41, rcgStep33, rcgAux_pentRnAAux6, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep42` at `Z := 𝟙 X` (BRAIDCROSS, b past Ed) is `rcgStep34` (CAST_SIGMACROSS) up to the slot erasures of `A41` and `A42`. -/
theorem rcgSq_A42 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep42 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA41 d M N P) ≫ (rcgStep34 d M N P).hom ≫ eqToHom (rcgEraseA42 d M N P).symm := by
  simp only [pentRnAStep42, rcgStep34, rcgAux_pentRnAAux7, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep43` at `Z := 𝟙 X` (BRAIDCROSS, b past Ca) is `rcgStep35` (CAST_SIGMACROSS) up to the slot erasures of `A42` and `A43`. -/
theorem rcgSq_A43 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep43 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA42 d M N P) ≫ (rcgStep35 d M N P).hom ≫ eqToHom (rcgEraseA43 d M N P).symm := by
  simp only [pentRnAStep43, rcgStep35, rcgAux_pentRnAAux8, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep44` at `Z := 𝟙 X` (SIGMA, E6 past C2) is `rcgStep36` (SIGMA) up to the slot erasures of `A43` and `A44`. -/
theorem rcgSq_A44 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep44 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA43 d M N P) ≫ (rcgStep36 d M N P).hom ≫ eqToHom (rcgEraseA44 d M N P).symm := by
  simp only [pentRnAStep44, rcgStep36, whiskerLeftIso_hom, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom]

/-- BELOW: `pentRnAStep45` at `Z := 𝟙 X` (SIGMA, E6 past Ed) is `rcgStep37` (SIGMA) up to the slot erasures of `A44` and `A45`. -/
theorem rcgSq_A45 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep45 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA44 d M N P) ≫ (rcgStep37 d M N P).hom ≫ eqToHom (rcgEraseA45 d M N P).symm := by
  simp only [pentRnAStep45, rcgStep37, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep46` at `Z := 𝟙 X` (SIGMA, E6 past Ca) is `rcgStep38` (SIGMA) up to the slot erasures of `A45` and `A46`. -/
theorem rcgSq_A46 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep46 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA45 d M N P) ≫ (rcgStep38 d M N P).hom ≫ eqToHom (rcgEraseA46 d M N P).symm := by
  simp only [pentRnAStep46, rcgStep38, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep47` at `Z := 𝟙 X` (SPELL, E6 past pA) is `rcgStep39` (CAST) up to the slot erasures of `A46` and `A47`. -/
theorem rcgSq_A47 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep47 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA46 d M N P) ≫ (rcgStep39 d M N P).hom ≫ eqToHom (rcgEraseA47 d M N P).symm := by
  simp only [pentRnAStep47, rcgStep39, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, Category.assoc]

/-- BELOW: `pentRnAStep48` at `Z := 𝟙 X` (SIGMA, Ca past E6) is `rcgStep40` (SIGMA) up to the slot erasures of `A47` and `A48`. -/
theorem rcgSq_A48 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep48 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA47 d M N P) ≫ (rcgStep40 d M N P).hom ≫ eqToHom (rcgEraseA48 d M N P).symm := by
  simp only [pentRnAStep48, rcgStep40, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep49` at `Z := 𝟙 X` (SPELL, Ca) is `rcgStep41` (CAST) up to the slot erasures of `A48` and `A49`. -/
theorem rcgSq_A49 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep49 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA48 d M N P) ≫ (rcgStep41 d M N P).hom ≫ eqToHom (rcgEraseA49 d M N P).symm := by
  simp only [pentRnAStep49, rcgStep41, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, Category.assoc]

/-- BELOW: `pentRnAStep50` at `Z := 𝟙 X` (SIGMA, Ed past E6) is `rcgStep42` (SIGMA) up to the slot erasures of `A49` and `A50`. -/
theorem rcgSq_A50 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep50 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA49 d M N P) ≫ (rcgStep42 d M N P).hom ≫ eqToHom (rcgEraseA50 d M N P).symm := by
  simp only [pentRnAStep50, rcgStep42, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep51` at `Z := 𝟙 X` (SIGMA, Ed past Ca) is `rcgStep43` (SIGMA) up to the slot erasures of `A50` and `A51`. -/
theorem rcgSq_A51 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep51 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA50 d M N P) ≫ (rcgStep43 d M N P).hom ≫ eqToHom (rcgEraseA51 d M N P).symm := by
  simp only [pentRnAStep51, rcgStep43, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep52` at `Z := 𝟙 X` (SPELL, Ed) is `rcgStep44` (CAST) up to the slot erasures of `A51` and `A52`. -/
theorem rcgSq_A52 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep52 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA51 d M N P) ≫ (rcgStep44 d M N P).hom ≫ eqToHom (rcgEraseA52 d M N P).symm := by
  simp only [pentRnAStep52, rcgStep44, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, Category.assoc]

/-- BELOW: `pentRnAStep53` at `Z := 𝟙 X` (SIGMA, Ca past Ed) is `rcgStep45` (SIGMA) up to the slot erasures of `A52` and `A53`. -/
theorem rcgSq_A53 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep53 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA52 d M N P) ≫ (rcgStep45 d M N P).hom ≫ eqToHom (rcgEraseA53 d M N P).symm := by
  simp only [pentRnAStep53, rcgStep45, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep54` at `Z := 𝟙 X` (SPELL, Ca) is `rcgStep46` (CAST) up to the slot erasures of `A53` and `A54`. -/
theorem rcgSq_A54 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep54 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA53 d M N P) ≫ (rcgStep46 d M N P).hom ≫ eqToHom (rcgEraseA54 d M N P).symm := by
  simp only [pentRnAStep54, rcgStep46, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, Category.assoc]

/-- BELOW: `pentRnAStep55` at `Z := 𝟙 X` (SIGMA, E6 past Ed) is `rcgStep47` (SIGMA) up to the slot erasures of `A54` and `A55`. -/
theorem rcgSq_A55 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep55 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA54 d M N P) ≫ (rcgStep47 d M N P).hom ≫ eqToHom (rcgEraseA55 d M N P).symm := by
  simp only [pentRnAStep55, rcgStep47, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep56` at `Z := 𝟙 X` (SIGMA, E6 past Ca) is `rcgStep48` (SIGMA) up to the slot erasures of `A55` and `A56`. -/
theorem rcgSq_A56 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep56 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA55 d M N P) ≫ (rcgStep48 d M N P).hom ≫ eqToHom (rcgEraseA56 d M N P).symm := by
  simp only [pentRnAStep56, rcgStep48, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep57` at `Z := 𝟙 X` (SIGMA, Ed past Ca) is `rcgStep49` (SIGMA) up to the slot erasures of `A56` and `A57`. -/
theorem rcgSq_A57 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep57 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA56 d M N P) ≫ (rcgStep49 d M N P).hom ≫ eqToHom (rcgEraseA57 d M N P).symm := by
  simp only [pentRnAStep57, rcgStep49, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

/-- BELOW: `pentRnAStep58` at `Z := 𝟙 X` (SIGMA, C2 past Ca) is `rcgStep50` (SIGMA) up to the slot erasures of `A57` and `A58`. -/
theorem rcgSq_A58 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep58 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom (rcgEraseA57 d M N P) ≫ (rcgStep50 d M N P).hom ≫ eqToHom (rcgEraseA58 d M N P).symm := by
  simp only [pentRnAStep58, rcgStep50, whiskerLeftIso_hom, slot_whiskerLeft_eqToHom, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom]

end TwoDualizableData

end Cattrace
