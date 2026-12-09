import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.GenLanded
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.Gen

/-!
# (GEN_eq), parts 3–6: GEN's tail `rcgStep65 … rcgStep120` is the landed tail, cell by cell

Node `lem_rcg_gen_eq_landed`, step (B) of the maintainer's cut (2026-11-17, after G4's RESR reading). The GEN program of
`RES/Gen.lean` and the landed `rcGenLanded` (`Closed/GenLanded.lean`) agree from GEN's word 64 (`= pentRB4`) on: GEN's steps
65–74 are the ten cells of `pentRB4ToC4Slot` read backwards (`pentRB4OpenStep (75−k)⁻¹`), 75–92 are `gamma2SlotRStage1 d.TStar`
(`gamma2SlotRS1Step (k−74)`), 93 is `gamma2SlotRXi⁻¹`, 94–106 are `gamma2SlotRStage3⁻¹` (`gamma2SlotRJStep (107−k)⁻¹`) and
107–120 are `gamma2SlotRStage2⁻¹` (`gamma2SlotRS2Step (121−k)⁻¹`), every one at the slot `Z := d.TStar`.

**All 56 twins hold** (`rcgStep{k}_eq_landed`): 28 are definitional (`rfl`), the other 28 differ only in where the `.symm`
sits (GEN inverts the inner kit cell, the landed step is inverted as a whole) and, for six of them, in the name of a
bookkeeping cell whose body is the landed one's verbatim (`rcgNBAux7/8/9 = pentRB4OpenAux3/2/1`, `rcgJAux8/9/10 =
gamma2SlotRJAux5/4/1`, all `rfl`); they close by `simp only` with `tlComp₂₂_symm` and the `Iso`/whisker projections. No
`IsCast` fact is needed in parts 3–6. The two cells of the landed tail that GEN has no step for are the named side lemmas
`pentRB4OpenClose_hom/_inv` (the closing `Iso.refl ≪⊗≫ Iso.refl`, an identity) and `gamma2SlotROpen_inv_hom` (the
`gamma2SlotROpen⁻¹` ending `gamma2SlotR` against the `gamma2SlotROpen` that `rcGenLanded` appends: they cancel).

**The residual for step (C)** (parts 1–2, the unit-slot instance of `lem_necklace_sigma_coherence`) is exactly the hypothesis
`hHead` of `GEN_eq_rcGenLanded_of_head`: GEN's steps 1–64 against `rcrUnitRemove⁻¹ ≫ pentRnA (𝟙 X) ≫ pentRNA_eq_NB (𝟙 X) ≫
pentRNormB (𝟙 X)⁻¹ ≫ pentREB`, as 2-cells `GENWord0 ⟶ pentRB4` (`X = A ⊗ d.dual`). Step (D) is then
`GEN_eq_rcGenLanded := GEN_eq_rcGenLanded_of_head d M N P hHead`.

Junction words, text-equal abbrevs: `GENWord64 = pentRB4`, `GENWord74 = twistC4SlotR d.TStar` (`= gamma2SlotRS1Word0 d.TStar`),
`GENWord92 = gamma2SlotRS1Word18 d.TStar`, `GENWord93 = gamma2SlotRJWord13 d.TStar`, `GENWord106 = gamma2SlotRJWord0 d.TStar`,
`GENWord120 = gamma2SlotRS2Word0 d.TStar`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory RcrRES

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ## The two landed-only cells (named side lemmas) -/

/-- **Side lemma 1.** `pentRB4OpenClose : pentRB4OpenWord10 ≅ pentRB4` is `Iso.refl _ ≪⊗≫ Iso.refl _` between two text-equal
words (`Frames.lean`): its `hom` is the identity. -/
theorem pentRB4OpenClose_hom (d : TwoDualizableData A) (M N P : A ⟶ A) : (pentRB4OpenClose d M N P).hom = 𝟙 _ := by
  simp [pentRB4OpenClose, bicategoricalIsoComp]

/-- **Side lemma 1'.** Its `inv` likewise. -/
theorem pentRB4OpenClose_inv (d : TwoDualizableData A) (M N P : A ⟶ A) : (pentRB4OpenClose d M N P).inv = 𝟙 _ := by
  simp [pentRB4OpenClose, bicategoricalIsoComp]

/-- **Side lemma 2.** `gamma2SlotR Z` ends with `(gamma2SlotROpen Z)⁻¹`; against the `gamma2SlotROpen Z` that `rcGenLanded`
appends it cancels. -/
theorem gamma2SlotROpen_inv_hom (d : TwoDualizableData A) (M N P : A ⟶ A) (Z : A ⟶ A) :
    (gamma2SlotROpen d M N P Z).inv ≫ (gamma2SlotROpen d M N P Z).hom = 𝟙 _ := Iso.inv_hom_id _

/-! ## GEN's bookkeeping cells of the tail are the landed ones -/

theorem rcgNBAux7_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : rcgNBAux7 d M N P = pentRB4OpenAux3 d M N P := rfl
theorem rcgNBAux8_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : rcgNBAux8 d M N P = pentRB4OpenAux2 d M N P := rfl
theorem rcgNBAux9_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : rcgNBAux9 d M N P = pentRB4OpenAux1 d M N P := rfl
theorem rcgJAux8_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : rcgJAux8 d M N P = gamma2SlotRJAux5 d N := rfl
theorem rcgJAux9_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : rcgJAux9 d M N P = gamma2SlotRJAux4 d N := rfl
theorem rcgJAux10_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : rcgJAux10 d M N P = gamma2SlotRJAux1 d := rfl

/-! ## The 56 twins -/

theorem rcgStep65_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep65 d M N P).hom = (pentRB4OpenStep10 d M N P).inv := by
  simp only [rcgStep65, pentRB4OpenStep10, rcgNBAux7_eq_landed, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep66_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep66 d M N P).hom = (pentRB4OpenStep9 d M N P).inv := by
  simp only [rcgStep66, pentRB4OpenStep9, rcgNBAux8_eq_landed, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep67_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep67 d M N P).hom = (pentRB4OpenStep8 d M N P).inv := by
  simp only [rcgStep67, pentRB4OpenStep8, rcgNBAux9_eq_landed, tlComp₂₂_symm, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep68_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep68 d M N P).hom = (pentRB4OpenStep7 d M N P).inv := by
  simp only [rcgStep68, pentRB4OpenStep7, tlComp₂₂_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep69_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep69 d M N P).hom = (pentRB4OpenStep6 d M N P).inv := by
  simp only [rcgStep69, pentRB4OpenStep6, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep70_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep70 d M N P).hom = (pentRB4OpenStep5 d M N P).inv := by
  simp only [rcgStep70, pentRB4OpenStep5, tlComp₂₂_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep71_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep71 d M N P).hom = (pentRB4OpenStep4 d M N P).inv := by
  simp only [rcgStep71, pentRB4OpenStep4, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep72_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep72 d M N P).hom = (pentRB4OpenStep3 d M N P).inv := by
  simp only [rcgStep72, pentRB4OpenStep3, tlComp₂₂_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep73_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep73 d M N P).hom = (pentRB4OpenStep2 d M N P).inv := by
  simp only [rcgStep73, pentRB4OpenStep2, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep74_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep74 d M N P).hom = (pentRB4OpenStep1 d M N P).inv := rfl
theorem rcgStep75_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep75 d M N P).hom = (gamma2SlotRS1Step1 d M N P d.TStar).hom := rfl
theorem rcgStep76_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep76 d M N P).hom = (gamma2SlotRS1Step2 d M N P d.TStar).hom := rfl
theorem rcgStep77_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep77 d M N P).hom = (gamma2SlotRS1Step3 d M N P d.TStar).hom := rfl
theorem rcgStep78_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep78 d M N P).hom = (gamma2SlotRS1Step4 d M N P d.TStar).hom := rfl
theorem rcgStep79_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep79 d M N P).hom = (gamma2SlotRS1Step5 d M N P d.TStar).hom := rfl
theorem rcgStep80_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep80 d M N P).hom = (gamma2SlotRS1Step6 d M N P d.TStar).hom := rfl
theorem rcgStep81_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep81 d M N P).hom = (gamma2SlotRS1Step7 d M N P d.TStar).hom := rfl
theorem rcgStep82_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep82 d M N P).hom = (gamma2SlotRS1Step8 d M N P d.TStar).hom := rfl
theorem rcgStep83_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep83 d M N P).hom = (gamma2SlotRS1Step9 d M N P d.TStar).hom := rfl
theorem rcgStep84_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep84 d M N P).hom = (gamma2SlotRS1Step10 d M N P d.TStar).hom := rfl
theorem rcgStep85_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep85 d M N P).hom = (gamma2SlotRS1Step11 d M N P d.TStar).hom := rfl
theorem rcgStep86_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep86 d M N P).hom = (gamma2SlotRS1Step12 d M N P d.TStar).hom := rfl
theorem rcgStep87_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep87 d M N P).hom = (gamma2SlotRS1Step13 d M N P d.TStar).hom := rfl
theorem rcgStep88_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep88 d M N P).hom = (gamma2SlotRS1Step14 d M N P d.TStar).hom := rfl
theorem rcgStep89_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep89 d M N P).hom = (gamma2SlotRS1Step15 d M N P d.TStar).hom := rfl
theorem rcgStep90_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep90 d M N P).hom = (gamma2SlotRS1Step16 d M N P d.TStar).hom := rfl
theorem rcgStep91_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep91 d M N P).hom = (gamma2SlotRS1Step17 d M N P d.TStar).hom := rfl
theorem rcgStep92_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep92 d M N P).hom = (gamma2SlotRS1Step18 d M N P d.TStar).hom := rfl
theorem rcgStep93_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep93 d M N P).hom = (gamma2SlotRXi d M N P d.TStar).inv := rfl
theorem rcgStep94_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep94 d M N P).hom = (gamma2SlotRJStep13 d M N P d.TStar).inv := rfl
theorem rcgStep95_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep95 d M N P).hom = (gamma2SlotRJStep12 d M N P d.TStar).inv := by
  simp only [rcgStep95, gamma2SlotRJStep12, tlComp₂₂_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep96_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep96 d M N P).hom = (gamma2SlotRJStep11 d M N P d.TStar).inv := rfl
theorem rcgStep97_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep97 d M N P).hom = (gamma2SlotRJStep10 d M N P d.TStar).inv := by
  simp only [rcgStep97, gamma2SlotRJStep10, tlComp₂₂_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep98_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep98 d M N P).hom = (gamma2SlotRJStep9 d M N P d.TStar).inv := by
  simp only [rcgStep98, gamma2SlotRJStep9, rcgJAux8_eq_landed, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep99_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep99 d M N P).hom = (gamma2SlotRJStep8 d M N P d.TStar).inv := by
  simp only [rcgStep99, gamma2SlotRJStep8, rcgJAux9_eq_landed, tlComp₂₂_symm, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep100_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep100 d M N P).hom = (gamma2SlotRJStep7 d M N P d.TStar).inv := rfl
theorem rcgStep101_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep101 d M N P).hom = (gamma2SlotRJStep6 d M N P d.TStar).inv := rfl
theorem rcgStep102_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep102 d M N P).hom = (gamma2SlotRJStep5 d M N P d.TStar).inv := by
  simp only [rcgStep102, gamma2SlotRJStep5, rcgJAux10_eq_landed, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep103_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep103 d M N P).hom = (gamma2SlotRJStep4 d M N P d.TStar).inv := rfl
theorem rcgStep104_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep104 d M N P).hom = (gamma2SlotRJStep3 d M N P d.TStar).inv := by
  simp only [rcgStep104, gamma2SlotRJStep3, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep105_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep105 d M N P).hom = (gamma2SlotRJStep2 d M N P d.TStar).inv := by
  simp only [rcgStep105, gamma2SlotRJStep2, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep106_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep106 d M N P).hom = (gamma2SlotRJStep1 d M N P d.TStar).inv := rfl
theorem rcgStep107_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep107 d M N P).hom = (gamma2SlotRS2Step14 d M N P d.TStar).inv := by
  simp only [rcgStep107, gamma2SlotRS2Step14, tlComp₂₂_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep108_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep108 d M N P).hom = (gamma2SlotRS2Step13 d M N P d.TStar).inv := by
  simp only [rcgStep108, gamma2SlotRS2Step13, tlComp₂₂_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep109_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep109 d M N P).hom = (gamma2SlotRS2Step12 d M N P d.TStar).inv := by
  simp only [rcgStep109, gamma2SlotRS2Step12, tlComp₂₂_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep110_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep110 d M N P).hom = (gamma2SlotRS2Step11 d M N P d.TStar).inv := by
  simp only [rcgStep110, gamma2SlotRS2Step11, tlComp₂₂_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep111_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep111 d M N P).hom = (gamma2SlotRS2Step10 d M N P d.TStar).inv := by
  simp only [rcgStep111, gamma2SlotRS2Step10, tlComp₂₂_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep112_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep112 d M N P).hom = (gamma2SlotRS2Step9 d M N P d.TStar).inv := by
  simp only [rcgStep112, gamma2SlotRS2Step9, tlComp₂₂_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep113_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep113 d M N P).hom = (gamma2SlotRS2Step8 d M N P d.TStar).inv := by
  simp only [rcgStep113, gamma2SlotRS2Step8, tlComp₂₂_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep114_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep114 d M N P).hom = (gamma2SlotRS2Step7 d M N P d.TStar).inv := by
  simp only [rcgStep114, gamma2SlotRS2Step7, tlComp₂₂_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep115_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep115 d M N P).hom = (gamma2SlotRS2Step6 d M N P d.TStar).inv := by
  simp only [rcgStep115, gamma2SlotRS2Step6, tlComp₂₂_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep116_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep116 d M N P).hom = (gamma2SlotRS2Step5 d M N P d.TStar).inv := by
  simp only [rcgStep116, gamma2SlotRS2Step5, tlComp₂₂_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep117_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep117 d M N P).hom = (gamma2SlotRS2Step4 d M N P d.TStar).inv := by
  simp only [rcgStep117, gamma2SlotRS2Step4, tlComp₂₂_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep118_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep118 d M N P).hom = (gamma2SlotRS2Step3 d M N P d.TStar).inv := by
  simp only [rcgStep118, gamma2SlotRS2Step3, tlComp₂₂_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
theorem rcgStep119_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep119 d M N P).hom = (gamma2SlotRS2Step2 d M N P d.TStar).inv := rfl
theorem rcgStep120_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep120 d M N P).hom = (gamma2SlotRS2Step1 d M N P d.TStar).inv := rfl

/-! ## The regions -/

/-- Part 3: GEN's steps 65–74 are `pentRB4ToC4Slot` (the ten opening cells backwards; the closing cell is an identity). -/
theorem rcgB4C4_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep65 d M N P).hom ≫ (rcgStep66 d M N P).hom ≫ (rcgStep67 d M N P).hom ≫ (rcgStep68 d M N P).hom ≫ (rcgStep69 d M N P).hom ≫ (rcgStep70 d M N P).hom ≫ (rcgStep71 d M N P).hom ≫ (rcgStep72 d M N P).hom ≫ (rcgStep73 d M N P).hom ≫ (rcgStep74 d M N P).hom = (pentRB4ToC4Slot d M N P).hom := by
  simp only [pentRB4ToC4Slot, Iso.symm_hom, Iso.trans_inv, Category.assoc, pentRB4OpenClose_inv, Category.id_comp, rcgStep65_eq_landed, rcgStep66_eq_landed, rcgStep67_eq_landed, rcgStep68_eq_landed, rcgStep69_eq_landed, rcgStep70_eq_landed, rcgStep71_eq_landed, rcgStep72_eq_landed, rcgStep73_eq_landed, rcgStep74_eq_landed]

/-- Part 4: GEN's steps 75–92 are `gamma2SlotRStage1 d.TStar`. -/
theorem rcgStage1_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep75 d M N P).hom ≫ (rcgStep76 d M N P).hom ≫ (rcgStep77 d M N P).hom ≫ (rcgStep78 d M N P).hom ≫ (rcgStep79 d M N P).hom ≫ (rcgStep80 d M N P).hom ≫ (rcgStep81 d M N P).hom ≫ (rcgStep82 d M N P).hom ≫ (rcgStep83 d M N P).hom ≫ (rcgStep84 d M N P).hom ≫ (rcgStep85 d M N P).hom ≫ (rcgStep86 d M N P).hom ≫ (rcgStep87 d M N P).hom ≫ (rcgStep88 d M N P).hom ≫ (rcgStep89 d M N P).hom ≫ (rcgStep90 d M N P).hom ≫ (rcgStep91 d M N P).hom ≫ (rcgStep92 d M N P).hom = (gamma2SlotRStage1 d M N P d.TStar).hom := by
  simp only [gamma2SlotRStage1, Iso.trans_hom, rcgStep75_eq_landed, rcgStep76_eq_landed, rcgStep77_eq_landed, rcgStep78_eq_landed, rcgStep79_eq_landed, rcgStep80_eq_landed, rcgStep81_eq_landed, rcgStep82_eq_landed, rcgStep83_eq_landed, rcgStep84_eq_landed, rcgStep85_eq_landed, rcgStep86_eq_landed, rcgStep87_eq_landed, rcgStep88_eq_landed, rcgStep89_eq_landed, rcgStep90_eq_landed, rcgStep91_eq_landed, rcgStep92_eq_landed]

/-- Part 5: GEN's steps 94–106 are `(gamma2SlotRStage3 d.TStar)⁻¹`. -/
theorem rcgStage3_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep94 d M N P).hom ≫ (rcgStep95 d M N P).hom ≫ (rcgStep96 d M N P).hom ≫ (rcgStep97 d M N P).hom ≫ (rcgStep98 d M N P).hom ≫ (rcgStep99 d M N P).hom ≫ (rcgStep100 d M N P).hom ≫ (rcgStep101 d M N P).hom ≫ (rcgStep102 d M N P).hom ≫ (rcgStep103 d M N P).hom ≫ (rcgStep104 d M N P).hom ≫ (rcgStep105 d M N P).hom ≫ (rcgStep106 d M N P).hom = (gamma2SlotRStage3 d M N P d.TStar).inv := by
  simp only [gamma2SlotRStage3, Iso.trans_inv, Category.assoc, rcgStep94_eq_landed, rcgStep95_eq_landed, rcgStep96_eq_landed, rcgStep97_eq_landed, rcgStep98_eq_landed, rcgStep99_eq_landed, rcgStep100_eq_landed, rcgStep101_eq_landed, rcgStep102_eq_landed, rcgStep103_eq_landed, rcgStep104_eq_landed, rcgStep105_eq_landed, rcgStep106_eq_landed]

/-- Part 6: GEN's steps 107–120 are `(gamma2SlotRStage2 d.TStar)⁻¹`. -/
theorem rcgStage2_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep107 d M N P).hom ≫ (rcgStep108 d M N P).hom ≫ (rcgStep109 d M N P).hom ≫ (rcgStep110 d M N P).hom ≫ (rcgStep111 d M N P).hom ≫ (rcgStep112 d M N P).hom ≫ (rcgStep113 d M N P).hom ≫ (rcgStep114 d M N P).hom ≫ (rcgStep115 d M N P).hom ≫ (rcgStep116 d M N P).hom ≫ (rcgStep117 d M N P).hom ≫ (rcgStep118 d M N P).hom ≫ (rcgStep119 d M N P).hom ≫ (rcgStep120 d M N P).hom = (gamma2SlotRStage2 d M N P d.TStar).inv := by
  simp only [gamma2SlotRStage2, Iso.trans_inv, Category.assoc, rcgStep107_eq_landed, rcgStep108_eq_landed, rcgStep109_eq_landed, rcgStep110_eq_landed, rcgStep111_eq_landed, rcgStep112_eq_landed, rcgStep113_eq_landed, rcgStep114_eq_landed, rcgStep115_eq_landed, rcgStep116_eq_landed, rcgStep117_eq_landed, rcgStep118_eq_landed, rcgStep119_eq_landed, rcgStep120_eq_landed]

/-- Parts 3–6 together: GEN's tail is the landed tail `pentRB4ToC4Slot ≫ gamma2SlotR d.TStar ≫ gamma2SlotROpen d.TStar`. -/
theorem rcgTail_eq_landed (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep65 d M N P).hom ≫ (rcgStep66 d M N P).hom ≫ (rcgStep67 d M N P).hom ≫ (rcgStep68 d M N P).hom ≫ (rcgStep69 d M N P).hom ≫ (rcgStep70 d M N P).hom ≫ (rcgStep71 d M N P).hom ≫ (rcgStep72 d M N P).hom ≫ (rcgStep73 d M N P).hom ≫ (rcgStep74 d M N P).hom ≫ (rcgStep75 d M N P).hom ≫ (rcgStep76 d M N P).hom ≫ (rcgStep77 d M N P).hom ≫ (rcgStep78 d M N P).hom ≫ (rcgStep79 d M N P).hom ≫ (rcgStep80 d M N P).hom ≫ (rcgStep81 d M N P).hom ≫ (rcgStep82 d M N P).hom ≫ (rcgStep83 d M N P).hom ≫ (rcgStep84 d M N P).hom ≫ (rcgStep85 d M N P).hom ≫ (rcgStep86 d M N P).hom ≫ (rcgStep87 d M N P).hom ≫ (rcgStep88 d M N P).hom ≫ (rcgStep89 d M N P).hom ≫ (rcgStep90 d M N P).hom ≫ (rcgStep91 d M N P).hom ≫ (rcgStep92 d M N P).hom ≫ (rcgStep93 d M N P).hom ≫ (rcgStep94 d M N P).hom ≫ (rcgStep95 d M N P).hom ≫ (rcgStep96 d M N P).hom ≫ (rcgStep97 d M N P).hom ≫ (rcgStep98 d M N P).hom ≫ (rcgStep99 d M N P).hom ≫ (rcgStep100 d M N P).hom ≫ (rcgStep101 d M N P).hom ≫ (rcgStep102 d M N P).hom ≫ (rcgStep103 d M N P).hom ≫ (rcgStep104 d M N P).hom ≫ (rcgStep105 d M N P).hom ≫ (rcgStep106 d M N P).hom ≫ (rcgStep107 d M N P).hom ≫ (rcgStep108 d M N P).hom ≫ (rcgStep109 d M N P).hom ≫ (rcgStep110 d M N P).hom ≫ (rcgStep111 d M N P).hom ≫ (rcgStep112 d M N P).hom ≫ (rcgStep113 d M N P).hom ≫ (rcgStep114 d M N P).hom ≫ (rcgStep115 d M N P).hom ≫ (rcgStep116 d M N P).hom ≫ (rcgStep117 d M N P).hom ≫ (rcgStep118 d M N P).hom ≫ (rcgStep119 d M N P).hom ≫ (rcgStep120 d M N P).hom =
      (pentRB4ToC4Slot d M N P).hom ≫ (gamma2SlotR d M N P d.TStar).hom ≫ (gamma2SlotROpen d M N P d.TStar).hom := by
  simp only [gamma2SlotR, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← rcgB4C4_eq_landed, ← rcgStage1_eq_landed, ← rcgStep93_eq_landed, ← rcgStage3_eq_landed, ← rcgStage2_eq_landed]
  simp only [Category.assoc]

/-! ## (GEN_eq) from the head -/

/-- **(GEN_eq) from the head identity.** The hypothesis `hHead` is exactly what step (C) (parts 1–2) must prove: GEN's steps
1–64 against the landed slotted programs at the unit slot `X = A ⊗ d.dual`, as 2-cells `GENWord0 ⟶ pentRB4`. -/
theorem GEN_eq_rcGenLanded_of_head (d : TwoDualizableData A) (M N P : A ⟶ A)
    (hHead : (rcgStep1 d M N P).hom ≫ (rcgStep2 d M N P).hom ≫ (rcgStep3 d M N P).hom ≫ (rcgStep4 d M N P).hom ≫ (rcgStep5 d M N P).hom ≫ (rcgStep6 d M N P).hom ≫ (rcgStep7 d M N P).hom ≫ (rcgStep8 d M N P).hom ≫ (rcgStep9 d M N P).hom ≫ (rcgStep10 d M N P).hom ≫ (rcgStep11 d M N P).hom ≫ (rcgStep12 d M N P).hom ≫ (rcgStep13 d M N P).hom ≫ (rcgStep14 d M N P).hom ≫ (rcgStep15 d M N P).hom ≫ (rcgStep16 d M N P).hom ≫ (rcgStep17 d M N P).hom ≫ (rcgStep18 d M N P).hom ≫ (rcgStep19 d M N P).hom ≫ (rcgStep20 d M N P).hom ≫ (rcgStep21 d M N P).hom ≫ (rcgStep22 d M N P).hom ≫ (rcgStep23 d M N P).hom ≫ (rcgStep24 d M N P).hom ≫ (rcgStep25 d M N P).hom ≫ (rcgStep26 d M N P).hom ≫ (rcgStep27 d M N P).hom ≫ (rcgStep28 d M N P).hom ≫ (rcgStep29 d M N P).hom ≫ (rcgStep30 d M N P).hom ≫ (rcgStep31 d M N P).hom ≫ (rcgStep32 d M N P).hom ≫ (rcgStep33 d M N P).hom ≫ (rcgStep34 d M N P).hom ≫ (rcgStep35 d M N P).hom ≫ (rcgStep36 d M N P).hom ≫ (rcgStep37 d M N P).hom ≫ (rcgStep38 d M N P).hom ≫ (rcgStep39 d M N P).hom ≫ (rcgStep40 d M N P).hom ≫ (rcgStep41 d M N P).hom ≫ (rcgStep42 d M N P).hom ≫ (rcgStep43 d M N P).hom ≫ (rcgStep44 d M N P).hom ≫ (rcgStep45 d M N P).hom ≫ (rcgStep46 d M N P).hom ≫ (rcgStep47 d M N P).hom ≫ (rcgStep48 d M N P).hom ≫ (rcgStep49 d M N P).hom ≫ (rcgStep50 d M N P).hom ≫ (rcgStep51 d M N P).hom ≫ (rcgStep52 d M N P).hom ≫ (rcgStep53 d M N P).hom ≫ (rcgStep54 d M N P).hom ≫ (rcgStep55 d M N P).hom ≫ (rcgStep56 d M N P).hom ≫ (rcgStep57 d M N P).hom ≫ (rcgStep58 d M N P).hom ≫ (rcgStep59 d M N P).hom ≫ (rcgStep60 d M N P).hom ≫ (rcgStep61 d M N P).hom ≫ (rcgStep62 d M N P).hom ≫ (rcgStep63 d M N P).hom ≫ (rcgStep64 d M N P).hom =
      (rcrUnitRemove d M N P).inv ≫ (pentRnA d M N P (𝟙 (A ⊗ d.dual))).hom ≫ (pentRNA_eq_NB d M N P (𝟙 (A ⊗ d.dual))).hom ≫
        (pentRNormB d M N P (𝟙 (A ⊗ d.dual))).inv ≫ (pentREB d M N P).hom) :
    (GEN d M N P).hom = (rcGenLanded d M N P).hom := by
  simp only [GEN, rcGenLanded, Iso.trans_hom, Iso.symm_hom]
  rw [← rcgTail_eq_landed, reassoc_of% hHead]

end TwoDualizableData

end Cattrace
