import Cattrace.Bicategory.Monoidal.BraidingNatLunitFirst
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.SlotUnitForms.AcrossSq
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickSlideHex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.EraseTensPaste
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1EraseRungs1

/-! # `XiCoreL_S1EraseHexSFirst`: the hexS-first leaf rung (hole = lone first factor of `braid (u ⊗ Y) Z`)

G2 (quasistrict desk), 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1EraseHexSFirst`; helpers prefixed
`xcLS1_fe_hexSf_`. The mirror of `XiCoreL_S1EraseRungs4` (hexS-last) for the hole in the FIRST slot: the five erase squares of
`wS₁Tgt u Y Z` at the unit filling are `squarePaste Nᵢ τᵢ` with the atoms of `hexSVar₁_isModif (𝟙 I) fy fz` and the triangles
`λ`, `L_b⁻¹`, `λ'` (`eraseTriL`), `u_Z`, `μ`; the hexagon rung `hexSVar₁_isModif` is pasted over the triangles' rung, which is the
leaf `braidNat_lunitFirst` (`BraidingNatLunitFirst`, the one-sorry input of this module: `b_{(L_Y,U_Z)} = braidNatLunitFirstSplit Y Z`)
against the five triangles — one unit-hexagon coherence (`xcLS1_fe_hexSf_split`). The core `xcLS1_fe_hexSf_plain` closes the leaf
`xcLS1_fe_hexS_first` of `XiCoreL_S1EraseRungs2` (proof-only re-land). Sorry footprint: `braidNat_lunitFirst` only (plus the
bookkeeping leaves through `rebr` in the re-land). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section Plain
variable {Yf Zf Y Z : B} (fy : Yf ⟶ Y) (fz : Zf ⟶ Z)

/-- The five erase squares of `wS₁Tgt I Y Z` at the unit removal with the hole first, in plain types (the bodies of
`Word.assocENat true false false`, `Word.glueLNat true false false … (braidENat false false …)`, `Word.assocInvENat true false false`,
`Word.glueRNat false false false (braidENat true false …)`, `Word.assocENat false true false`). -/
abbrev xcLS1_fe_hexSf_S₁ := ρ_ (((𝟙 (unitObj B) ⊗ₘ fy) ≫ lunit Y) ⊗ₘ fz) ≪≫
  Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ fy) (lunit Y) fz ≪≫
  whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ fy) ⊗ₘ fz) (leftTwoUnitor Y Z) ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (assocNat (𝟙 (unitObj B)) fy fz) (lunit (Y ⊗ Z)) ≪≫ α_ _ _ _
abbrev xcLS1_fe_hexSf_S₂ := α_ (𝟙 (unitObj B) ⊗ₘ fy ⊗ₘ fz) (lunit (Y ⊗ Z)) (braid Y Z) ≪≫
  whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ fy ⊗ₘ fz) (lunitNat (braid Y Z)).symm ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (braidNat fy fz)) (lunit (Z ⊗ Y)) ≪≫ α_ _ _ _
abbrev xcLS1_fe_hexSf_S₃ := ρ_ ((𝟙 (unitObj B) ⊗ₘ fz ⊗ₘ fy) ≫ lunit (Z ⊗ Y)) ≪≫
  whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ fz ⊗ₘ fy) (Word.eraseTriL Z Y) ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (assocInvNat (𝟙 (unitObj B)) fz fy) (lunit Z ⊗ₘ 𝟙 Y) ≪≫ α_ _ _ _ ≪≫
  whiskerLeftIso (assocInv (unitObj B) Zf Yf) (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ fz) (lunit Z) fy).symm
abbrev xcLS1_fe_hexSf_S₄ := whiskerNatRight
  (ρ_ ((𝟙 (unitObj B) ⊗ₘ fz) ≫ lunit Z) ≪≫ whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ fz) (braidUnitUIso Z).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (braidNat (𝟙 (unitObj B)) fz) (runit Z) ≪≫ α_ _ _ _) fy
abbrev xcLS1_fe_hexSf_S₅ := ρ_ (((fz ⊗ₘ 𝟙 (unitObj B)) ≫ runit Z) ⊗ₘ fy) ≪≫
  Word.eraseTensR (fz ⊗ₘ 𝟙 (unitObj B)) (runit Z) fy ≪≫
  whiskerLeftIso ((fz ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ fy) (middleTwoUnitor Z Y) ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (assocNat fz (𝟙 (unitObj B)) fy) (𝟙 Z ⊗ₘ lunit Y) ≪≫ α_ _ _ _ ≪≫
  whiskerLeftIso (assoc Zf (unitObj B) Yf) (Word.eraseTensL fz (𝟙 (unitObj B) ⊗ₘ fy) (lunit Y)).symm

/-- Letter 1: `a` erase square (unit first) = the naturality square of `a` pasted with the triangle `λ` (`leftTwoUnitor`), framed. -/
theorem xcLS1_fe_hexSf_S₁_eq :
    xcLS1_fe_hexSf_S₁ fy fz =
      whiskerRightIso (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ fy) (lunit Y) fz) (𝟙 (Y ⊗ Z)) ≪≫
        squarePaste (assocNat (𝟙 (unitObj B)) fy fz) (ρ_ (lunit Y ⊗ₘ 𝟙 Z) ≪≫ leftTwoUnitor Y Z) := by
  ext
  simp only [xcLS1_fe_hexSf_S₁, squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp]
  bicategory

/-- Letter 2: the `b`-letter whiskered by the lone hole = the whiskered naturality square of `b` pasted with the triangle `L_b⁻¹`. -/
theorem xcLS1_fe_hexSf_S₂_eq :
    xcLS1_fe_hexSf_S₂ fy fz =
      squarePaste (whiskerNatLeft (𝟙 (unitObj B)) (braidNat fy fz)) (lunitNat (braid Y Z)).symm := by
  ext
  simp only [xcLS1_fe_hexSf_S₂, squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]

/-- Letter 3: `a•` erase square (unit first) = the naturality square of `a•` pasted with the triangle `λ'` (`eraseTriL`), framed. -/
theorem xcLS1_fe_hexSf_S₃_eq :
    xcLS1_fe_hexSf_S₃ fy fz =
      squarePaste (assocInvNat (𝟙 (unitObj B)) fz fy) (ρ_ (lunit (Z ⊗ Y)) ≪≫ Word.eraseTriL Z Y) ≪≫
        whiskerLeftIso (assocInv (unitObj B) Zf Yf) (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ fz) (lunit Z) fy).symm := by
  ext
  simp only [xcLS1_fe_hexSf_S₃, squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp]
  bicategory

/-- Letter 4: the `u_Z`-erase square whiskered by `fy` (`whiskerNatRight_squarePaste_eraseTensR`). -/
theorem xcLS1_fe_hexSf_S₄_eq :
    xcLS1_fe_hexSf_S₄ fy fz =
      whiskerRightIso (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ fz) (lunit Z) fy) (𝟙 Z ⊗ₘ 𝟙 Y) ≪≫
        squarePaste (whiskerNatRight (braidNat (𝟙 (unitObj B)) fz) fy)
          (whiskerNatRight (ρ_ (lunit Z) ≪≫ (braidUnitUIso Z).symm) (𝟙 Y)) ≪≫
        whiskerLeftIso (braid (unitObj B) Zf ⊗ₘ 𝟙 Yf) (Word.eraseTensR (fz ⊗ₘ 𝟙 (unitObj B)) (runit Z) fy).symm := by
  have hu : (ρ_ ((𝟙 (unitObj B) ⊗ₘ fz) ≫ lunit Z) ≪≫ whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ fz) (braidUnitUIso Z).symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (braidNat (𝟙 (unitObj B)) fz) (runit Z) ≪≫ α_ _ _ _) =
      squarePaste (braidNat (𝟙 (unitObj B)) fz) (ρ_ (lunit Z) ≪≫ (braidUnitUIso Z).symm) := by
    ext; simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
    bicategory
  rw [xcLS1_fe_hexSf_S₄, hu, whiskerNatRight_squarePaste_eraseTensR]

/-- Letter 5: `a` erase square (unit middle) = the naturality square of `a` pasted with the triangle `μ` (`middleTwoUnitor`), framed. -/
theorem xcLS1_fe_hexSf_S₅_eq :
    xcLS1_fe_hexSf_S₅ fy fz =
      whiskerRightIso (Word.eraseTensR (fz ⊗ₘ 𝟙 (unitObj B)) (runit Z) fy) (𝟙 (Z ⊗ Y)) ≪≫
        squarePaste (assocNat fz (𝟙 (unitObj B)) fy) (ρ_ (runit Z ⊗ₘ 𝟙 Y) ≪≫ middleTwoUnitor Z Y) ≪≫
        whiskerLeftIso (assoc Zf (unitObj B) Yf) (Word.eraseTensL fz (𝟙 (unitObj B) ⊗ₘ fy) (lunit Y)).symm := by
  ext
  simp only [xcLS1_fe_hexSf_S₅, squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp]
  bicategory

/-- The bookkeeping cell of the erased hexS-first words as a plain structural iso:
`braid Y Z ≅ 𝟙 ≫ (braid Y Z ≫ (𝟙 ≫ ((𝟙 Z ⊗ₘ 𝟙 Y) ≫ 𝟙)))` (the evaluation of
`Cell.symm (idComp ; compL braid (idComp ; compR whiskerRId ; idComp) ; compId)`, nested as `Cell.eval` nests it). -/
abbrev xcLS1_fe_hexSf_Theta (Y Z : B) :
    braid Y Z ≅ 𝟙 (Y ⊗ Z) ≫ (braid Y Z ≫ (𝟙 (Z ⊗ Y) ≫ ((𝟙 Z ⊗ₘ 𝟙 Y) ≫ 𝟙 (Z ⊗ Y)))) :=
  (λ_ (braid Y Z ≫ (𝟙 (Z ⊗ Y) ≫ ((𝟙 Z ⊗ₘ 𝟙 Y) ≫ 𝟙 (Z ⊗ Y)))) ≪≫
    (whiskerLeftIso (braid Y Z)
      (λ_ ((𝟙 Z ⊗ₘ 𝟙 Y) ≫ 𝟙 (Z ⊗ Y)) ≪≫
        (whiskerRightIso ((tensorFun B).mapId (Z, Y)) (𝟙 (Z ⊗ Y)) ≪≫ λ_ (𝟙 (Z ⊗ Y)))) ≪≫
      ρ_ (braid Y Z))).symm

/-- The bookkeeping cell with the unit letter `𝟙 Z ⊗ₘ 𝟙 Y` already read as `𝟙 (Z ⊗ Y)`: unitors only. -/
abbrev xcLS1_fe_hexSf_ThetaB (Y Z : B) :
    braid Y Z ≅ 𝟙 (Y ⊗ Z) ≫ (braid Y Z ≫ (𝟙 (Z ⊗ Y) ≫ (𝟙 (Z ⊗ Y) ≫ 𝟙 (Z ⊗ Y)))) :=
  (λ_ (braid Y Z ≫ (𝟙 (Z ⊗ Y) ≫ (𝟙 (Z ⊗ Y) ≫ 𝟙 (Z ⊗ Y)))) ≪≫
    (whiskerLeftIso (braid Y Z) (λ_ (𝟙 (Z ⊗ Y) ≫ 𝟙 (Z ⊗ Y)) ≪≫ λ_ (𝟙 (Z ⊗ Y))) ≪≫ ρ_ (braid Y Z))).symm

/-- **The unit-hexagon coherence of the split leaf `b_{(L_Y,U_Z)}`**: `braidNatLunitFirstSplit Y Z` (`BraidingNatLunitFirst`) is, up to
unitors, the paste along the S-hexagon of the five unit triangles `λ`, `L_b⁻¹`, `λ'` (`eraseTriL`), `u_Z` (as `trComp₁₂`), `μ` that the
erase squares carry: the same atoms in the same order, structural cells apart. -/
theorem xcLS1_fe_hexSf_split (Y Z : B) :
    IsModif (braidNatLunitFirstSplit Y Z)
      (compNat (ρ_ (lunit Y ⊗ₘ 𝟙 Z) ≪≫ leftTwoUnitor Y Z)
        (compNat (lunitNat (braid Y Z)).symm
          (compNat (ρ_ (lunit (Z ⊗ Y)) ≪≫ Word.eraseTriL Z Y)
            (compNat (ρ_ (lunit Z ⊗ₘ 𝟙 Y) ≪≫ trComp₁₂ (braidUnitUIso Z).symm Y)
              (ρ_ (runit Z ⊗ₘ 𝟙 Y) ≪≫ middleTwoUnitor Z Y)))))
      (xcLS1_fe_hexSf_ThetaB Y Z).hom (hexSVar₁ (unitObj B) Y Z).hom := by
  unfold IsModif
  simp only [braidNatLunitFirstSplit, bicategoricalIsoComp, xcLS1_fe_hexSf_ThetaB, compNat, Word.eraseTriL, leftTwoUnitorAssocInv,
    trComp₁₂, trWhisk, tensorRightComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
    Bicategory.inv_hom_whiskerRight, Category.comp_id]
  bicategory

/-- The triangles' rung of hexS-first: the leaf `b_{(L_Y,U_Z)}` (`braidNat_lunitFirst`) against the paste of the five unit triangles
along the erased letters, framed by the bookkeeping cell (`xcLS1_fe_hexSf_split`, with the unit letter `𝟙 Z ⊗ₘ 𝟙 Y` restored by
`whiskerNatRight_runitor_trans`). -/
theorem xcLS1_fe_hexSf_tri (Y Z : B) :
    IsModif (braidNat (lunit Y) (𝟙 Z))
      (compNat (ρ_ (lunit Y ⊗ₘ 𝟙 Z) ≪≫ leftTwoUnitor Y Z)
        (compNat (lunitNat (braid Y Z)).symm
          (compNat (ρ_ (lunit (Z ⊗ Y)) ≪≫ Word.eraseTriL Z Y)
            (compNat (whiskerNatRight (ρ_ (lunit Z) ≪≫ (braidUnitUIso Z).symm) (𝟙 Y))
              (ρ_ (runit Z ⊗ₘ 𝟙 Y) ≪≫ middleTwoUnitor Z Y)))))
      (xcLS1_fe_hexSf_Theta Y Z).hom (hexSVar₁ (unitObj B) Y Z).hom := by
  rw [braidNat_lunitFirst]
  -- a square against itself with an iso inserted on its upper-right edge is a modification by that iso's inverse
  have hin : ∀ {P Q R S : B} {x : P ⟶ Q} {s s' : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R} (ε : s' ≅ s) (n : x ≫ s ≅ t ≫ y),
      IsModif n (whiskerLeftIso x ε ≪≫ n) ε.inv (𝟙 t) := by
    intro P Q R S x s s' t y ε n
    unfold IsModif
    simp only [Iso.trans_hom, whiskerLeftIso_hom, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp,
      id_whiskerRight, Category.comp_id]
  -- restore the fourth letter `𝟙 Z ⊗ₘ 𝟙 Y`
  have h4 := IsModif.compNat_right (ρ_ (lunit Y ⊗ₘ 𝟙 Z) ≪≫ leftTwoUnitor Y Z)
    (IsModif.compNat_right (lunitNat (braid Y Z)).symm
      (IsModif.compNat_right (ρ_ (lunit (Z ⊗ Y)) ≪≫ Word.eraseTriL Z Y)
        (IsModif.compNat_left (hin ((tensorFun B).mapId (Z, Y)) (ρ_ (lunit Z ⊗ₘ 𝟙 Y) ≪≫ trComp₁₂ (braidUnitUIso Z).symm Y))
          (ρ_ (runit Z ⊗ₘ 𝟙 Y) ≪≫ middleTwoUnitor Z Y))))
  rw [← whiskerNatRight_runitor_trans] at h4
  have h := IsModif.trans' (xcLS1_fe_hexSf_split Y Z) h4
  convert h using 1
  · simp only [xcLS1_fe_hexSf_ThetaB, xcLS1_fe_hexSf_Theta, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
      Category.assoc]
    bicategory
  · simp

/-- **The hexS-first core, plain form**: the hexagon rung `hexSVar₁_isModif (𝟙 I) fy fz` pasted over the triangles' rung
`xcLS1_fe_hexSf_tri`, the erase squares read as pastes (`xcLS1_fe_hexSf_S₁_eq` … `S₅_eq`), the leaf square split by `braidNat_comp_conj`
into the hexagon's atom and the leaf `b_{(L_Y,U_Z)}`, with the tensorator frames `eraseTensR`/`eraseTensL` common to both sides. -/
theorem xcLS1_fe_hexSf_plain :
    IsModif (braidNat ((𝟙 (unitObj B) ⊗ₘ fy) ≫ lunit Y) fz)
      (compNat (xcLS1_fe_hexSf_S₁ fy fz) (compNat (xcLS1_fe_hexSf_S₂ fy fz) (compNat (xcLS1_fe_hexSf_S₃ fy fz)
        (compNat (xcLS1_fe_hexSf_S₄ fy fz) (xcLS1_fe_hexSf_S₅ fy fz)))))
      (xcLS1_fe_hexSf_Theta Y Z).hom (hexSVar₁ (unitObj B) Yf Zf).hom := by
  rw [xcLS1_fe_hexSf_S₁_eq, xcLS1_fe_hexSf_S₂_eq, xcLS1_fe_hexSf_S₃_eq, xcLS1_fe_hexSf_S₄_eq, xcLS1_fe_hexSf_S₅_eq]
  simp only [compNat_conj_first, compNat_cancel_mid, compNat_conj_last]
  simp only [compNat_squarePaste]
  rw [braidNat_comp_conj (Iso.refl ((𝟙 (unitObj B) ⊗ₘ fy) ≫ lunit Y)) (ρ_ fz).symm]
  simp only [Word.eraseTensR, Word.eraseTensL, Iso.trans_assoc]
  exact IsModif.conj_letters (IsModif.vpaste (hexSVar₁_isModif (𝟙 (unitObj B)) fy fz) (xcLS1_fe_hexSf_tri Y Z)) _ _

end Plain

end BraidedMonoidalBicategory

end Cattrace
