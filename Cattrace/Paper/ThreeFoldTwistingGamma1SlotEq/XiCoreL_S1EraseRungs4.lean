import Cattrace.Bicategory.Monoidal.BraidingUnitTensor
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.SlotUnitForms.AcrossSq
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickSlideHex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.EraseTensPaste
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitCarry
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1EraseRungs1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1EraseRungs2

/-! # `XiCoreL_S1EraseRungs4`: the hexS-last leaf rung (hole = lone last factor of `braid (X ⊗ Y) u`)

The mirror of `XiCoreL_S1EraseRungs3`: the five erase squares of `wS₁Tgt X Y u` are `squarePaste Nᵢ τᵢ` with the triangles
`ρ`, `ζ_Y`, `μ`, `ζ_X`, `λ`; the hexagon rung `hexSVar₁_isModif` is pasted over the triangles' rung, which is the leaf
`braidUnitZeta_tensor` (`BraidingUnitTensor`, HUMAN.md Q1) against the triangles: one unit-hexagon coherence
(`xcLS1_fe_hexS_last_split`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section Plain
variable {Xf Yf X Y : B} (fx : Xf ⟶ X) (fy : Yf ⟶ Y)

/-- The five erase squares of `wS₁Tgt (X ⊗ Y) I` at the unit removal, in plain types (the bodies of `Word.assocENat false false true`,
`Word.glueLNat false false false … (braidENat false true …)`, `Word.assocInvENat false true false`,
`Word.glueRNat false false false (braidENat false true …)`, `Word.assocENat true false false`). -/
abbrev xcLS1_fe_hsS₁ := ρ_ (((fx ⊗ₘ fy) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (X ⊗ Y)) ≪≫
  whiskerLeftIso ((fx ⊗ₘ fy) ⊗ₘ 𝟙 (unitObj B)) (rightTwoUnitor X Y) ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (assocNat fx fy (𝟙 (unitObj B))) (𝟙 X ⊗ₘ runit Y) ≪≫ α_ _ _ _ ≪≫
  whiskerLeftIso (assoc Xf Yf (unitObj B)) (Word.eraseTensL fx (fy ⊗ₘ 𝟙 (unitObj B)) (runit Y)).symm
abbrev xcLS1_fe_hsS₂ := whiskerNatLeft fx
  (ρ_ ((fy ⊗ₘ 𝟙 (unitObj B)) ≫ runit Y) ≪≫ whiskerLeftIso (fy ⊗ₘ 𝟙 (unitObj B)) (braidUnitZetaIso Y).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (braidNat fy (𝟙 (unitObj B))) (lunit Y) ≪≫ α_ _ _ _)
abbrev xcLS1_fe_hsS₃ := ρ_ (fx ⊗ₘ ((𝟙 (unitObj B) ⊗ₘ fy) ≫ lunit Y)) ≪≫ Word.eraseTensL fx (𝟙 (unitObj B) ⊗ₘ fy) (lunit Y) ≪≫
  whiskerLeftIso (fx ⊗ₘ (𝟙 (unitObj B) ⊗ₘ fy)) (Word.eraseTriM X Y) ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (assocInvNat fx (𝟙 (unitObj B)) fy) (runit X ⊗ₘ 𝟙 Y) ≪≫ α_ _ _ _ ≪≫
  whiskerLeftIso (assocInv Xf (unitObj B) Yf) (Word.eraseTensR (fx ⊗ₘ 𝟙 (unitObj B)) (runit X) fy).symm
abbrev xcLS1_fe_hsS₄ := whiskerNatRight
  (ρ_ ((fx ⊗ₘ 𝟙 (unitObj B)) ≫ runit X) ≪≫ whiskerLeftIso (fx ⊗ₘ 𝟙 (unitObj B)) (braidUnitZetaIso X).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (braidNat fx (𝟙 (unitObj B))) (lunit X) ≪≫ α_ _ _ _) fy
abbrev xcLS1_fe_hsS₅ := ρ_ (((𝟙 (unitObj B) ⊗ₘ fx) ≫ lunit X) ⊗ₘ fy) ≪≫ Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ fx) (lunit X) fy ≪≫
  whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ fx) ⊗ₘ fy) (leftTwoUnitor X Y) ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (assocNat (𝟙 (unitObj B)) fx fy) (lunit (X ⊗ Y)) ≪≫ α_ _ _ _

/-- The `ζ`-square at the bundle `fx ⊗ₘ fy` (the body of `Word.braidENat false true` at `Obj.glueHom false false fx fy`). -/
abbrev xcLS1_fe_hsN := ρ_ (((fx ⊗ₘ fy) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (X ⊗ Y)) ≪≫
  whiskerLeftIso ((fx ⊗ₘ fy) ⊗ₘ 𝟙 (unitObj B)) (braidUnitZetaIso (X ⊗ Y)).symm ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (braidNat (fx ⊗ₘ fy) (𝟙 (unitObj B))) (lunit (X ⊗ Y)) ≪≫ α_ _ _ _

/-- The bookkeeping cell of the erased S-hexagon word as a plain structural iso:
`𝟙 (X ⊗ Y) ≅ 𝟙 ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ≫ (𝟙 ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙)))`
(`Cell.symm (idComp ; compR whiskerLId ; idComp ; idComp ; compR whiskerRId ; idComp)`, evaluated). -/
abbrev xcLS1_fe_hsTheta (X Y : B) :
    𝟙 (X ⊗ Y) ≅ 𝟙 (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ≫ (𝟙 (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y)))) :=
  (λ_ ((𝟙 X ⊗ₘ 𝟙 Y) ≫ (𝟙 (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y)))) ≪≫
    whiskerRightIso ((tensorFun B).mapId (X, Y)) (𝟙 (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y))) ≪≫
    λ_ (𝟙 (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y))) ≪≫ λ_ ((𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y)) ≪≫
    whiskerRightIso ((tensorFun B).mapId (X, Y)) (𝟙 (X ⊗ Y)) ≪≫ λ_ (𝟙 (X ⊗ Y))).symm

/-- Letter 1: `a` erase square (unit last) = the naturality square of `a` pasted with the triangle `ρ` (`rightTwoUnitor`), framed. -/
theorem xcLS1_fe_hsS₁_eq :
    xcLS1_fe_hsS₁ fx fy =
      squarePaste (assocNat fx fy (𝟙 (unitObj B))) (ρ_ (runit (X ⊗ Y)) ≪≫ rightTwoUnitor X Y) ≪≫
        whiskerLeftIso (assoc Xf Yf (unitObj B)) (Word.eraseTensL fx (fy ⊗ₘ 𝟙 (unitObj B)) (runit Y)).symm := by
  ext
  simp only [xcLS1_fe_hsS₁, squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp]
  bicategory

/-- Letter 2: the `ζ_Y`-erase square whiskered by `fx` = the whiskered naturality square of `b_{Y,I}` pasted with the whiskered
`ζ_Y`-triangle, framed by tensorators (`whiskerNatLeft_squarePaste_eraseTensL`). -/
theorem xcLS1_fe_hsS₂_eq :
    xcLS1_fe_hsS₂ fx fy =
      whiskerRightIso (Word.eraseTensL fx (fy ⊗ₘ 𝟙 (unitObj B)) (runit Y)) (𝟙 X ⊗ₘ 𝟙 Y) ≪≫
        squarePaste (whiskerNatLeft fx (braidNat fy (𝟙 (unitObj B))))
          (whiskerNatLeft (𝟙 X) (ρ_ (runit Y) ≪≫ (braidUnitZetaIso Y).symm)) ≪≫
        whiskerLeftIso (𝟙 Xf ⊗ₘ braid Yf (unitObj B)) (Word.eraseTensL fx (𝟙 (unitObj B) ⊗ₘ fy) (lunit Y)).symm := by
  rw [xcLS1_fe_hsS₂, xcLS1_fe_zSq_eq, whiskerNatLeft_squarePaste_eraseTensL]

/-- Letter 3: `a•` erase square (unit middle) = the naturality square of `a•` pasted with the triangle `μ` (`eraseTriM`), framed. -/
theorem xcLS1_fe_hsS₃_eq :
    xcLS1_fe_hsS₃ fx fy =
      whiskerRightIso (Word.eraseTensL fx (𝟙 (unitObj B) ⊗ₘ fy) (lunit Y)) (𝟙 (X ⊗ Y)) ≪≫
        squarePaste (assocInvNat fx (𝟙 (unitObj B)) fy) (ρ_ (𝟙 X ⊗ₘ lunit Y) ≪≫ Word.eraseTriM X Y) ≪≫
        whiskerLeftIso (assocInv Xf (unitObj B) Yf) (Word.eraseTensR (fx ⊗ₘ 𝟙 (unitObj B)) (runit X) fy).symm := by
  ext
  simp only [xcLS1_fe_hsS₃, squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp]
  bicategory

/-- Letter 4: the `ζ_X`-erase square whiskered by `fy` (`whiskerNatRight_squarePaste_eraseTensR`). -/
theorem xcLS1_fe_hsS₄_eq :
    xcLS1_fe_hsS₄ fx fy =
      whiskerRightIso (Word.eraseTensR (fx ⊗ₘ 𝟙 (unitObj B)) (runit X) fy) (𝟙 X ⊗ₘ 𝟙 Y) ≪≫
        squarePaste (whiskerNatRight (braidNat fx (𝟙 (unitObj B))) fy)
          (whiskerNatRight (ρ_ (runit X) ≪≫ (braidUnitZetaIso X).symm) (𝟙 Y)) ≪≫
        whiskerLeftIso (braid Xf (unitObj B) ⊗ₘ 𝟙 Yf) (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ fx) (lunit X) fy).symm := by
  rw [xcLS1_fe_hsS₄, xcLS1_fe_zSq_eq, whiskerNatRight_squarePaste_eraseTensR]

/-- Letter 5: `a` erase square (unit first) = the naturality square of `a` pasted with the triangle `λ` (`leftTwoUnitor`), framed. -/
theorem xcLS1_fe_hsS₅_eq :
    xcLS1_fe_hsS₅ fx fy =
      whiskerRightIso (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ fx) (lunit X) fy) (𝟙 (X ⊗ Y)) ≪≫
        squarePaste (assocNat (𝟙 (unitObj B)) fx fy) (ρ_ (lunit X ⊗ₘ 𝟙 Y) ≪≫ leftTwoUnitor X Y) := by
  ext
  simp only [xcLS1_fe_hsS₅, squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp]
  bicategory

/-- The bookkeeping cell with both unit letters `𝟙 X ⊗ₘ 𝟙 Y` already read as `𝟙 (X ⊗ Y)`: unitors only. -/
abbrev xcLS1_fe_hsThetaB (X Y : B) :
    𝟙 (X ⊗ Y) ≅ 𝟙 (X ⊗ Y) ≫ (𝟙 (X ⊗ Y) ≫ (𝟙 (X ⊗ Y) ≫ (𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y)))) :=
  (λ_ (𝟙 (X ⊗ Y) ≫ (𝟙 (X ⊗ Y) ≫ (𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y)))) ≪≫ λ_ (𝟙 (X ⊗ Y) ≫ (𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y))) ≪≫
    λ_ (𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y)) ≪≫ λ_ (𝟙 (X ⊗ Y))).symm

/-- **The unit-hexagon coherence of the split leaf `ζ_{X⊗Y}`**: `braidUnitZetaSplit X Y` (`BraidingUnitTensor`) is, up to
unitors, the paste along the S-hexagon of the five unit triangles `ρ`, `ζ_Y` (as `tlComp₁₂`), `μ`, `ζ_X` (as `trComp₁₂`), `λ`
that the erase squares carry: the same atoms in the same order, structural cells apart. -/
theorem xcLS1_fe_hexS_last_split (X Y : B) :
    IsModif (ρ_ (runit (X ⊗ Y)) ≪≫ (braidUnitZetaSplit X Y).symm)
      (compNat (ρ_ (runit (X ⊗ Y)) ≪≫ rightTwoUnitor X Y)
        (compNat (ρ_ (𝟙 X ⊗ₘ runit Y) ≪≫ tlComp₁₂ X (braidUnitZetaIso Y).symm)
          (compNat (ρ_ (𝟙 X ⊗ₘ lunit Y) ≪≫ Word.eraseTriM X Y)
            (compNat (ρ_ (runit X ⊗ₘ 𝟙 Y) ≪≫ trComp₁₂ (braidUnitZetaIso X).symm Y)
              (ρ_ (lunit X ⊗ₘ 𝟙 Y) ≪≫ leftTwoUnitor X Y)))))
      (xcLS1_fe_hsThetaB X Y).hom (hexSVar₁ X Y (unitObj B)).hom := by
  unfold IsModif
  simp only [braidUnitZetaSplit, bicategoricalIsoComp, xcLS1_fe_hsThetaB, compNat, Word.eraseTriM, tlComp₁₂, trComp₁₂,
    tensorLeftIso₁₂, tensorRightIso₁₂, tlWhisk, trWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight, Bicategory.inv_hom_whiskerRight, Category.comp_id]
  bicategory

/-- The triangles' rung of hexS-last: the leaf `ζ_{X⊗Y}` (`braidUnitZeta_tensor`) against the paste of the five unit triangles
`ρ`, `ζ_Y`, `μ`, `ζ_X`, `λ` along the erased letters, framed by the bookkeeping cell (`xcLS1_fe_hexS_last_split`, with the two unit
letters `𝟙 X ⊗ₘ 𝟙 Y` restored by `whiskerNatLeft_runitor_trans`, `whiskerNatRight_runitor_trans`). -/
theorem xcLS1_fe_hexS_last_tri (X Y : B) :
    IsModif (ρ_ (runit (X ⊗ Y)) ≪≫ (braidUnitZetaIso (X ⊗ Y)).symm)
      (compNat (ρ_ (runit (X ⊗ Y)) ≪≫ rightTwoUnitor X Y)
        (compNat (whiskerNatLeft (𝟙 X) (ρ_ (runit Y) ≪≫ (braidUnitZetaIso Y).symm))
          (compNat (ρ_ (𝟙 X ⊗ₘ lunit Y) ≪≫ Word.eraseTriM X Y)
            (compNat (whiskerNatRight (ρ_ (runit X) ≪≫ (braidUnitZetaIso X).symm) (𝟙 Y))
              (ρ_ (lunit X ⊗ₘ 𝟙 Y) ≪≫ leftTwoUnitor X Y)))))
      (xcLS1_fe_hsTheta X Y).hom (hexSVar₁ X Y (unitObj B)).hom := by
  rw [braidUnitZeta_tensor]
  -- restore the fourth letter `𝟙 X ⊗ₘ 𝟙 Y`
  have h4 := IsModif.compNat_right (ρ_ (runit (X ⊗ Y)) ≪≫ rightTwoUnitor X Y)
    (IsModif.compNat_right (ρ_ (𝟙 X ⊗ₘ runit Y) ≪≫ tlComp₁₂ X (braidUnitZetaIso Y).symm)
      (IsModif.compNat_right (ρ_ (𝟙 X ⊗ₘ lunit Y) ≪≫ Word.eraseTriM X Y)
        (IsModif.compNat_left (xcLS1_fe_whisker_in ((tensorFun B).mapId (X, Y))
            (ρ_ (runit X ⊗ₘ 𝟙 Y) ≪≫ trComp₁₂ (braidUnitZetaIso X).symm Y))
          (ρ_ (lunit X ⊗ₘ 𝟙 Y) ≪≫ leftTwoUnitor X Y))))
  rw [← whiskerNatRight_runitor_trans] at h4
  -- restore the second letter
  have h2 := IsModif.compNat_right (ρ_ (runit (X ⊗ Y)) ≪≫ rightTwoUnitor X Y)
    (IsModif.compNat_left (xcLS1_fe_whisker_in ((tensorFun B).mapId (X, Y))
        (ρ_ (𝟙 X ⊗ₘ runit Y) ≪≫ tlComp₁₂ X (braidUnitZetaIso Y).symm))
      (compNat (ρ_ (𝟙 X ⊗ₘ lunit Y) ≪≫ Word.eraseTriM X Y)
        (compNat (whiskerNatRight (ρ_ (runit X) ≪≫ (braidUnitZetaIso X).symm) (𝟙 Y))
          (ρ_ (lunit X ⊗ₘ 𝟙 Y) ≪≫ leftTwoUnitor X Y))))
  rw [← whiskerNatLeft_runitor_trans] at h2
  refine xcLS1_fe_congr' (xcLS1_fe_congr (IsModif.trans' (xcLS1_fe_hexS_last_split X Y) (IsModif.trans' h4 h2)) ?_) ?_
  · simp only [xcLS1_fe_hsThetaB, xcLS1_fe_hsTheta, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_inv, Category.assoc]
    bicategory
  · simp

/-- The hexS-last core, plain form. -/
theorem xcLS1_fe_hexS_last_plain :
    IsModif (xcLS1_fe_hsN fx fy)
      (compNat (xcLS1_fe_hsS₁ fx fy) (compNat (xcLS1_fe_hsS₂ fx fy) (compNat (xcLS1_fe_hsS₃ fx fy)
        (compNat (xcLS1_fe_hsS₄ fx fy) (xcLS1_fe_hsS₅ fx fy)))))
      (xcLS1_fe_hsTheta X Y).hom (hexSVar₁ Xf Yf (unitObj B)).hom := by
  rw [xcLS1_fe_hsS₁_eq, xcLS1_fe_hsS₂_eq, xcLS1_fe_hsS₃_eq, xcLS1_fe_hsS₄_eq, xcLS1_fe_hsS₅_eq]
  simp only [compNat_conj_first, compNat_cancel_mid]
  simp only [compNat_squarePaste]
  rw [xcLS1_fe_hsN, xcLS1_fe_zSq_eq]
  exact IsModif.vpaste (hexSVar₁_isModif fx fy (𝟙 (unitObj B))) (xcLS1_fe_hexS_last_tri X Y)

end Plain

/-! ### hexS-last: `braid (X ⊗ Y) u → wS₁Tgt X Y u` -/

theorem xcLS1_fe_hexS_last {hx hy : Bool} (ex : hx = false) (ey : hy = false) {Xf Yf : B} {Xe Ye : Obj B}
    {fx : Xf ⟶ Xe.eval} {fy : Yf ⟶ Ye.eval} {ux : hx = true → (Xf ⟶ unitObj B)} {uy : hy = true → (Yf ⟶ unitObj B)}
    {uxy : false = true → (Xf ⊗ Yf ⟶ unitObj B)} {uyu : false = true → (Yf ⊗ unitObj B ⟶ unitObj B)}
    {uuy : false = true → (unitObj B ⊗ Yf ⟶ unitObj B)} {uxu : false = true → (Xf ⊗ unitObj B ⟶ unitObj B)}
    {uux : false = true → (unitObj B ⊗ Xf ⟶ unitObj B)}
    {h1 : (false : Bool).toNat + (true : Bool).toNat ≤ 1} {h2 : hx.toNat + hy.toNat + (true : Bool).toNat ≤ 1}
    {h3 : hy.toNat + (true : Bool).toNat ≤ 1} {h4 : hx.toNat + (true : Bool).toNat + hy.toNat ≤ 1}
    {h5 : hx.toNat + (true : Bool).toNat ≤ 1} {h6 : (true : Bool).toNat + hx.toNat + hy.toNat ≤ 1}
    {e1 e2 e3 e4 : (false : Bool) = false}
    (hE : (Word.braidE false true (Obj.glue hx hy Xe Ye) (Obj.atom (unitObj B)) h1).braids =
      ((Word.assocE hx hy true Xe Ye (Obj.atom (unitObj B)) h2).comp
        ((Word.glueL hx false false Xe (Word.braidE hy true Ye (Obj.atom (unitObj B)) h3) e1 e2).comp
          ((Word.assocInvE hx true hy Xe (Obj.atom (unitObj B)) Ye h4).comp
            ((Word.glueR false false hy (Word.braidE hx true Xe (Obj.atom (unitObj B)) h5) Ye e3 e4).comp
              (Word.assocE true hx hy (Obj.atom (unitObj B)) Xe Ye h6))))).braids) :
    IsModif (Word.braidENat false true (et := Obj.atom (unitObj B)) (Obj.glueHom hx hy fx fy ux uy) (𝟙 (unitObj B)) uxy
        (fun _ => 𝟙 (unitObj B)) h1)
      (compNat (Word.assocENat hx hy true (er := Obj.atom (unitObj B)) fx fy (𝟙 (unitObj B)) ux uy (fun _ => 𝟙 (unitObj B)) uxy uyu h2)
        (compNat (Word.glueLNat hx false false fx (Obj.glueHom hy true (et := Obj.atom (unitObj B)) fy (𝟙 (unitObj B)) uy (fun _ => 𝟙 (unitObj B)))
            (Obj.glueHom true hy (es := Obj.atom (unitObj B)) (𝟙 (unitObj B)) fy (fun _ => 𝟙 (unitObj B)) uy) ux uyu uuy
            (Word.braidENat hy true (et := Obj.atom (unitObj B)) fy (𝟙 (unitObj B)) uy (fun _ => 𝟙 (unitObj B)) h3) e1 e2)
          (compNat (Word.assocInvENat hx true hy (et := Obj.atom (unitObj B)) fx (𝟙 (unitObj B)) fy ux (fun _ => 𝟙 (unitObj B)) uy uxu uuy h4)
            (compNat (Word.glueRNat false false hy (Obj.glueHom hx true (et := Obj.atom (unitObj B)) fx (𝟙 (unitObj B)) ux (fun _ => 𝟙 (unitObj B)))
                (Obj.glueHom true hx (es := Obj.atom (unitObj B)) (𝟙 (unitObj B)) fx (fun _ => 𝟙 (unitObj B)) ux) fy uxu uux uy
                (Word.braidENat hx true (et := Obj.atom (unitObj B)) fx (𝟙 (unitObj B)) ux (fun _ => 𝟙 (unitObj B)) h5) e3 e4)
              (Word.assocENat true hx hy (es := Obj.atom (unitObj B)) (𝟙 (unitObj B)) fx fy (fun _ => 𝟙 (unitObj B)) ux uy uux uxy h6)))))
      (rebr _ _ hE).hom (hexSVar₁ Xf Yf (unitObj B)).hom := by
  subst ex; subst ey
  have hc : rebr _ _ hE = (Cell.symm (Cell.trans (Cell.idComp _) (Cell.trans (Cell.compR (Cell.whiskerLId Xe Ye) _)
      (Cell.trans (Cell.idComp _) (Cell.trans (Cell.idComp _) (Cell.trans (Cell.compR (Cell.whiskerRId Xe Ye) _)
        (Cell.idComp _))))))).eval := rebr_eq_cell _ hE
  rw [hc]
  exact xcLS1_fe_hexS_last_plain fx fy

/-- The hexS-last leaf rung at the word level. -/
theorem xcLS1_fe_hexS_last_w (X Y : Obj (Option B)) (hX : X.isHole = false) (hY : Y.isHole = false)
    {hws : (Word.braid (X.tensor Y) (Obj.atom none)).Proper} {hwt : (wS₁Tgt X Y (Obj.atom none)).Proper}
    {hm : ((X.tensor Y).tensor (Obj.atom none)).holes ≤ 1}
    (hE : ((Word.braid (X.tensor Y) (Obj.atom none)).erase hws hm).braids = ((wS₁Tgt X Y (Obj.atom none)).erase hwt hm).braids) :
    IsModif (Word.eraseNat (Word.braid (X.tensor Y) (Obj.atom none)) hws hm) (Word.eraseNat (wS₁Tgt X Y (Obj.atom none)) hwt hm)
      (rebr _ _ hE).hom (hexSVar₁W (X.fill (unitObj B)) (Y.fill (unitObj B)) ((Obj.atom none).fill (unitObj B))).hom :=
  xcLS1_fe_hexS_last hX hY hE

/-- The hexS-last leaf rung read backwards (the atoms `(hexSVar₁W X Y u).symm`). -/
theorem xcLS1_fe_hexS_last_symm_w (X Y : Obj (Option B)) (hX : X.isHole = false) (hY : Y.isHole = false)
    {hws : (wS₁Tgt X Y (Obj.atom none)).Proper} {hwt : (Word.braid (X.tensor Y) (Obj.atom none)).Proper}
    {hm : ((X.tensor Y).tensor (Obj.atom none)).holes ≤ 1}
    (hE : ((wS₁Tgt X Y (Obj.atom none)).erase hws hm).braids = ((Word.braid (X.tensor Y) (Obj.atom none)).erase hwt hm).braids) :
    IsModif (Word.eraseNat (wS₁Tgt X Y (Obj.atom none)) hws hm) (Word.eraseNat (Word.braid (X.tensor Y) (Obj.atom none)) hwt hm)
      (rebr _ _ hE).hom (hexSVar₁W (X.fill (unitObj B)) (Y.fill (unitObj B)) ((Obj.atom none).fill (unitObj B))).symm.hom :=
  xcLS1_fe_congr (IsModif.symm (θ := rebr _ _ hE.symm) (θ' := hexSVar₁W (X.fill (unitObj B)) (Y.fill (unitObj B)) _)
    (xcLS1_fe_hexS_last_w X Y hX hY hE.symm)) (by rw [rebr_inv])

end BraidedMonoidalBicategory

end Cattrace
