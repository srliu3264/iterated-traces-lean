import Cattrace.Bicategory.Monoidal.BraidingNatLunit
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.SlotUnitForms.AcrossSq
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickSlideHex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.EraseTensPaste
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitCarry
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1EraseRungs1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1EraseRungs2

/-! # `XiCoreL_S1EraseRungs3`: the hexR-mid leaf rung (hole = lone middle factor of `braid X (u ⊗ Z)`)

In PLAIN types: the five erase squares of `wR₁Tgt X u Z` at the unit removal are `squarePaste Nᵢ τᵢ` (Nᵢ the hexagon's
naturality square, τᵢ the unit triangle `μ`, `ζ`, `λ`, `L_b⁻¹`, `λ'`), framed by the tensorators `eraseTensL/R`; the frames slide
out, the pastes compose (`compNat_squarePaste`), `braidNat fs ((𝟙 ⊗ₘ fz) ≫ lunit Z)` splits along the same frames
(`braidNat_comp_conj`), and the hexagon rung `hexRVar₁_isModif` is pasted vertically (`IsModif.vpaste`) over the triangles' rung,
which is the leaf `braidNat_lunit` (`BraidingNatLunit`, on HUMAN.md Q1 through `braidNat_lunitInv`) against the triangles: one
unit-hexagon coherence (`xcLS1_fe_hexR_mid_split`). The glue-typed Bool core is an instance of the plain statement. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section Plain
variable {Xf Zf X Z : B} (fs : Xf ⟶ X) (fz : Zf ⟶ Z)

/-- The five erase squares of `wR₁Tgt X u Z` at the unit removal, in plain types (the bodies of `Word.assocInvENat false true false`,
`Word.glueRNat … (braidENat false true …)`, `Word.assocENat true false false`, `Word.glueLNat true false false … (braidNat …)`,
`Word.assocInvENat true false false`). -/
abbrev xcLS1_fe_hrS₁ := ρ_ (fs ⊗ₘ ((𝟙 (unitObj B) ⊗ₘ fz) ≫ lunit Z)) ≪≫ Word.eraseTensL fs (𝟙 (unitObj B) ⊗ₘ fz) (lunit Z) ≪≫
  whiskerLeftIso (fs ⊗ₘ (𝟙 (unitObj B) ⊗ₘ fz)) (Word.eraseTriM X Z) ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (assocInvNat fs (𝟙 (unitObj B)) fz) (runit X ⊗ₘ 𝟙 Z) ≪≫ α_ _ _ _ ≪≫
  whiskerLeftIso (assocInv Xf (unitObj B) Zf) (Word.eraseTensR (fs ⊗ₘ 𝟙 (unitObj B)) (runit X) fz).symm
abbrev xcLS1_fe_hrS₂ := whiskerNatRight
  (ρ_ ((fs ⊗ₘ 𝟙 (unitObj B)) ≫ runit X) ≪≫ whiskerLeftIso (fs ⊗ₘ 𝟙 (unitObj B)) (braidUnitZetaIso X).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (braidNat fs (𝟙 (unitObj B))) (lunit X) ≪≫ α_ _ _ _) fz
abbrev xcLS1_fe_hrS₃ := ρ_ (((𝟙 (unitObj B) ⊗ₘ fs) ≫ lunit X) ⊗ₘ fz) ≪≫ Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ fs) (lunit X) fz ≪≫
  whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ fs) ⊗ₘ fz) (leftTwoUnitor X Z) ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (assocNat (𝟙 (unitObj B)) fs fz) (lunit (X ⊗ Z)) ≪≫ α_ _ _ _
abbrev xcLS1_fe_hrS₄ := α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ (fs ⊗ₘ fz)) (lunitNat (braid X Z)).symm ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (braidNat fs fz)) (lunit (Z ⊗ X)) ≪≫ α_ _ _ _
abbrev xcLS1_fe_hrS₅ := ρ_ ((𝟙 (unitObj B) ⊗ₘ (fz ⊗ₘ fs)) ≫ lunit (Z ⊗ X)) ≪≫
  whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ (fz ⊗ₘ fs)) (Word.eraseTriL Z X) ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (assocInvNat (𝟙 (unitObj B)) fz fs) (lunit Z ⊗ₘ 𝟙 X) ≪≫ α_ _ _ _ ≪≫
  whiskerLeftIso (assocInv (unitObj B) Zf Xf) (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ fz) (lunit Z) fs).symm

/-- The bookkeeping cell of the erased hexagon word read as a plain structural iso: `braid X Z ≅ 𝟙 ≫ ((𝟙 X ⊗ₘ 𝟙 Z) ≫ (𝟙 ≫ (braid X Z ≫ 𝟙)))`
(`Cell.symm (idComp ; compR whiskerRId ; idComp ; idComp ; compId)`, evaluated). -/
abbrev xcLS1_fe_hrTheta (X Z : B) :
    braid X Z ≅ 𝟙 (X ⊗ Z) ≫ ((𝟙 X ⊗ₘ 𝟙 Z) ≫ (𝟙 (X ⊗ Z) ≫ (braid X Z ≫ 𝟙 (Z ⊗ X)))) :=
  (λ_ ((𝟙 X ⊗ₘ 𝟙 Z) ≫ (𝟙 (X ⊗ Z) ≫ (braid X Z ≫ 𝟙 (Z ⊗ X)))) ≪≫
    whiskerRightIso ((tensorFun B).mapId (X, Z)) (𝟙 (X ⊗ Z) ≫ (braid X Z ≫ 𝟙 (Z ⊗ X))) ≪≫
    λ_ (𝟙 (X ⊗ Z) ≫ (braid X Z ≫ 𝟙 (Z ⊗ X))) ≪≫ λ_ (braid X Z ≫ 𝟙 (Z ⊗ X)) ≪≫ ρ_ (braid X Z)).symm

/-- Letter 1: `a•` erase square = the naturality square of `a•` pasted with the triangle `μ` (`eraseTriM`), framed by tensorators. -/
theorem xcLS1_fe_hrS₁_eq :
    xcLS1_fe_hrS₁ fs fz =
      whiskerRightIso (Word.eraseTensL fs (𝟙 (unitObj B) ⊗ₘ fz) (lunit Z)) (𝟙 (X ⊗ Z)) ≪≫
        squarePaste (assocInvNat fs (𝟙 (unitObj B)) fz) (ρ_ (𝟙 X ⊗ₘ lunit Z) ≪≫ Word.eraseTriM X Z) ≪≫
        whiskerLeftIso (assocInv Xf (unitObj B) Zf) (Word.eraseTensR (fs ⊗ₘ 𝟙 (unitObj B)) (runit X) fz).symm := by
  ext
  simp only [xcLS1_fe_hrS₁, squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp]
  bicategory

/-- Letter 2: the `ζ`-erase square whiskered by `fz` = the whiskered naturality square of `b_{X,I}` pasted with the whiskered
`ζ`-triangle, framed by tensorators (`whiskerNatRight_squarePaste_eraseTensR`). -/
theorem xcLS1_fe_hrS₂_eq :
    xcLS1_fe_hrS₂ fs fz =
      whiskerRightIso (Word.eraseTensR (fs ⊗ₘ 𝟙 (unitObj B)) (runit X) fz) (𝟙 X ⊗ₘ 𝟙 Z) ≪≫
        squarePaste (whiskerNatRight (braidNat fs (𝟙 (unitObj B))) fz)
          (whiskerNatRight (ρ_ (runit X) ≪≫ (braidUnitZetaIso X).symm) (𝟙 Z)) ≪≫
        whiskerLeftIso (braid Xf (unitObj B) ⊗ₘ 𝟙 Zf) (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ fs) (lunit X) fz).symm := by
  rw [xcLS1_fe_hrS₂, xcLS1_fe_zSq_eq, whiskerNatRight_squarePaste_eraseTensR]

/-- Letter 3: `a` erase square = the naturality square of `a` pasted with the triangle `λ` (`leftTwoUnitor`), framed by a tensorator. -/
theorem xcLS1_fe_hrS₃_eq :
    xcLS1_fe_hrS₃ fs fz =
      whiskerRightIso (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ fs) (lunit X) fz) (𝟙 (X ⊗ Z)) ≪≫
        squarePaste (assocNat (𝟙 (unitObj B)) fs fz) (ρ_ (lunit X ⊗ₘ 𝟙 Z) ≪≫ leftTwoUnitor X Z) := by
  ext
  simp only [xcLS1_fe_hrS₃, squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp]
  bicategory

/-- Letter 4: the glued braid square is already a paste (of `whiskerNatLeft 𝟙 (braidNat fs fz)` with `L_{b}⁻¹`). -/
theorem xcLS1_fe_hrS₄_eq :
    xcLS1_fe_hrS₄ fs fz = squarePaste (whiskerNatLeft (𝟙 (unitObj B)) (braidNat fs fz)) (lunitNat (braid X Z)).symm := rfl

/-- Letter 5: `a•` erase square = the naturality square of `a•` pasted with the triangle `λ'` (`eraseTriL`), framed by a tensorator. -/
theorem xcLS1_fe_hrS₅_eq :
    xcLS1_fe_hrS₅ fs fz =
      squarePaste (assocInvNat (𝟙 (unitObj B)) fz fs) (ρ_ (lunit (Z ⊗ X)) ≪≫ Word.eraseTriL Z X) ≪≫
        whiskerLeftIso (assocInv (unitObj B) Zf Xf) (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ fz) (lunit Z) fs).symm := by
  ext
  simp only [xcLS1_fe_hrS₅, squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp]
  bicategory

/-- The bookkeeping cell with the unit letter `𝟙 X ⊗ₘ 𝟙 Z` already read as `𝟙 (X ⊗ Z)`: unitors only. -/
abbrev xcLS1_fe_hrThetaB (X Z : B) :
    braid X Z ≅ 𝟙 (X ⊗ Z) ≫ (𝟙 (X ⊗ Z) ≫ (𝟙 (X ⊗ Z) ≫ (braid X Z ≫ 𝟙 (Z ⊗ X)))) :=
  (λ_ (𝟙 (X ⊗ Z) ≫ (𝟙 (X ⊗ Z) ≫ (braid X Z ≫ 𝟙 (Z ⊗ X)))) ≪≫ λ_ (𝟙 (X ⊗ Z) ≫ (braid X Z ≫ 𝟙 (Z ⊗ X))) ≪≫
    λ_ (braid X Z ≫ 𝟙 (Z ⊗ X)) ≪≫ ρ_ (braid X Z)).symm

/-- **The unit-hexagon coherence of the split leaf**: `braidNatLunitSplit X Z` (the leaf `braidNat (𝟙 X) (lunit Z)` written through
the unit, `BraidingNatLunit`) is, up to unitors, the paste along the hexagon of the five unit triangles `μ`, `ζ` (as `trComp₁₂`), `λ`,
`L_b⁻¹`, `λ'` that the erase squares carry: the same atoms in the same order, structural cells apart. -/
theorem xcLS1_fe_hexR_mid_split (X Z : B) :
    IsModif (braidNatLunitSplit X Z)
      (compNat (ρ_ (𝟙 X ⊗ₘ lunit Z) ≪≫ Word.eraseTriM X Z)
        (compNat (ρ_ (runit X ⊗ₘ 𝟙 Z) ≪≫ trComp₁₂ (braidUnitZetaIso X).symm Z)
          (compNat (ρ_ (lunit X ⊗ₘ 𝟙 Z) ≪≫ leftTwoUnitor X Z)
            (compNat (lunitNat (braid X Z)).symm (ρ_ (lunit (Z ⊗ X)) ≪≫ Word.eraseTriL Z X)))))
      (xcLS1_fe_hrThetaB X Z).hom (hexRVar₁ X (unitObj B) Z).hom := by
  unfold IsModif
  simp only [braidNatLunitSplit, bicategoricalIsoComp, xcLS1_fe_hrThetaB, compNat, Word.eraseTriM, Word.eraseTriL, leftTwoUnitorAssocInv,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Bicategory.inv_hom_whiskerRight,
    Category.comp_id]
  bicategory

/-- The triangles' rung: the leaf `braidNat (𝟙 X) (lunit Z)` (`braidNat_lunit`) against the paste of the five unit triangles
`μ`, `ζ`, `λ`, `L_b⁻¹`, `λ'` along the erased letters, framed by the bookkeeping cell (`xcLS1_fe_hexR_mid_split`, with the unit
letter `𝟙 X ⊗ₘ 𝟙 Z` restored by `whiskerNatRight_runitor_trans`). -/
theorem xcLS1_fe_hexR_mid_tri (X Z : B) :
    IsModif (braidNat (𝟙 X) (lunit Z))
      (compNat (ρ_ (𝟙 X ⊗ₘ lunit Z) ≪≫ Word.eraseTriM X Z)
        (compNat (whiskerNatRight (ρ_ (runit X) ≪≫ (braidUnitZetaIso X).symm) (𝟙 Z))
          (compNat (ρ_ (lunit X ⊗ₘ 𝟙 Z) ≪≫ leftTwoUnitor X Z)
            (compNat (lunitNat (braid X Z)).symm (ρ_ (lunit (Z ⊗ X)) ≪≫ Word.eraseTriL Z X)))))
      (xcLS1_fe_hrTheta X Z).hom (hexRVar₁ X (unitObj B) Z).hom := by
  rw [braidNat_lunit]
  have h2 := IsModif.compNat_right (ρ_ (𝟙 X ⊗ₘ lunit Z) ≪≫ Word.eraseTriM X Z)
    (IsModif.compNat_left (xcLS1_fe_whisker_in ((tensorFun B).mapId (X, Z))
        (ρ_ (runit X ⊗ₘ 𝟙 Z) ≪≫ trComp₁₂ (braidUnitZetaIso X).symm Z))
      (compNat (ρ_ (lunit X ⊗ₘ 𝟙 Z) ≪≫ leftTwoUnitor X Z)
        (compNat (lunitNat (braid X Z)).symm (ρ_ (lunit (Z ⊗ X)) ≪≫ Word.eraseTriL Z X))))
  rw [← whiskerNatRight_runitor_trans] at h2
  refine xcLS1_fe_congr' (xcLS1_fe_congr (IsModif.trans' (xcLS1_fe_hexR_mid_split X Z) h2) ?_) ?_
  · simp only [xcLS1_fe_hrThetaB, xcLS1_fe_hrTheta, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_inv, Category.assoc]
    bicategory
  · simp

/-- The hexR-mid core, plain form: the five erase squares are the pastes of the hexagon's naturality squares with the unit
triangles (`xcLS1_fe_hrS₁_eq` … `xcLS1_fe_hrS₅_eq`); the frames slide out (`compNat_conj_first/last`, `compNat_cancel_mid`), the pastes compose
(`compNat_squarePaste`), `braidNat fs ((𝟙 ⊗ₘ fz) ≫ lunit Z)` splits along the same frames (`braidNat_comp_conj`), and the
hexagon rung `hexRVar₁_isModif` is pasted vertically over the triangles' rung. -/
theorem xcLS1_fe_hexR_mid_plain :
    IsModif (braidNat fs ((𝟙 (unitObj B) ⊗ₘ fz) ≫ lunit Z))
      (compNat (xcLS1_fe_hrS₁ fs fz) (compNat (xcLS1_fe_hrS₂ fs fz) (compNat (xcLS1_fe_hrS₃ fs fz) (compNat (xcLS1_fe_hrS₄ fs fz) (xcLS1_fe_hrS₅ fs fz)))))
      (xcLS1_fe_hrTheta X Z).hom (hexRVar₁ Xf (unitObj B) Zf).hom := by
  rw [xcLS1_fe_hrS₁_eq, xcLS1_fe_hrS₂_eq, xcLS1_fe_hrS₃_eq, xcLS1_fe_hrS₄_eq, xcLS1_fe_hrS₅_eq]
  simp only [compNat_conj_last, compNat_conj_first, compNat_cancel_mid, Iso.trans_assoc]
  simp only [compNat_squarePaste]
  rw [braidNat_comp_conj (ρ_ fs).symm (Iso.refl ((𝟙 (unitObj B) ⊗ₘ fz) ≫ lunit Z))]
  have key := IsModif.conj_letters (IsModif.vpaste (hexRVar₁_isModif fs (𝟙 (unitObj B)) fz) (xcLS1_fe_hexR_mid_tri X Z))
    (Word.eraseTensL fs (𝟙 (unitObj B) ⊗ₘ fz) (lunit Z)) (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ fz) (lunit Z) fs).symm
  simp only [Word.eraseTensL, Word.eraseTensR] at key ⊢
  exact key

end Plain

/-- Literal core: the erase squares of `braid X (u ⊗ Z)` and of `wR₁Tgt X u Z` (`u` the lone hole, `X`, `Z` hole-free), at the
unit-removal 1-cells `fs : Xf ⟶ Xe.eval`, `fz : Zf ⟶ Ze.eval` of the hole-free factors. -/
theorem xcLS1_fe_hexR_mid_core {Xf Zf : B} {Xe Ze : Obj B} (fs : Xf ⟶ Xe.eval) (fz : Zf ⟶ Ze.eval)
    (us : false = true → (Xf ⟶ unitObj B)) (uz : false = true → (Zf ⟶ unitObj B))
    (uxu : false = true → (Xf ⊗ unitObj B ⟶ unitObj B)) (uuz : false = true → (unitObj B ⊗ Zf ⟶ unitObj B))
    (uux : false = true → (unitObj B ⊗ Xf ⟶ unitObj B)) (uxz : false = true → (Xf ⊗ Zf ⟶ unitObj B))
    (uzx : false = true → (Zf ⊗ Xf ⟶ unitObj B))
    (h1 : (false : Bool).toNat + (false : Bool).toNat ≤ 1) (h2 : (false : Bool).toNat + (true : Bool).toNat + (false : Bool).toNat ≤ 1)
    (h3 : (false : Bool).toNat + (true : Bool).toNat ≤ 1) (h4 : (true : Bool).toNat + (false : Bool).toNat + (false : Bool).toNat ≤ 1)
    (e1 e2 e3 e4 : (false : Bool) = false)
    (hE : (Word.braidE false false Xe Ze h1).braids =
      ((Word.assocInvE false true false Xe (Obj.atom (unitObj B)) Ze h2).comp
        ((Word.glueR false false false (Word.braidE false true Xe (Obj.atom (unitObj B)) h3) Ze e1 e2).comp
          ((Word.assocE true false false (Obj.atom (unitObj B)) Xe Ze h4).comp
            ((Word.glueL true false false (Obj.atom (unitObj B)) (Word.braidE false false Xe Ze h1) e3 e4).comp
              (Word.assocInvE true false false (Obj.atom (unitObj B)) Ze Xe h4))))).braids) :
    IsModif (braidNat fs ((𝟙 (unitObj B) ⊗ₘ fz) ≫ lunit Ze.eval))
      (compNat (Word.assocInvENat false true false (et := Obj.atom (unitObj B)) fs (𝟙 (unitObj B)) fz us (fun _ => 𝟙 (unitObj B)) uz uxu uuz h2)
        (compNat (Word.glueRNat false false false (Obj.glueHom false true fs (𝟙 (unitObj B)) us (fun _ => 𝟙 (unitObj B)))
            (Obj.glueHom true false (𝟙 (unitObj B)) fs (fun _ => 𝟙 (unitObj B)) us) fz uxu uux uz
            (Word.braidENat false true (et := Obj.atom (unitObj B)) fs (𝟙 (unitObj B)) us (fun _ => 𝟙 (unitObj B)) h3) e1 e2)
          (compNat (Word.assocENat true false false (es := Obj.atom (unitObj B)) (𝟙 (unitObj B)) fs fz (fun _ => 𝟙 (unitObj B)) us uz uux uxz h4)
            (compNat (Word.glueLNat true false false (ep := Obj.atom (unitObj B)) (𝟙 (unitObj B)) (Obj.glueHom false false fs fz us uz)
                (Obj.glueHom false false fz fs uz us) (fun _ => 𝟙 (unitObj B)) uxz uzx (Word.braidENat false false fs fz us uz h1) e3 e4)
              (Word.assocInvENat true false false (es := Obj.atom (unitObj B)) (𝟙 (unitObj B)) fz fs (fun _ => 𝟙 (unitObj B)) uz us uuz uzx h4)))))
      (rebr _ _ hE).hom (hexRVar₁ Xf (unitObj B) Zf).hom := by
  have hc : rebr _ _ hE = (Cell.symm (Cell.trans (Cell.idComp _) (Cell.trans (Cell.compR (Cell.whiskerRId Xe Ze) _)
      (Cell.trans (Cell.idComp _) (Cell.trans (Cell.idComp _) (Cell.compId _)))))).eval := rebr_eq_cell _ hE
  rw [hc]
  exact xcLS1_fe_hexR_mid_plain fs fz

/-- The hexR-mid leaf rung, Boolean-generic in `X.isHole`, `Z.isHole` (the piece modules apply it with `rfl rfl`). -/
theorem xcLS1_fe_hexR_mid {hs hz : Bool} (es : hs = false) (ez : hz = false) {Xf Zf : B} {Xe Ze : Obj B}
    {fs : Xf ⟶ Xe.eval} {fz : Zf ⟶ Ze.eval}
    {us : hs = true → (Xf ⟶ unitObj B)} {uz : hz = true → (Zf ⟶ unitObj B)}
    {uxu : false = true → (Xf ⊗ unitObj B ⟶ unitObj B)} {uuz : false = true → (unitObj B ⊗ Zf ⟶ unitObj B)}
    {uux : false = true → (unitObj B ⊗ Xf ⟶ unitObj B)} {uxz : false = true → (Xf ⊗ Zf ⟶ unitObj B)}
    {uzx : false = true → (Zf ⊗ Xf ⟶ unitObj B)}
    {h1 : hs.toNat + (false : Bool).toNat ≤ 1} {h2 : hs.toNat + (true : Bool).toNat + hz.toNat ≤ 1}
    {h3 : hs.toNat + (true : Bool).toNat ≤ 1} {h4 : (true : Bool).toNat + hs.toNat + hz.toNat ≤ 1}
    {h5 : (true : Bool).toNat + hz.toNat + hs.toNat ≤ 1} {h6 : hs.toNat + hz.toNat ≤ 1}
    {e1 e2 e3 e4 : (false : Bool) = false}
    (hE : (Word.braidE hs false Xe (Obj.glue true hz (Obj.atom (unitObj B)) Ze) h1).braids =
      ((Word.assocInvE hs true hz Xe (Obj.atom (unitObj B)) Ze h2).comp
        ((Word.glueR false false hz (Word.braidE hs true Xe (Obj.atom (unitObj B)) h3) Ze e1 e2).comp
          ((Word.assocE true hs hz (Obj.atom (unitObj B)) Xe Ze h4).comp
            ((Word.glueL true false false (Obj.atom (unitObj B)) (Word.braidE hs hz Xe Ze h6) e3 e4).comp
              (Word.assocInvE true hz hs (Obj.atom (unitObj B)) Ze Xe h5))))).braids) :
    IsModif (Word.braidENat hs false fs (Obj.glueHom true hz (es := Obj.atom (unitObj B)) (𝟙 (unitObj B)) fz (fun _ => 𝟙 (unitObj B)) uz) us uuz h1)
      (compNat (Word.assocInvENat hs true hz (et := Obj.atom (unitObj B)) fs (𝟙 (unitObj B)) fz us (fun _ => 𝟙 (unitObj B)) uz uxu uuz h2)
        (compNat (Word.glueRNat false false hz (Obj.glueHom hs true (et := Obj.atom (unitObj B)) fs (𝟙 (unitObj B)) us (fun _ => 𝟙 (unitObj B)))
            (Obj.glueHom true hs (es := Obj.atom (unitObj B)) (𝟙 (unitObj B)) fs (fun _ => 𝟙 (unitObj B)) us) fz uxu uux uz
            (Word.braidENat hs true (et := Obj.atom (unitObj B)) fs (𝟙 (unitObj B)) us (fun _ => 𝟙 (unitObj B)) h3) e1 e2)
          (compNat (Word.assocENat true hs hz (es := Obj.atom (unitObj B)) (𝟙 (unitObj B)) fs fz (fun _ => 𝟙 (unitObj B)) us uz uux uxz h4)
            (compNat (Word.glueLNat true false false (ep := Obj.atom (unitObj B)) (𝟙 (unitObj B)) (Obj.glueHom hs hz fs fz us uz)
                (Obj.glueHom hz hs fz fs uz us) (fun _ => 𝟙 (unitObj B)) uxz uzx (Word.braidENat hs hz fs fz us uz h6) e3 e4)
              (Word.assocInvENat true hz hs (es := Obj.atom (unitObj B)) (𝟙 (unitObj B)) fz fs (fun _ => 𝟙 (unitObj B)) uz us uuz uzx h5)))))
      (rebr _ _ hE).hom (hexRVar₁ Xf (unitObj B) Zf).hom := by
  subst es; subst ez
  exact xcLS1_fe_hexR_mid_core fs fz us uz uxu uuz uux uxz uzx h1 h2 h3 h4 e1 e2 e3 e4 hE

/-- **The hexR-mid leaf rung at the word level** (the piece modules use this form: `X.isHole`, `Z.isHole` are `rfl`-facts). -/
theorem xcLS1_fe_hexR_mid_w (X Z : Obj (Option B)) (hX : X.isHole = false) (hZ : Z.isHole = false)
    {hws : (Word.braid X ((Obj.atom none).tensor Z)).Proper} {hwt : (wR₁Tgt X (Obj.atom none) Z).Proper}
    {hm : (X.tensor ((Obj.atom none).tensor Z)).holes ≤ 1}
    (hE : ((Word.braid X ((Obj.atom none).tensor Z)).erase hws hm).braids = ((wR₁Tgt X (Obj.atom none) Z).erase hwt hm).braids) :
    IsModif (Word.eraseNat (Word.braid X ((Obj.atom none).tensor Z)) hws hm) (Word.eraseNat (wR₁Tgt X (Obj.atom none) Z) hwt hm)
      (rebr _ _ hE).hom (hexRVar₁W (X.fill (unitObj B)) ((Obj.atom none).fill (unitObj B)) (Z.fill (unitObj B))).hom :=
  xcLS1_fe_hexR_mid hX hZ hE

end BraidedMonoidalBicategory

end Cattrace
