import Cattrace.Bicategory.Monoidal.BraidingUnitTensor
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeft
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.SlotUnitForms.AcrossSq
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickSlideHex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1EraseRungs1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1EraseHexSFirst

/-! # `XiCoreL_S1EraseRungs2`: the leaf rungs of the erase ladder, I — helpers, the `u`/`ζ` squares as pastes, nu, hexS-first

The erase ladder (`XiCoreL_S1EraseRungs1`) reduces `xcLS1_firedErase` to four leaf rungs: hexR-mid (`XiCoreL_S1EraseRungs3`),
hexS-last (`XiCoreL_S1EraseRungs4`), nu and hexS-first (here). The template of every core: each erase square of a degenerate letter
is `squarePaste` of the letter's naturality square with a unit triangle; `compNat` of such pastes is the paste of the `compNat`s
(`compNat_squarePaste`); the naturality squares' paste carries the chain's atom; the triangles' paste carries the unit leaf; and
`IsModif.vpaste` puts them together.

hexS-first cites the BLOCKED leaf `braidNat_lunitFirst` (HUMAN.md Q1): its core `xcLS1_fe_hexS_first` is a `sorry` with the leaf
named in its docstring; the ladder is leaf-free apart from it and the four named leaves on Q1 (`braidNat_lunitInv`,
`braidUnitZeta_tensor`, `syllepsis_unit_left`, `braidNat_lunitFirst`) and the bookkeeping laws. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

omit [SymmetricMonoidalBicategory B] in
/-- A modification with its filled-side cell rewritten. -/
theorem xcLS1_fe_congr' {P Q R S : B} {x : P ⟶ Q} {y : S ⟶ R} {s s' : Q ⟶ R} {t t' : P ⟶ S}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ' θ₂' : t ⟶ t'} (h : IsModif n n' θ θ') (e : θ' = θ₂') :
    IsModif n n' θ θ₂' := e ▸ h

omit [SymmetricMonoidalBicategory B] in
/-- A square against itself with an iso inserted on its upper-right edge is a modification by that iso's inverse. -/
theorem xcLS1_fe_whisker_in {P Q R S : B} {x : P ⟶ Q} {s s' : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R} (ε : s' ≅ s) (n : x ≫ s ≅ t ≫ y) :
    IsModif n (whiskerLeftIso x ε ≪≫ n) ε.inv (𝟙 t) := by
  unfold IsModif
  simp only [Iso.trans_hom, whiskerLeftIso_hom, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp,
    id_whiskerRight, Category.comp_id]

/-! ### hexS-first: `braid (u ⊗ Y) Z → wS₁Tgt u Y Z` (cites the BLOCKED leaf `braidNat_lunitFirst`) -/

theorem xcLS1_fe_hexS_first {hy hz : Bool} (ey : hy = false) (ez : hz = false) {Yf Zf : B} {Ye Ze : Obj B}
    {fy : Yf ⟶ Ye.eval} {fz : Zf ⟶ Ze.eval} {uy : hy = true → (Yf ⟶ unitObj B)} {uz : hz = true → (Zf ⟶ unitObj B)}
    {uuy : false = true → (unitObj B ⊗ Yf ⟶ unitObj B)} {uyz : false = true → (Yf ⊗ Zf ⟶ unitObj B)}
    {uzy : false = true → (Zf ⊗ Yf ⟶ unitObj B)} {uuz : false = true → (unitObj B ⊗ Zf ⟶ unitObj B)}
    {uzu : false = true → (Zf ⊗ unitObj B ⟶ unitObj B)}
    {h1 : (false : Bool).toNat + hz.toNat ≤ 1} {h2 : (true : Bool).toNat + hy.toNat + hz.toNat ≤ 1} {h3 : hy.toNat + hz.toNat ≤ 1}
    {h4 : (true : Bool).toNat + hz.toNat + hy.toNat ≤ 1} {h5 : (true : Bool).toNat + hz.toNat ≤ 1}
    {h6 : hz.toNat + (true : Bool).toNat + hy.toNat ≤ 1} {e1 e2 e3 e4 : (false : Bool) = false}
    (hE : (Word.braidE false hz (Obj.glue true hy (Obj.atom (unitObj B)) Ye) Ze h1).braids =
      ((Word.assocE true hy hz (Obj.atom (unitObj B)) Ye Ze h2).comp
        ((Word.glueL true false false (Obj.atom (unitObj B)) (Word.braidE hy hz Ye Ze h3) e1 e2).comp
          ((Word.assocInvE true hz hy (Obj.atom (unitObj B)) Ze Ye h4).comp
            ((Word.glueR false false hy (Word.braidE true hz (Obj.atom (unitObj B)) Ze h5) Ye e3 e4).comp
              (Word.assocE hz true hy Ze (Obj.atom (unitObj B)) Ye h6))))).braids) :
    IsModif (Word.braidENat false hz (Obj.glueHom true hy (es := Obj.atom (unitObj B)) (𝟙 (unitObj B)) fy (fun _ => 𝟙 (unitObj B)) uy) fz uuy uz h1)
      (compNat (Word.assocENat true hy hz (es := Obj.atom (unitObj B)) (𝟙 (unitObj B)) fy fz (fun _ => 𝟙 (unitObj B)) uy uz uuy uyz h2)
        (compNat (Word.glueLNat true false false (ep := Obj.atom (unitObj B)) (𝟙 (unitObj B)) (Obj.glueHom hy hz fy fz uy uz)
            (Obj.glueHom hz hy fz fy uz uy) (fun _ => 𝟙 (unitObj B)) uyz uzy (Word.braidENat hy hz fy fz uy uz h3) e1 e2)
          (compNat (Word.assocInvENat true hz hy (es := Obj.atom (unitObj B)) (𝟙 (unitObj B)) fz fy (fun _ => 𝟙 (unitObj B)) uz uy uuz uzy h4)
            (compNat (Word.glueRNat false false hy (Obj.glueHom true hz (es := Obj.atom (unitObj B)) (𝟙 (unitObj B)) fz (fun _ => 𝟙 (unitObj B)) uz)
                (Obj.glueHom hz true (et := Obj.atom (unitObj B)) fz (𝟙 (unitObj B)) uz (fun _ => 𝟙 (unitObj B))) fy uuz uzu uy
                (Word.braidENat true hz (es := Obj.atom (unitObj B)) (𝟙 (unitObj B)) fz (fun _ => 𝟙 (unitObj B)) uz h5) e3 e4)
              (Word.assocENat hz true hy (et := Obj.atom (unitObj B)) fz (𝟙 (unitObj B)) fy uz (fun _ => 𝟙 (unitObj B)) uy uzu uuy h6)))))
      (rebr _ _ hE).hom (hexSVar₁ (unitObj B) Yf Zf).hom := by
  subst ey; subst ez
  have hc : rebr _ _ hE = (Cell.symm (Cell.trans (Cell.idComp _) (Cell.trans (Cell.compL (Word.braid Ye Ze)
      (Cell.trans (Cell.idComp _) (Cell.trans (Cell.compR (Cell.whiskerRId Ze Ye) _) (Cell.idComp _)))) (Cell.compId _)))).eval :=
    rebr_eq_cell _ hE
  rw [hc]
  exact xcLS1_fe_hexSf_plain fy fz

/-- The hexS-first leaf rung at the word level. -/
theorem xcLS1_fe_hexS_first_w (Y Z : Obj (Option B)) (hY : Y.isHole = false) (hZ : Z.isHole = false)
    {hws : (Word.braid ((Obj.atom none).tensor Y) Z).Proper} {hwt : (wS₁Tgt (Obj.atom none) Y Z).Proper}
    {hm : (((Obj.atom none).tensor Y).tensor Z).holes ≤ 1}
    (hE : ((Word.braid ((Obj.atom none).tensor Y) Z).erase hws hm).braids = ((wS₁Tgt (Obj.atom none) Y Z).erase hwt hm).braids) :
    IsModif (Word.eraseNat (Word.braid ((Obj.atom none).tensor Y) Z) hws hm) (Word.eraseNat (wS₁Tgt (Obj.atom none) Y Z) hwt hm)
      (rebr _ _ hE).hom (hexSVar₁W ((Obj.atom none).fill (unitObj B)) (Y.fill (unitObj B)) (Z.fill (unitObj B))).hom :=
  xcLS1_fe_hexS_first hY hZ hE

/-! ### nu: the generic plain statement (all objects of `B`, so that `rw`/coherence work), then the glue-typed core by `exact`.
The template of every core: each erase square of a degenerate letter is `squarePaste` of the letter's naturality square with a unit
triangle (`u`, `ζ` here), `compNat` of such pastes is the paste of the `compNat`s (`compNat_squarePaste`, whisker exchange),
the naturality squares' paste carries the chain's atom (`syllepsis_isModif`), the triangles' paste carries the unit leaf
(`syllepsis_unit_left`), and `IsModif.vpaste` puts them together. -/

omit [SymmetricMonoidalBicategory B] in
/-- The paste of two unit squares is the unit square of the composite. -/
theorem xcLS1_fe_squarePaste_idNat {X Y Z : B} (a : X ⟶ Y) (b : Y ⟶ Z) : squarePaste (idNat a) (idNat b) = idNat (a ≫ b) := by
  ext; simp only [squarePaste, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]; bicategory

/-- The `u`-conjugated naturality square of the braiding at `(𝟙 I, f)` is `braidNat 𝟙 f` pasted with the `u`-triangle. -/
theorem xcLS1_fe_uSq_eq {Xf Xe : B} (f : Xf ⟶ Xe) :
    (ρ_ ((𝟙 (unitObj B) ⊗ₘ f) ≫ lunit Xe) ≪≫ whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ f) (braidUnitUIso Xe).symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (braidNat (𝟙 (unitObj B)) f) (runit Xe) ≪≫ α_ _ _ _) =
    squarePaste (braidNat (𝟙 (unitObj B)) f) (ρ_ (lunit Xe) ≪≫ (braidUnitUIso Xe).symm) := by
  ext; simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
  bicategory

/-- The `ζ`-conjugated naturality square of the braiding at `(f, 𝟙 I)` is `braidNat f 𝟙` pasted with the `ζ`-triangle. -/
theorem xcLS1_fe_zSq_eq {Xf Xe : B} (f : Xf ⟶ Xe) :
    (ρ_ ((f ⊗ₘ 𝟙 (unitObj B)) ≫ runit Xe) ≪≫ whiskerLeftIso (f ⊗ₘ 𝟙 (unitObj B)) (braidUnitZetaIso Xe).symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (braidNat f (𝟙 (unitObj B))) (lunit Xe) ≪≫ α_ _ _ _) =
    squarePaste (braidNat f (𝟙 (unitObj B))) (ρ_ (runit Xe) ≪≫ (braidUnitZetaIso Xe).symm) := by
  ext; simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
  bicategory

/-- **The unit leaf as a rung**: the `u`- and `ζ`-triangles pasted are the unit square of `lunit Xe` up to the syllepsis
(`syllepsis_unit_left`). -/
theorem xcLS1_fe_nu_leaf (Xe : B) :
    IsModif (compNat (ρ_ (lunit Xe) ≪≫ (braidUnitUIso Xe).symm) (ρ_ (runit Xe) ≪≫ (braidUnitZetaIso Xe).symm)) (idNat (lunit Xe))
      (λ_ (𝟙 Xe)).hom (syllepsis (unitObj B) Xe).hom := by
  have H2 := syllepsis_unit_left Xe
  unfold IsModif
  simp only [compNat_hom, idNat_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← cancel_mono (λ_ (lunit Xe)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← H2]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_inv_hom_assoc, Bicategory.whiskerLeft_rightUnitor, Iso.hom_inv_id_assoc,
    Bicategory.rightUnitor_naturality_assoc, Iso.inv_hom_id]
  bicategory

/-- **nu core, plain form.** -/
theorem xcLS1_fe_nu_plain {Xf Xe : B} (f : Xf ⟶ Xe) :
    IsModif
      (compNat
        (ρ_ ((𝟙 (unitObj B) ⊗ₘ f) ≫ lunit Xe) ≪≫ whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ f) (braidUnitUIso Xe).symm ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso (braidNat (𝟙 (unitObj B)) f) (runit Xe) ≪≫ α_ _ _ _)
        (ρ_ ((f ⊗ₘ 𝟙 (unitObj B)) ≫ runit Xe) ≪≫ whiskerLeftIso (f ⊗ₘ 𝟙 (unitObj B)) (braidUnitZetaIso Xe).symm ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso (braidNat f (𝟙 (unitObj B))) (lunit Xe) ≪≫ α_ _ _ _))
      (ρ_ ((𝟙 (unitObj B) ⊗ₘ f) ≫ lunit Xe) ≪≫ (λ_ ((𝟙 (unitObj B) ⊗ₘ f) ≫ lunit Xe)).symm)
      (λ_ (𝟙 Xe)).hom (syllepsis (unitObj B) Xf).hom := by
  rw [xcLS1_fe_uSq_eq, xcLS1_fe_zSq_eq, compNat_squarePaste]
  have h := IsModif.vpaste (syllepsis_isModif (𝟙 (unitObj B)) f) (xcLS1_fe_nu_leaf Xe)
  rw [xcLS1_fe_squarePaste_idNat] at h
  exact h

/-- The nu leaf rung, Boolean-generic in `X.isHole` (the piece modules use the `_w` form). -/
theorem xcLS1_fe_nu {hx : Bool} (ex : hx = false) {Xf : B} {Xe : Obj B} {fx : Xf ⟶ Xe.eval} {ux : hx = true → (Xf ⟶ unitObj B)}
    {h1 : (true : Bool).toNat + hx.toNat ≤ 1} {h2 : hx.toNat + (true : Bool).toNat ≤ 1}
    (hE : ((Word.braidE true hx (Obj.atom (unitObj B)) Xe h1).comp (Word.braidE hx true Xe (Obj.atom (unitObj B)) h2)).braids =
      (Word.id (Obj.glue true hx (Obj.atom (unitObj B)) Xe)).braids) :
    IsModif (compNat (Word.braidENat true hx (es := Obj.atom (unitObj B)) (𝟙 (unitObj B)) fx (fun _ => 𝟙 (unitObj B)) ux h1)
        (Word.braidENat hx true (et := Obj.atom (unitObj B)) fx (𝟙 (unitObj B)) ux (fun _ => 𝟙 (unitObj B)) h2))
      (ρ_ (Obj.glueHom true hx (es := Obj.atom (unitObj B)) (𝟙 (unitObj B)) fx (fun _ => 𝟙 (unitObj B)) ux) ≪≫
        (λ_ (Obj.glueHom true hx (es := Obj.atom (unitObj B)) (𝟙 (unitObj B)) fx (fun _ => 𝟙 (unitObj B)) ux)).symm)
      (rebr _ _ hE).hom (syllepsis (unitObj B) Xf).hom := by
  subst ex
  erw [rebr_eq_cell (Cell.idComp (Word.id Xe)) hE]
  exact xcLS1_fe_nu_plain fx

/-- The nu leaf rung at the word level. -/
theorem xcLS1_fe_nu_w (X : Obj (Option B)) (hX : X.isHole = false)
    {hws : ((Word.braid (Obj.atom none) X).comp (Word.braid X (Obj.atom none))).Proper} {hwt : (Word.id ((Obj.atom none).tensor X)).Proper}
    {hm : ((Obj.atom none).tensor X).holes ≤ 1}
    (hE : (((Word.braid (Obj.atom none) X).comp (Word.braid X (Obj.atom none))).erase hws hm).braids =
      ((Word.id ((Obj.atom none).tensor X)).erase hwt hm).braids) :
    IsModif (Word.eraseNat ((Word.braid (Obj.atom none) X).comp (Word.braid X (Obj.atom none))) hws hm)
      (Word.eraseNat (Word.id ((Obj.atom none).tensor X)) hwt hm)
      (rebr _ _ hE).hom (nuW ((Obj.atom none).fill (unitObj B)) (X.fill (unitObj B))).hom :=
  xcLS1_fe_nu hX hE

end BraidedMonoidalBicategory

end Cattrace
