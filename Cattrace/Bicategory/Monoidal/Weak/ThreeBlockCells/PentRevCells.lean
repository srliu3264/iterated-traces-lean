import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.AdjunctionTransport
import Cattrace.Bicategory.AdjunctionTriangle

/-!
# `pentRev` as a modification and as the mate of `pentShiftLeft` (Cells-level bricks)

Four declarations moved byte-identical out of two Openings modules so that the Cells modules that cite them (EvalGenMirrorShiftAssoc,
PentagonInvPairMirrorNatural, PentagonCellPentRev) no longer import Openings modules (in-place layering set, G2 hand et for G1's set, 2026-11-15):
* `pentRev_isModif_weak` from `ThreeBlockOpenings.SortBotLevelsBoxesPentShift` (G2 hand cb): the reversed pentagonator is a modification
  (the weak twin of `SlotUnitForms.Modif.pentRev_isModif`);
* `mate_counit_cancel`, `mate_of_mate_shift` (generic, plain bicategory), `pentShiftLeft_hom_mate`, `pentRev_hom_eq_pentShiftLeft` from
  `ThreeBlockOpenings.EvalLinkPreCells` (G2 hand et): `pentShiftLeft` is the mate of `pentRev` along `a• ⊗ U_W ⊣ a ⊗ U_W`.
Imports: only core modules (the proofs use `IsModif.compUnit₂/compCounit₂` of SlotUnitForms.Modif's generic section, `IsModif.fullMate`,
the modification axioms, `tensorRight_mapAdjunction_unit/counit`, `assocInvAdj_unit/counit`, `Adjunction.left_triangle_explicit`).
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Pentagon

open BraidedMonoidalBicategory (whiskerLeftEquivCounit_isModif whiskerRightEquivCounit_isModif)

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The reversed pentagonator `π• = pentRev` is a modification: at `(f, g, h, k)` its instances satisfy the axiom from the
pasting of the `a•` squares of its source to that of its target (`IsModif.fullMate` with `IsModif.compCounit₂`,
`IsModif.compUnit₂`, `whiskerRightEquivCounit_isModif`, `whiskerLeftEquivCounit_isModif`, `assocCounit_isModif`,
`assocUnit_isModif`, and `pentagonator_isModif`; the weak twin of `Modif.pentRev_isModif`). -/
theorem pentRev_isModif_weak {X X' Y Y' Z Z' W W' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W ⟶ W') :
    IsModif (compNat (whiskerNatLeft f (assocInvNat g h k))
        (compNat (assocInvNat f (g ⊗ₘ h) k) (whiskerNatRight (assocInvNat f g h) k)))
      (compNat (assocInvNat f g (h ⊗ₘ k)) (assocInvNat (f ⊗ₘ g) h k))
      (pentRev X' Y' Z' W').hom (pentRev X Y Z W).hom := by
  have hε := IsModif.compCounit₂ (whiskerRightEquivCounit_isModif (assocCounit_isModif f g h) k)
    (IsModif.compCounit₂ (assocCounit_isModif f (g ⊗ₘ h) k)
      (whiskerLeftEquivCounit_isModif (assocCounit_isModif g h k) f))
  have hη := IsModif.compUnit₂ (assocUnit_isModif (f ⊗ₘ g) h k) (assocUnit_isModif f g (h ⊗ₘ k))
  have hΓ := pentagonator_isModif f g h k
  unfold pentSrcNat pentTgtNat at hΓ
  unfold pentRev
  exact (IsModif.associator_inv _ _ _).comp (IsModif.fullMate hε hη hΓ)

end Pentagon

section MateTriangles

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The mate of `φ : h₁ ≫ h₂ ≫ f ⟶ k` along `f ⊣ g` (unit, then `φ ▷ g`), whiskered back by `f` and closed by the counit, is `φ`. -/
theorem mate_counit_cancel {a b c d : C} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) (h₁ : c ⟶ d) (h₂ : d ⟶ a) {k : c ⟶ b}
    (φ : h₁ ≫ h₂ ≫ f ⟶ k) :
    𝟙 (h₁ ≫ h₂ ≫ f) ⊗≫ (𝟙 (h₁ ≫ h₂) ⊗≫ (h₁ ≫ h₂) ◁ adj.unit ⊗≫ φ ▷ g ⊗≫ 𝟙 (k ≫ g)) ▷ f ⊗≫ k ◁ adj.counit ⊗≫ 𝟙 k =
      φ := by
  calc _ = 𝟙 (h₁ ≫ h₂ ≫ f) ⊗≫ (h₁ ≫ h₂) ◁ (adj.unit ▷ f) ⊗≫ (φ ▷ (g ≫ f) ≫ k ◁ adj.counit) ⊗≫ 𝟙 k := by
        bicategory
    _ = 𝟙 (h₁ ≫ h₂ ≫ f) ⊗≫ (h₁ ≫ h₂) ◁ (adj.unit ▷ f) ⊗≫ ((h₁ ≫ h₂ ≫ f) ◁ adj.counit ≫ φ ▷ 𝟙 b) ⊗≫ 𝟙 k := by
        rw [whisker_exchange]
    _ = 𝟙 (h₁ ≫ h₂ ≫ f) ⊗≫ (h₁ ≫ h₂) ◁ (adj.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit) ⊗≫ φ ▷ 𝟙 b ⊗≫ 𝟙 k := by
        bicategory
    _ = 𝟙 (h₁ ≫ h₂ ≫ f) ⊗≫ (h₁ ≫ h₂) ◁ ((λ_ f).hom ≫ (ρ_ f).inv) ⊗≫ φ ▷ 𝟙 b ⊗≫ 𝟙 k := by
        rw [adj.left_triangle_explicit]
    _ = φ := by bicategory

/-- The shifted mate: the unit of `f₂ ⊣ g₂` in front, and under `f₂ ◁` the unit of `f₁ ⊣ g₁` at the end, `ψ` under `g₂ ◁`, the
counit of `f₂ ⊣ g₂` — equals the plain mate of `ψ` along `f₁ ⊣ g₁` (two whisker exchanges and the triangle identity of `f₂ ⊣ g₂`). -/
theorem mate_of_mate_shift {a₁ b₁ a₂ b₂ e : C} {f₁ : a₁ ⟶ b₁} {g₁ : b₁ ⟶ a₁} (adj₁ : f₁ ⊣ g₁) {f₂ : a₂ ⟶ b₂} {g₂ : b₂ ⟶ a₂}
    (adj₂ : f₂ ⊣ g₂) (h₁ : a₂ ⟶ e) (h₂ : e ⟶ a₁) (k : b₂ ⟶ b₁) (ψ : h₁ ≫ h₂ ≫ f₁ ⟶ f₂ ≫ k) :
    𝟙 (h₁ ≫ h₂) ⊗≫ adj₂.unit ▷ (h₁ ≫ h₂) ⊗≫
        f₂ ◁ ((g₂ ≫ h₁ ≫ h₂) ◁ adj₁.unit ⊗≫ (g₂ ◁ ψ ⊗≫ adj₂.counit ▷ k ⊗≫ 𝟙 k) ▷ g₁) ⊗≫ 𝟙 (f₂ ≫ k ≫ g₁) =
      𝟙 (h₁ ≫ h₂) ⊗≫ (h₁ ≫ h₂) ◁ adj₁.unit ⊗≫ ψ ▷ g₁ ⊗≫ 𝟙 (f₂ ≫ k ≫ g₁) := by
  calc _ = 𝟙 (h₁ ≫ h₂) ⊗≫ (adj₂.unit ▷ ((h₁ ≫ h₂) ≫ 𝟙 a₁) ≫ (f₂ ≫ g₂) ◁ ((h₁ ≫ h₂) ◁ adj₁.unit)) ⊗≫
          f₂ ◁ ((g₂ ◁ ψ ⊗≫ adj₂.counit ▷ k ⊗≫ 𝟙 k) ▷ g₁) ⊗≫ 𝟙 (f₂ ≫ k ≫ g₁) := by
        bicategory
    _ = 𝟙 (h₁ ≫ h₂) ⊗≫ (𝟙 a₂ ◁ ((h₁ ≫ h₂) ◁ adj₁.unit) ≫ adj₂.unit ▷ ((h₁ ≫ h₂) ≫ (f₁ ≫ g₁))) ⊗≫
          f₂ ◁ ((g₂ ◁ ψ ⊗≫ adj₂.counit ▷ k ⊗≫ 𝟙 k) ▷ g₁) ⊗≫ 𝟙 (f₂ ≫ k ≫ g₁) := by
        rw [whisker_exchange]
    _ = 𝟙 (h₁ ≫ h₂) ⊗≫ (h₁ ≫ h₂) ◁ adj₁.unit ⊗≫ (adj₂.unit ▷ ((h₁ ≫ h₂ ≫ f₁) ≫ g₁) ≫ (f₂ ≫ g₂) ◁ (ψ ▷ g₁)) ⊗≫
          f₂ ◁ (adj₂.counit ▷ (k ≫ g₁)) ⊗≫ 𝟙 (f₂ ≫ k ≫ g₁) := by
        bicategory
    _ = 𝟙 (h₁ ≫ h₂) ⊗≫ (h₁ ≫ h₂) ◁ adj₁.unit ⊗≫ (𝟙 a₂ ◁ (ψ ▷ g₁) ≫ adj₂.unit ▷ ((f₂ ≫ k) ≫ g₁)) ⊗≫
          f₂ ◁ (adj₂.counit ▷ (k ≫ g₁)) ⊗≫ 𝟙 (f₂ ≫ k ≫ g₁) := by
        rw [whisker_exchange]
    _ = 𝟙 (h₁ ≫ h₂) ⊗≫ (h₁ ≫ h₂) ◁ adj₁.unit ⊗≫ ψ ▷ g₁ ⊗≫
          (adj₂.unit ▷ f₂ ≫ (α_ f₂ g₂ f₂).hom ≫ f₂ ◁ adj₂.counit) ▷ (k ≫ g₁) ⊗≫ 𝟙 (f₂ ≫ k ≫ g₁) := by
        bicategory
    _ = 𝟙 (h₁ ≫ h₂) ⊗≫ (h₁ ≫ h₂) ◁ adj₁.unit ⊗≫ ψ ▷ g₁ ⊗≫ ((λ_ f₂).hom ≫ (ρ_ f₂).inv) ▷ (k ≫ g₁) ⊗≫
          𝟙 (f₂ ≫ k ≫ g₁) := by
        rw [adj₂.left_triangle_explicit]
    _ = _ := by bicategory

end MateTriangles

section PentRevShift

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `pentShiftLeft` is the mate of `pentRev` along `a•_{X,Y,Z} ⊗ U_W ⊣ a_{X,Y,Z} ⊗ U_W`: insert the unit of the whiskered pair
(`whiskerRightEquivCounit (assocCounit X Y Z) W` inverted), then `pentRev ▷ (a ⊗ U_W)`. -/
theorem pentShiftLeft_hom_mate (X Y Z W : B) :
    (pentShiftLeft X Y Z W).hom =
      𝟙 _ ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W) ◁
          (((tensorFun B).mapId (X ⊗ (Y ⊗ Z), W)).inv ≫ (tensorFun B).map₂ ((assocCounit X Y Z).inv ×ₘ 𝟙 (𝟙 W)) ≫
            (tensorRightComp (assocInv X Y Z) (assoc X Y Z) W).inv) ⊗≫
        (pentRev X Y Z W).hom ▷ (assoc X Y Z ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
  have g2 := mate_of_mate_shift ((tensorRight W).mapAdjunction (assocInvAdj X Y Z)) (assocInvAdj X Y (Z ⊗ W))
    (𝟙 X ⊗ₘ assocInv Y Z W) (assocInv X (Y ⊗ Z) W) (assocInv (X ⊗ Y) Z W) (pentRev X Y Z W).hom
  rw [tensorRight_mapAdjunction_unit] at g2
  simp only [assocInvAdj_unit, assocInvAdj_counit, tensorRight_map, tensorRight_obj] at g2
  refine Eq.trans ?_ g2
  simp only [pentShiftLeft, pentVar₂Mirror, varTgtLast, varSrcFirst, whiskerRightEquivCounit, bicategoricalIsoComp, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Iso.refl_hom, Iso.refl_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Category.assoc]
  bicategory

/-- `pentRev` is `pentShiftLeft ▷ (a• ⊗ U_W)` closed by the counit of `a ⊗ U_W` against `a• ⊗ U_W` (the cells of
`prefixRegroup` that `rebracketPre` carries as one `pentRev`). -/
theorem pentRev_hom_eq_pentShiftLeft (X Y Z W : B) :
    (pentRev X Y Z W).hom =
      𝟙 _ ⊗≫ (pentShiftLeft X Y Z W).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 W) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ◁
          ((tensorRightComp (assoc X Y Z) (assocInv X Y Z) W).hom ≫
            (tensorFun B).map₂ ((assocUnit X Y Z).inv ×ₘ 𝟙 (𝟙 W)) ≫ ((tensorFun B).mapId ((X ⊗ Y) ⊗ Z, W)).hom) ⊗≫ 𝟙 _ := by
  have g1 := mate_counit_cancel ((tensorRight W).mapAdjunction (assocInvAdj X Y Z)) (𝟙 X ⊗ₘ assocInv Y Z W)
    (assocInv X (Y ⊗ Z) W) (pentRev X Y Z W).hom
  rw [tensorRight_mapAdjunction_unit, tensorRight_mapAdjunction_counit] at g1
  simp only [assocInvAdj_unit, assocInvAdj_counit, tensorRight_map, tensorRight_obj] at g1
  rw [pentShiftLeft_hom_mate]
  refine g1.symm.trans ?_
  bicategory

end PentRevShift

end Cattrace.MonoidalBicategory
