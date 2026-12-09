import Cattrace.Bicategory.Monoidal.Struct

/-!
# S2° toolkit (1): the pseudonaturality 2-cells of the unitors at a composite 1-cell

Generic over `MonoidalBicategoryStruct` (so over the fully weak class and the quasistrict one alike): the
composition constraints of the unit-strand pseudofunctors `X ↦ X ⊗ I`, `X ↦ I ⊗ X` are the tensorators
`tensorRightComp`, `tensorLeftComp` (inverted), and the pseudonaturality 2-cell of `R`, `R⁻¹`, `L`, `L⁻¹` at a
composite `f ≫ g` is the pasting of the cells at `f` and `g` with those tensorators — the field
`StrongTrans.naturality_comp` of Mathlib read at these pseudofunctors (DAG node
`lem_strong_trans_naturality_composite` (1), the binary case `iterNat_comp_of_of`). Step S2° of the residue twins
`lem_shadow_three_block_openings_agree_{upper,lower}_weak` and `lem_shadow_three_block_swaps_compose_{upper,lower}_weak`
uses these to split the cells `k2Mirror`, `k5Mirror`, `k9Mirror`, `k18Mirror` (and their lower-side originals) at the
composite boxes `F = f_j ⊙ (T_{j+1} ⊙ f_{j+1})`. Source for the cells: Stay, `ccb.tex` lines 690-702, 837-840 (the
unitors as pseudonatural adjoint equivalences); the paper's Definition 6.3 (`iterated_traces.tex` lines 965-978).

Provenance: G2 hands rightB and bc proved these independently on 2026-11-13 (bc: `leftUnitSource_mapComp_inv`,
`lunitInvNat_comp`, `rightUnitSource_mapComp_hom`, `runitNat_comp` in lean/.sandbox/G2/residue_design/S2_from_bc.lean, by
`rw [naturality_comp_hom]` then `show` of the well-typed form); this module is the one copy for the family. Correspondence:
bc's `lunitInvNat_comp` = `lunitInvNat_comp_hom`, bc's `runitNat_comp` = `runitNat_comp_hom` (same statements up to the
explicit associator arguments), bc's `rightUnitSource_mapComp_hom` = the component form below of the `Iso` lemma; bc's `leftUnitSource_mapComp_inv` is NOT restated: the library's
`Cattrace.MonoidalBicategory.leftUnitSource_mapComp_inv` (UnitEndomorphismMultiplication l. 399, cast-free, an in-place row of the Defs set) is its
special case `X Y : I ⟶ I`; the general component form is `rw [leftUnitSource_mapComp, Iso.symm_inv]`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The composition constraint of the unit-strand pseudofunctor `X ↦ X ⊗ I` (`rightUnitSource`, the source of `R`)
at `f, g` is the inverse of the tensorator `tensorRightComp f g I : (f ⊗ₘ 𝟙 I) ≫ (g ⊗ₘ 𝟙 I) ≅ (f ≫ g) ⊗ₘ 𝟙 I`:
`Pseudofunctor.comp_mapComp` with `Prod.sectL`'s constraint `(𝟙, (λ_ (𝟙 I))⁻¹)`. -/
theorem rightUnitSource_mapComp {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (rightUnitSource B (tensorFun B) (unitObj B)).mapComp f g = (tensorRightComp f g (unitObj B)).symm := by
  ext
  simp only [Pseudofunctor.comp_mapComp, Iso.symm_hom, tensorRightComp, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
  rfl

/-- The composition constraint of the unit-strand pseudofunctor `X ↦ I ⊗ X` (`leftUnitSource`, the source of `L`)
at `f, g` is the inverse of `tensorLeftComp I f g : (𝟙 I ⊗ₘ f) ≫ (𝟙 I ⊗ₘ g) ≅ 𝟙 I ⊗ₘ (f ≫ g)`: `Prod.sectR`'s
constraint is `((ρ_ (𝟙 I))⁻¹, 𝟙)` and `ρ_ (𝟙 I) = λ_ (𝟙 I)` (`Bicategory.unitors_equal`). -/
theorem leftUnitSource_mapComp {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (leftUnitSource B (tensorFun B) (unitObj B)).mapComp f g = (tensorLeftComp (unitObj B) f g).symm := by
  have e : λ_ (𝟙 (unitObj B)) = ρ_ (𝟙 (unitObj B)) := Iso.ext unitors_equal
  ext
  simp only [Pseudofunctor.comp_mapComp, Iso.symm_hom, tensorLeftComp, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, e]
  rfl

/-- The component form of `rightUnitSource_mapComp` (bc's `rightUnitSource_mapComp_hom`, S2_from_bc.lean; here a
corollary). -/
theorem rightUnitSource_mapComp_hom {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((rightUnitSource B (tensorFun B) (unitObj B)).mapComp f g).hom = (tensorRightComp f g (unitObj B)).inv := by
  rw [rightUnitSource_mapComp, Iso.symm_hom]

/-- `R⁻¹_{(f ≫ g)}` as the pasting of `R⁻¹_{(g)}` and `R⁻¹_{(f)}` with the tensorator `tensorRightComp f g I`
(`StrongTrans.naturality_comp` of `(runitEquiv B).inv`, whose source is the identity pseudofunctor and whose target
is `rightUnitSource`): the cell inside `k2Mirror dR F` and `k5Mirror` of `ShadowRearrangementUpper` at a composite
box `F = f ≫ g`. -/
theorem runitInvNat_comp_hom {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((runitEquiv B).inv.naturality (f ≫ g)).hom =
      (α_ f g (runitInv Z)).hom ≫ f ◁ ((runitEquiv B).inv.naturality g).hom ≫ (α_ _ _ _).inv ≫
        ((runitEquiv B).inv.naturality f).hom ▷ (g ⊗ₘ 𝟙 (unitObj B)) ≫ (α_ _ _ _).hom ≫
        runitInv X ◁ (tensorRightComp f g (unitObj B)).hom := by
  have h := (runitEquiv B).inv.naturality_comp_hom f g
  rw [rightUnitSource_mapComp, Iso.symm_inv, Pseudofunctor.id_mapComp, Iso.refl_hom] at h
  erw [id_whiskerRight, Category.id_comp] at h
  exact h

/-- `L_{(f ≫ g)}` as the pasting of `L_{(g)}` and `L_{(f)}` with the tensorator `tensorLeftComp I f g`
(`StrongTrans.naturality_comp` of `(lunitEquiv B).hom`, source `leftUnitSource`, target the identity): the cell
inside `k9Mirror dR G`, `w9Mirror` and `k18Mirror` at a composite box `G = f ≫ g`. -/
theorem lunitNat_comp_hom {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (lunitNat (f ≫ g)).hom =
      (tensorLeftComp (unitObj B) f g).inv ▷ lunit Z ≫ (α_ _ _ _).hom ≫
        (𝟙 (unitObj B) ⊗ₘ f) ◁ (lunitNat g).hom ≫ (α_ _ _ _).inv ≫ (lunitNat f).hom ▷ g ≫ (α_ _ _ _).hom := by
  have h := (lunitEquiv B).hom.naturality_comp_hom f g
  rw [leftUnitSource_mapComp, Iso.symm_hom, Pseudofunctor.id_mapComp, Iso.refl_inv] at h
  erw [whiskerLeft_id, Category.comp_id] at h
  exact h

/-- `R_{(f ≫ g)}` as the pasting of `R_{(g)}` and `R_{(f)}` with the tensorator `tensorRightComp f g I`
(`StrongTrans.naturality_comp` of `(runitEquiv B).hom`). -/
theorem runitNat_comp_hom {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (runitNat (f ≫ g)).hom =
      (tensorRightComp f g (unitObj B)).inv ▷ runit Z ≫ (α_ _ _ _).hom ≫
        (f ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat g).hom ≫ (α_ _ _ _).inv ≫ (runitNat f).hom ▷ g ≫ (α_ _ _ _).hom := by
  have h := (runitEquiv B).hom.naturality_comp_hom f g
  rw [rightUnitSource_mapComp, Iso.symm_hom, Pseudofunctor.id_mapComp, Iso.refl_inv] at h
  erw [whiskerLeft_id, Category.comp_id] at h
  exact h

/-- `L⁻¹_{(f ≫ g)}` as the pasting of `L⁻¹_{(g)}` and `L⁻¹_{(f)}` with the tensorator `tensorLeftComp I f g`
(`StrongTrans.naturality_comp` of `(lunitEquiv B).inv`). -/
theorem lunitInvNat_comp_hom {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((lunitEquiv B).inv.naturality (f ≫ g)).hom =
      (α_ f g (lunitInv Z)).hom ≫ f ◁ ((lunitEquiv B).inv.naturality g).hom ≫ (α_ _ _ _).inv ≫
        ((lunitEquiv B).inv.naturality f).hom ▷ (𝟙 (unitObj B) ⊗ₘ g) ≫ (α_ _ _ _).hom ≫
        lunitInv X ◁ (tensorLeftComp (unitObj B) f g).hom := by
  have h := (lunitEquiv B).inv.naturality_comp_hom f g
  rw [leftUnitSource_mapComp, Iso.symm_inv, Pseudofunctor.id_mapComp, Iso.refl_hom] at h
  erw [id_whiskerRight, Category.id_comp] at h
  exact h

end Cattrace.MonoidalBicategory
