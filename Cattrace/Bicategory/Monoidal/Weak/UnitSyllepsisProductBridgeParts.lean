import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e5a
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeakBricks
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct

/-!
# Three parts of the bridge to the unit-syllepsis product: (B3), (B4), (B5)

Three theorems, proved, no `sorry` (proved by SHEAF G4 hand UN, 2026-12-02). The labels are those under which the bridge
`unitSyllepsisProduct_of_hexProduct` (`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProductBridge`) cites them; its fourth part,
(B8), is `lunitNat_pair_counit_residue` of `Cattrace.Bicategory.Monoidal.Weak.LunitNatCounit`. `I` is the unit 0-cell, `U_W` the identity
1-cell, `b` the braiding, `L_X`, `R_X` the unitors, `u_X : b_{I,X} ⊙ R_X ≅ L_X` the unit cell `braidUnitUIso X`, `ν` the syllepsis.

* (B3) `braidNat_lunit_fst_eq X Z` — THE FACE: the pseudonaturality square of the braiding at `(L_X, U_Z)` is the pasting
  (`squarePaste`) of its squares at `(b_{I,X}, U_Z)` and at `(R_X, U_Z)`, between `(u_X ⊗ U_Z)⁻¹` (`trComp₂₁ (braidUnitUIso X) Z`, whiskered by
  `b_{X,Z}`) and `U_Z ⊗ u_X` (`tlComp₂₁ Z (braidUnitUIso X)`, behind `b_{I⊗X,Z}`). Typed over and binds
  `BraidedMonoidalBicategoryHexStructWeak`. Proof: the two second-slot bricks of the braiding's pseudonaturality, N1ᵐ
  `braidNat_conj_id_weak` at `u_X` and N2ᵐ `braidNat_comp_id_weak` at `(b_{I,X}, R_X)`
  (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e5a`).
* (B4) `tlComp₂₁_pair_counit W ζ u ν h` — for 1-cells `p : A ⟶ C`, `q : C ⟶ A`, `l : A ⟶ D`, `r : C ⟶ D` and 2-isomorphisms `ζ : q ⊙ l ≅ r`,
  `u : p ⊙ r ≅ l`, `ν : p ⊙ q ≅ 𝟙`: a relation `a° ; (p ◁ ζ) ; u = (ν ▷ l) ; l°` (the hypothesis `h`; the shape of the unit syllepsis relation
  `syllepsis_unit_left_weak`) holds under `U_W ⊗ −`: `a° ; ((U_W ⊗ p) ◁ (U_W ⊗ ζ)) ; (U_W ⊗ u) = ((U_W ⊗ ν) ▷ (U_W ⊗ l)) ; l°`, with `tlComp₂₁ W ζ`,
  `tlComp₂₁ W u` and `whiskerLeftEquivCounit W ν`. Typed over and binds `MonoidalBicategoryWeak`. Proof: the pseudofunctor laws of
  `U_W ⊗ −` on 2-cells (`tensorLeftHom₁₁_comp`, `_associator`, `_whiskerLeft`, `_whiskerRight`, `_leftUnitor`,
  `Cattrace/Bicategory/Monoidal/SyllepsisUnitLeftWeakBricks.lean`; `tensorLeft_mapComp_eq`, `tensorLeft_mapId`,
  `Cattrace/Bicategory/Monoidal/TensorWith.lean`).
* (B5) `syllepsisSrcNat_inv_eq f g` — the modification axiom of the syllepsis, solved for the inverse of the pasted square of the two
  braidings: `(syllepsisSrcNat f g)⁻¹ = (ν_{X,Y} ▷ (f ⊗ g)) ; l° ; r°⁻¹ ; ((f ⊗ g) ◁ ν_{X',Y'}⁻¹)`. Typed over and binds
  `SyllepticMonoidalBicategoryStructWeak`. Proof: the class field `syllepsis_naturality f g`.

**Source.** No document states them; they are formal consequences of the pseudonaturality of the braiding, of the pseudofunctor
`U_W ⊗ −` and of the modification axiom of the syllepsis.

**The consumer.** The bridge takes (B3) at `(X, Z)`, (B4) at `W = Z` with `ζ_X`, `u_X`, `ν_{I,X}` and the landed `syllepsis_unit_left_weak X`,
and (B5) at `(L_X, U_Z)`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Face

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- **(B3) The face**: `b_{(L_X, U_Z)}` is `(u_X ⊗ U_Z)⁻¹`, the pasting of `b_{(b_{I,X}, U_Z)}` and `b_{(R_X, U_Z)}`, and `U_Z ⊗ u_X`. -/
theorem braidNat_lunit_fst_eq (X Z : B) :
    braidNat (lunit X) (𝟙 Z) =
      whiskerRightIso (trComp₂₁ (braidUnitUIso X) Z).symm (braid X Z) ≪≫
        squarePaste (braidNat (braid (unitObj B) X) (𝟙 Z)) (braidNat (runit X) (𝟙 Z)) ≪≫
        whiskerLeftIso (braid (unitObj B ⊗ X) Z) (tlComp₂₁ Z (braidUnitUIso X)) := by
  rw [braidNat_conj_id_weak Z (braidUnitUIso X), braidNat_comp_id_weak Z (braid (unitObj B) X) (runit X)]
  ext
  simp only [trComp₂₁, tlComp₂₁, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]

end Face

section TensorLeftCounit

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **(B4)** A relation of the shape of the unit syllepsis relation holds under `U_W ⊗ −`. -/
theorem tlComp₂₁_pair_counit (W : B) {A C D : B} {p : A ⟶ C} {q : C ⟶ A} {l : A ⟶ D} {r : C ⟶ D}
    (ζ : q ≫ l ≅ r) (u : p ≫ r ≅ l) (ν : p ≫ q ≅ 𝟙 A)
    (h : (α_ p q l).hom ≫ p ◁ ζ.hom ≫ u.hom = ν.hom ▷ l ≫ (λ_ l).hom) :
    (α_ (𝟙 W ⊗ₘ p) (𝟙 W ⊗ₘ q) (𝟙 W ⊗ₘ l)).hom ≫ (𝟙 W ⊗ₘ p) ◁ (tlComp₂₁ W ζ).hom ≫ (tlComp₂₁ W u).hom =
      (whiskerLeftEquivCounit W ν).hom ▷ (𝟙 W ⊗ₘ l) ≫ (λ_ (𝟙 W ⊗ₘ l)).hom := by
  have e1 : (tlComp₂₁ W ζ).hom = (tensorLeftComp W q l).hom ≫ tensorLeftHom₁₁ W ζ.hom := rfl
  have e2 : (tlComp₂₁ W u).hom = (tensorLeftComp W p r).hom ≫ tensorLeftHom₁₁ W u.hom := rfl
  have e3 : (whiskerLeftEquivCounit W ν).hom =
      (tensorLeftComp W p q).hom ≫ tensorLeftHom₁₁ W ν.hom ≫ ((tensorFun B).mapId (W, A)).hom := rfl
  have hF := congrArg (tensorLeftHom₁₁ W) h
  simp only [tensorLeftHom₁₁_comp, tensorLeftHom₁₁_associator, tensorLeftHom₁₁_whiskerLeft, tensorLeftHom₁₁_whiskerRight,
    tensorLeftHom₁₁_leftUnitor] at hF
  simp only [tensorLeftChi, tensorLeftIota, tensorLeft_mapComp_eq, tensorLeft_mapId, Iso.symm_hom, Iso.symm_inv,
    Category.assoc, Iso.hom_inv_id_assoc] at hF
  have hF' := (cancel_epi (tensorLeftComp W (p ≫ q) l).inv).1 hF
  rw [e1, e2, e3]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← hF']
  simp only [hom_inv_whiskerRight_assoc]

end TensorLeftCounit

section SyllepsisNat

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **(B5)** The modification axiom of the syllepsis, solved for the inverse of the pasted pseudonaturality square. -/
theorem syllepsisSrcNat_inv_eq {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (syllepsisSrcNat f g).inv =
      (syllepsis X Y).hom ▷ (f ⊗ₘ g) ≫ (λ_ (f ⊗ₘ g)).hom ≫ (ρ_ (f ⊗ₘ g)).inv ≫ (f ⊗ₘ g) ◁ (syllepsis X' Y').inv := by
  have h := SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality f g
  refine (cancel_epi (syllepsisSrcNat f g).hom).1 ?_
  rw [Iso.hom_inv_id, ← Category.assoc, ← h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv]

end SyllepsisNat

end BraidedMonoidalBicategory

end Cattrace
