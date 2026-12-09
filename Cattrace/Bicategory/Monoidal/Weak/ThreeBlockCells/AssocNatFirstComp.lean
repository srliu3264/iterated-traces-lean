import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural

/-!
# The first-slot naturality square of `a` at a composite (brick for R4a, Phase C)

STATEMENTS by G1 hand LA (2026-11-18, 04:xxZ), typechecked with `sorry`; the proofs are a text-protocol item. Generic over
`MonoidalBicategoryStruct`. `assocNatFirst g A W : ((g ⊗ U_A) ⊗ U_W) ⊙ a_{Y,A,W} ≅ a_{X,A,W} ⊙ (g ⊗ U_{A⊗W})` (PentagonInvPairNatural) is
`assocNat g 𝟙 𝟙` with the unit constraint `tensorIdRight g A W` behind it. At a COMPOSITE `f ≫ g` it is the two squares at `g` and `f` with the
tensorators of the two bracketings — `tensorRightComp f g A` under `− ⊗ U_W` (`(tensorFun B).map₂ (… ×ₘ 𝟙 (𝟙 W))`) and
`tensorRightComp (f ⊗ U_A) (g ⊗ U_A) W` on the source side, `tensorRightComp f g (A ⊗ W)` on the target side.

Proof in words: `assocNatFirst (f ≫ g) = assocNat (f ≫ g) 𝟙 𝟙 ≪≫ whiskerLeftIso a (tensorIdRight (f ≫ g) A W)`; `assocNat_comp_id_id_hom`
(AssocSlotComp) gives `assocNat (f ≫ g) 𝟙 𝟙` as the two squares `assocNat g 𝟙 𝟙`, `assocNat f 𝟙 𝟙` between the source tensorators and the
constraint `χ⁻¹_{(f,U_A⊗U_W),(g,U_A⊗U_W)} ; tensorRightComp U_A U_A W ; ⊗.map₂ (λ_{U_A}, 𝟙)` in the second slot; that constraint followed by
`tensorIdRight (f ≫ g) A W` is `tensorIdRight g` under `f ⊗ (U_A ⊗ U_W)`, `tensorIdRight f` over `g ⊗ U_{A⊗W}` and the tensorator
`tensorRightComp f g (A ⊗ W)` (`tensorIdRight_comp_tensorRightComp_hom`, KappaMirrorGenericCellsComp); `tensorIdRight g` then joins
`assocNat g 𝟙 𝟙` (one `whisker_exchange` past `assocNat f 𝟙 𝟙 ▷ …`), `tensorIdRight f` joins `assocNat f 𝟙 𝟙`; `bicategory` for the glue.
The `inv` form is the `hom` form read backwards (`Iso.inv` of both sides — `← Iso.inv_eq_inv`/`IsIso.inv_comp` — or the same proof with
`assocNat_comp_id_id_hom` inverted).

USE in R4a Phase C (hand LA): the right side's `rebracketPostB`-square `assocNat φ 𝟙 𝟙` inverted, `φ = a•_{X',Bx,Y} ⊙ (a•_{X',X,Y'} ⊗ U_Y) ⊙
a_{Ex,Y',Y}` (the closing word of `closeOpen`; TailPentagonPairY6E atoms 19–20 `tensorIdRight⁻¹`, `assocNat⁻¹` = `(assocNatFirst φ Z' Z).inv`),
is split into the three squares at `a•_{X',Bx,Y}`, `a•_{X',X,Y'} ⊗ U_Y`, `a_{Ex,Y',Y}` that the left side L⁵ carries one by one
(TailPentagonPairY4K atoms 16–17, 28, 32–33): `assocNatFirst_comp_inv` with `f := a•_{X',Bx,Y}`, `g := (a•_{X',X,Y'} ⊗ U_Y) ≫ a_{Ex,Y',Y}`,
`A := Z'`, `W := Z`, then again with `f := a•_{X',X,Y'} ⊗ U_Y`, `g := a_{Ex,Y',Y}`.

Namespace `Cattrace.MonoidalBicategory`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- **The first-slot a-square at a composite, `hom`**: `assocNatFirst (f ≫ g) A W` is the source tensorators (`tensorRightComp f g A`
under `− ⊗ U_W`, then `tensorRightComp (f ⊗ U_A) (g ⊗ U_A) W`, both inverted), the square at `g` under `(f ⊗ U_A) ⊗ U_W`, the square at `f`
over `g ⊗ U_{A⊗W}`, and the target tensorator `tensorRightComp f g (A ⊗ W)` under `a_{X₀,A,W}`. -/
theorem assocNatFirst_comp_hom {X₀ X₁ X₂ : B} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (A W : B) :
    (assocNatFirst (f ≫ g) A W).hom =
      ((tensorFun B).map₂ ((tensorRightComp f g A).inv ×ₘ 𝟙 (𝟙 W) :
            ((f ≫ g) ⊗ₘ 𝟙 A) ×ₘ 𝟙 W ⟶ ((f ⊗ₘ 𝟙 A) ≫ (g ⊗ₘ 𝟙 A)) ×ₘ 𝟙 W) ≫
          (tensorRightComp (f ⊗ₘ 𝟙 A) (g ⊗ₘ 𝟙 A) W).inv) ▷ assoc X₂ A W ≫
        (α_ ((f ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) (assoc X₂ A W)).hom ≫
        ((f ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ◁ (assocNatFirst g A W).hom ≫
        (α_ ((f ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) (assoc X₁ A W) (g ⊗ₘ 𝟙 (A ⊗ W))).inv ≫
        (assocNatFirst f A W).hom ▷ (g ⊗ₘ 𝟙 (A ⊗ W)) ≫
        (α_ (assoc X₀ A W) (f ⊗ₘ 𝟙 (A ⊗ W)) (g ⊗ₘ 𝟙 (A ⊗ W))).hom ≫
        assoc X₀ A W ◁ (tensorRightComp f g (A ⊗ W)).hom := by
  have key := tensorIdRight_comp_tensorRightComp_hom W A f g
  have ex := whisker_exchange (assocNat f (𝟙 A) (𝟙 W)).hom (tensorIdRight g A W).hom
  calc _ = (assocNat (f ≫ g) (𝟙 A) (𝟙 W)).hom ≫ (assoc X₀ A W) ◁ (tensorIdRight (f ≫ g) A W).hom := by
        simp only [assocNatFirst, Iso.trans_hom, whiskerLeftIso_hom]
    _ = ((tensorFun B).map₂ ((tensorRightComp f g A).inv ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (f ⊗ₘ 𝟙 A) (g ⊗ₘ 𝟙 A) W).inv) ▷ (assoc X₂ A W) ≫ (α_ ((f ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) (assoc X₂ A W)).hom ≫ ((f ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ◁ (assocNat g (𝟙 A) (𝟙 W)).hom ≫ (α_ ((f ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) (assoc X₁ A W) (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W))).inv ≫ (assocNat f (𝟙 A) (𝟙 W)).hom ▷ (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ (α_ (assoc X₀ A W) (f ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W))).hom ≫
          (assoc X₀ A W) ◁ ((f ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ (tensorIdRight g A W).hom ≫ (tensorIdRight f A W).hom ▷ (g ⊗ₘ 𝟙 (A ⊗ W)) ≫ (tensorRightComp f g (A ⊗ W)).hom) := by
        rw [assocNat_comp_id_id_hom]
        simp only [Category.assoc]
        rw [← whiskerLeft_comp]
        simp only [Category.assoc]
        rw [key]
    _ = ((tensorFun B).map₂ ((tensorRightComp f g A).inv ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (f ⊗ₘ 𝟙 A) (g ⊗ₘ 𝟙 A) W).inv) ▷ (assoc X₂ A W) ≫ (α_ ((f ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) (assoc X₂ A W)).hom ≫ ((f ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ◁ (assocNat g (𝟙 A) (𝟙 W)).hom ≫ (α_ ((f ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) (assoc X₁ A W) (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W))).inv ≫ ((assocNat f (𝟙 A) (𝟙 W)).hom ▷ (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫ ((assoc X₀ A W) ≫ (f ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W))) ◁ (tensorIdRight g A W).hom) ≫ (α_ (assoc X₀ A W) (f ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) (g ⊗ₘ 𝟙 (A ⊗ W))).hom ≫
          (assoc X₀ A W) ◁ ((tensorIdRight f A W).hom ▷ (g ⊗ₘ 𝟙 (A ⊗ W))) ≫ (assoc X₀ A W) ◁ (tensorRightComp f g (A ⊗ W)).hom := by
        bicategory
    _ = ((tensorFun B).map₂ ((tensorRightComp f g A).inv ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (f ⊗ₘ 𝟙 A) (g ⊗ₘ 𝟙 A) W).inv) ▷ (assoc X₂ A W) ≫ (α_ ((f ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) (assoc X₂ A W)).hom ≫ ((f ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ◁ (assocNat g (𝟙 A) (𝟙 W)).hom ≫ (α_ ((f ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) (assoc X₁ A W) (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W))).inv ≫ ((((f ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (assoc X₁ A W)) ◁ (tensorIdRight g A W).hom ≫ (assocNat f (𝟙 A) (𝟙 W)).hom ▷ (g ⊗ₘ 𝟙 (A ⊗ W))) ≫ (α_ (assoc X₀ A W) (f ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) (g ⊗ₘ 𝟙 (A ⊗ W))).hom ≫
          (assoc X₀ A W) ◁ ((tensorIdRight f A W).hom ▷ (g ⊗ₘ 𝟙 (A ⊗ W))) ≫ (assoc X₀ A W) ◁ (tensorRightComp f g (A ⊗ W)).hom := by
        rw [← ex]
    _ = _ := by
        simp only [assocNatFirst, Iso.trans_hom, whiskerLeftIso_hom]
        bicategory

/-- **The first-slot a-square at a composite, `inv`** (`assocNatFirst_comp_hom` read backwards): `tensorRightComp f g (A ⊗ W)` inverted under
`a_{X₀,A,W}`, the square at `f` inverted over `g ⊗ U_{A⊗W}`, the square at `g` inverted under `(f ⊗ U_A) ⊗ U_W`, then the tensorators
`tensorRightComp (f ⊗ U_A) (g ⊗ U_A) W` and `tensorRightComp f g A` under `− ⊗ U_W` over `a_{X₂,A,W}`. -/
theorem assocNatFirst_comp_inv {X₀ X₁ X₂ : B} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (A W : B) :
    (assocNatFirst (f ≫ g) A W).inv =
      assoc X₀ A W ◁ (tensorRightComp f g (A ⊗ W)).inv ≫
        (α_ (assoc X₀ A W) (f ⊗ₘ 𝟙 (A ⊗ W)) (g ⊗ₘ 𝟙 (A ⊗ W))).inv ≫
        (assocNatFirst f A W).inv ▷ (g ⊗ₘ 𝟙 (A ⊗ W)) ≫
        (α_ ((f ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) (assoc X₁ A W) (g ⊗ₘ 𝟙 (A ⊗ W))).hom ≫
        ((f ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ◁ (assocNatFirst g A W).inv ≫
        (α_ ((f ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) (assoc X₂ A W)).inv ≫
        ((tensorRightComp (f ⊗ₘ 𝟙 A) (g ⊗ₘ 𝟙 A) W).hom ≫
          (tensorFun B).map₂ ((tensorRightComp f g A).hom ×ₘ 𝟙 (𝟙 W) :
            ((f ⊗ₘ 𝟙 A) ≫ (g ⊗ₘ 𝟙 A)) ×ₘ 𝟙 W ⟶ ((f ≫ g) ⊗ₘ 𝟙 A) ×ₘ 𝟙 W)) ▷ assoc X₂ A W := by
  have hS : (tensorFun B).map₂ (((tensorRightComp f g A).inv ×ₘ 𝟙 (𝟙 W)) ≫ ((tensorRightComp f g A).hom ×ₘ 𝟙 (𝟙 W))) =
      (tensorFun B).map₂ (𝟙 (((f ≫ g) ⊗ₘ 𝟙 A) ×ₘ 𝟙 W)) := by
    congr 1
    exact Prod.ext (by simp) (by simp)
  apply Iso.inv_ext
  rw [assocNatFirst_comp_hom]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc,
    ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
  rw [hS, PrelaxFunctor.map₂_id, id_whiskerRight]

end Cattrace.MonoidalBicategory
