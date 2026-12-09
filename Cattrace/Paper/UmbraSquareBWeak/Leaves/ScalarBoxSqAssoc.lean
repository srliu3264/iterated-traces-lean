import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSquares
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxTransfer
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqBlock
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxAssoc
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp3
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShiftAssoc
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The centrality of the right scalar box at the associator is the naturality of `a` at the box — the proof of `ScalarBoxSqAssoc X Y Z s`

One theorem, two lemmas and two formal lemmas, proved, no `sorry` (proved by SHEAF G4 hand RF3, 2026-12-02):

`TwoDualizableData.scalarBoxSqAssoc (X Y Z : B) (s : I ⟶ I) : ScalarBoxSqAssoc X Y Z s`.

The proposition is that of its statement module, unchanged (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSquares`,
where it is numbered (Q3)): with `[s]_Z` the right scalar box, `sbn` its centrality and `STL` its reading under `U ⊗ −`
(`Cattrace.ScalarBox.scalarBox`, `Cattrace.ScalarBox.scalarBoxNat`, `Cattrace.ScalarBox.scalarBoxTensorLeft`, `Cattrace.Bicategory.Monoidal.ScalarBox`),

`STL(X ⊗ Y, Z) ▷ a_{X,Y,Z} ≫ sbn(a_{X,Y,Z})` is the pseudonaturality cell of `a` at `(U_X, U_Y, [s]_Z)` with a unit constraint of `⊗`
(`Cattrace.ZigzagBraided.zpAssocIdLeft X Y [s]_Z`, `Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`), then
`a ◁ ((U_X ⊗ STL(Y, Z)) ; STL(X, Y ⊗ Z))`.

## The proof

By the transfer `scalarBoxSquare_of_shiftCell` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxTransfer`) at
`ℓ = a_{X,Y,Z}` the square follows from its hypothesis about the bare block `U ⊗ s`, which is the formal lemma `scalarBoxSqAssoc_transfer_abs` (any
bicategory) at four facts:

* the landed evaluator shift at the associator in letters, `shiftCell_assoc X Y Z s`, and the landed
  `rightTwoUnitor_runitNat_assoc_inv X Y Z` (the naturality of `a ⊙ (U ⊗ R)` at the associator, inverse form); both in
  `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShiftAssoc`;
* `MonoidalBicategory.k16Gen_window_boxOfRunit X Y Z s` — the pseudonaturality cell of `a` at `(U_X, U_Y, −)` (`k16Gen X Y −`,
  `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells`) at the 2-cell `boxOfRunit Z s`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`): the box behind `U_{X⊗Y} ⊗ R_Z` against the box behind
  `U_X ⊗ (U_Y ⊗ R_Z)`. It is the formal lemma `blockInterchange_window_abs` of
  `Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqBlock` at the landed `k16Gen_comp_inv`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2`: `k16Gen` at a composite) and `k16Gen_natural`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp3`: its naturality in the third 1-cell);
* `MonoidalBicategory.tensorLeft_evalWindow_inv_boxOfRunit X Y Z s` — the mate square `evalWindow_inv_boxOfRunit Y Z s` of the
  transfer module carried through the pseudofunctor `U_X ⊗ −` (`tensorLeft X`, `tensorLeft_mapComp_eq`,
  `Cattrace.Bicategory.Monoidal.TensorWith`), by the formal lemma `scalarBoxMateSquare_transport_abs` (a mate square carried through any
  pseudofunctor, each cell between the composition constraints).

`Cattrace.ZigzagBraided.zpAssocIdLeft X Y [s]_Z` is the inverse of `k16Gen X Y [s]_Z` (by unfolding), which gives the form of the proposition.

## The class

The theorem binds `SymmetricMonoidalBicategoryWeak`, the class over which the statement module types the proposition; the two
lemmas bind `MonoidalBicategoryWeak`; `scalarBoxSqAssoc_transfer_abs` holds in any bicategory and `scalarBoxMateSquare_transport_abs` for any pseudofunctor between two
bicategories. No braiding and no syllepsis occur.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-! ### Formal lemmas -/

/-- A mate square `hM` (a window `Winv`, a box `bor` behind a 1-cell `rr`, read as a box `borL` behind `u₁`, a comparison `stl` and
`ρ⁻¹`) carried through a pseudofunctor `F`, each cell between the composition constraints of `F`. -/
theorem scalarBoxMateSquare_transport_abs {C : Type u} [Bicategory.{w, v} C] {D : Type u'} [Bicategory.{w', v'} D] (F : Pseudofunctor C D)
    {pI m q : C} {a₀ : pI ⟶ m} {v₁ : m ⟶ m} {u₁ : m ⟶ q} {b₁ : q ⟶ q} {t : pI ⟶ pI} {rr : pI ⟶ q} {box : q ⟶ q}
    {Winv : a₀ ≫ (v₁ ≫ u₁) ⟶ t ≫ rr} {bor : t ≫ rr ⟶ rr ≫ box} {borL : v₁ ≫ u₁ ⟶ u₁ ≫ b₁} {stl : b₁ ⟶ box}
    {ρ : rr ≅ a₀ ≫ u₁}
    (hM : Winv ≫ bor = 𝟙 _ ⊗≫ a₀ ◁ borL ⊗≫ (a₀ ≫ u₁) ◁ stl ⊗≫ ρ.inv ▷ box ⊗≫ 𝟙 _) :
    ((F.map a₀ ◁ (F.mapComp v₁ u₁).inv ≫ (F.mapComp a₀ (v₁ ≫ u₁)).inv) ≫ F.map₂ Winv ≫ (F.mapComp t rr).hom) ≫
      ((F.mapComp t rr).inv ≫ F.map₂ bor ≫ (F.mapComp rr box).hom) ≫
      (F.map₂ ρ.hom ≫ (F.mapComp a₀ u₁).hom) ▷ F.map box =
    F.map a₀ ◁ ((F.mapComp v₁ u₁).inv ≫ F.map₂ borL ≫ (F.mapComp u₁ b₁).hom) ≫ (α_ _ _ _).inv ≫
      (F.map a₀ ≫ F.map u₁) ◁ F.map₂ stl := by
  have hc : ρ.inv ▷ box ≫ ρ.hom ▷ box = 𝟙 _ := by rw [inv_hom_whiskerRight]
  have hM' : Winv ≫ bor ≫ ρ.hom ▷ box ≫ (α_ a₀ u₁ box).hom = a₀ ◁ (borL ≫ u₁ ◁ stl) := by
    calc _ = (Winv ≫ bor) ≫ ρ.hom ▷ box ≫ (α_ a₀ u₁ box).hom := by simp only [Category.assoc]
      _ = 𝟙 _ ⊗≫ a₀ ◁ borL ⊗≫ (a₀ ≫ u₁) ◁ stl ⊗≫ (ρ.inv ▷ box ≫ ρ.hom ▷ box) ⊗≫ 𝟙 _ := by
          rw [hM]; bicategory
      _ = _ := by rw [hc]; bicategory
  have h := congrArg F.map₂ hM'
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, Category.assoc, Iso.inv_hom_id_assoc] at h
  have h2 := congrArg (fun z => z ≫ (F.mapComp a₀ (u₁ ≫ box)).hom ≫ F.map a₀ ◁ (F.mapComp u₁ box).hom ≫
    (α_ _ _ _).inv) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id, Category.comp_id,
    whiskerLeft_comp] at h2
  simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [h2]
  simp

/-- The hypothesis of the transfer about the bare block, at `ℓ = a_{X,Y,Z}`, formally: `hsh` the shift in letters,
`hρ` the unit axiom read backwards, `hW3` the window of the naturality of `a` at the box behind the unitor,
`hS` the lifted mate square. -/
theorem scalarBoxSqAssoc_transfer_abs {C : Type u} [Bicategory.{w, v} C] {p q pI qI mx my m2 : C}
    {ℓ : p ⟶ q} {ℓI : pI ⟶ qI} {aX : pI ⟶ mx} {uX : mx ⟶ p} {vX : mx ⟶ mx} {bX : p ⟶ p}
    {aY : qI ⟶ my} {uY : my ⟶ q} {vY : my ⟶ my} {bY : q ⟶ q}
    {a' : mx ⟶ m2} {a3 : my ⟶ m2} {u2 : m2 ⟶ q} {v2 : m2 ⟶ m2} {b2 : q ⟶ q}
    {rP : pI ⟶ p} {rQ : qI ⟶ q}
    {kR : uX ≫ ℓ ≅ a' ≫ u2} {kV : vX ≫ a' ≅ a' ≫ v2} {kB : bX ≫ ℓ ≅ ℓ ≫ b2}
    {π : ℓI ≫ (aY ≫ a3) ≅ aX ≫ a'} {ρ₂ : uY ≅ a3 ≫ u2}
    {ρX : rP ≅ aX ≫ uX} {ρY : rQ ≅ aY ≫ uY} {rn : ℓI ≫ rQ ≅ rP ≫ ℓ}
    {bLX : vX ≫ uX ≅ uX ≫ bX} {bLY : vY ≫ uY ≅ uY ≫ bY}
    {B2 : v2 ≫ u2 ⟶ u2 ≫ b2} {S2 : b2 ⟶ bY} {Wc : a3 ≫ (v2 ≫ u2) ⟶ vY ≫ uY}
    {sh : (aX ≫ (vX ≫ uX)) ≫ ℓ ⟶ ℓI ≫ (aY ≫ (vY ≫ uY))}
    (hsh : sh = 𝟙 _ ⊗≫ (aX ≫ vX) ◁ kR.hom ⊗≫ aX ◁ (kV.hom ▷ u2) ⊗≫ π.inv ▷ (v2 ≫ u2) ⊗≫ (ℓI ≫ aY) ◁ Wc ⊗≫ 𝟙 _)
    (hρ : ρX.inv ▷ ℓ ≫ rn.inv = 𝟙 _ ⊗≫ aX ◁ kR.hom ⊗≫ π.inv ▷ u2 ⊗≫ ℓI ◁ aY ◁ ρ₂.inv ⊗≫ ℓI ◁ ρY.inv ⊗≫ 𝟙 _)
    (hW3 : (α_ vX uX ℓ).hom ≫ vX ◁ kR.hom ≫ (α_ _ _ _).inv ≫ kV.hom ▷ u2 ≫ (α_ _ _ _).hom ≫ a' ◁ B2 =
      bLX.hom ▷ ℓ ≫ (α_ _ _ _).hom ≫ uX ◁ kB.hom ≫ (α_ _ _ _).inv ≫ kR.hom ▷ b2 ≫ (α_ _ _ _).hom)
    (hS : Wc ≫ bLY.hom ≫ ρ₂.hom ▷ bY = a3 ◁ B2 ≫ (α_ a3 u2 b2).inv ≫ (a3 ≫ u2) ◁ S2) :
    sh ≫ ℓI ◁ (aY ◁ bLY.hom) ≫ ℓI ◁ (α_ aY uY bY).inv ≫ (α_ ℓI (aY ≫ uY) bY).inv ≫
        (ℓI ◁ ρY.inv ≫ rn.hom ≫ ρX.hom ▷ ℓ) ▷ bY =
      (α_ aX (vX ≫ uX) ℓ).hom ≫ aX ◁ (bLX.hom ▷ ℓ) ≫ aX ◁ (α_ uX bX ℓ).hom ≫ (α_ aX uX (bX ≫ ℓ)).inv ≫
        (aX ≫ uX) ◁ (kB.hom ≫ ℓ ◁ S2) ≫ (α_ (aX ≫ uX) ℓ bY).inv := by
  have hTinv : ρX.inv ▷ ℓ ≫ rn.inv ≫ ℓI ◁ ρY.hom =
      𝟙 _ ⊗≫ aX ◁ kR.hom ⊗≫ π.inv ▷ u2 ⊗≫ ℓI ◁ aY ◁ ρ₂.inv ⊗≫ 𝟙 _ := by
    have hcρ : ℓI ◁ ρY.inv ≫ ℓI ◁ ρY.hom = 𝟙 _ := by rw [whiskerLeft_inv_hom]
    calc _ = (ρX.inv ▷ ℓ ≫ rn.inv) ≫ ℓI ◁ ρY.hom := by simp only [Category.assoc]
      _ = 𝟙 _ ⊗≫ aX ◁ kR.hom ⊗≫ π.inv ▷ u2 ⊗≫ ℓI ◁ aY ◁ ρ₂.inv ⊗≫ (ℓI ◁ ρY.inv ≫ ℓI ◁ ρY.hom) ⊗≫ 𝟙 _ := by
          rw [hρ]; bicategory
      _ = _ := by rw [hcρ]; bicategory
  have hN : (𝟙 _ ⊗≫ ℓI ◁ aY ◁ ρ₂.hom ⊗≫ π.hom ▷ u2 ⊗≫ aX ◁ kR.inv ⊗≫ 𝟙 _ : ℓI ≫ (aY ≫ uY) ⟶ (aX ≫ uX) ≫ ℓ) ≫
      (ρX.inv ▷ ℓ ≫ rn.inv ≫ ℓI ◁ ρY.hom) = 𝟙 _ := by
    have c1 : aX ◁ kR.inv ≫ aX ◁ kR.hom = 𝟙 _ := by rw [whiskerLeft_inv_hom]
    have c2 : π.hom ▷ u2 ≫ π.inv ▷ u2 = 𝟙 _ := by rw [hom_inv_whiskerRight]
    have c3 : ℓI ◁ aY ◁ ρ₂.hom ≫ ℓI ◁ aY ◁ ρ₂.inv = 𝟙 _ := by
      rw [← whiskerLeft_comp, whiskerLeft_hom_inv, whiskerLeft_id]
    rw [hTinv]
    calc _ = 𝟙 _ ⊗≫ ℓI ◁ aY ◁ ρ₂.hom ⊗≫ π.hom ▷ u2 ⊗≫ (aX ◁ kR.inv ≫ aX ◁ kR.hom) ⊗≫ π.inv ▷ u2 ⊗≫
            ℓI ◁ aY ◁ ρ₂.inv ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ ℓI ◁ aY ◁ ρ₂.hom ⊗≫ (π.hom ▷ u2 ≫ π.inv ▷ u2) ⊗≫ ℓI ◁ aY ◁ ρ₂.inv ⊗≫ 𝟙 _ := by
          rw [c1]; bicategory
      _ = 𝟙 _ ⊗≫ (ℓI ◁ aY ◁ ρ₂.hom ≫ ℓI ◁ aY ◁ ρ₂.inv) ⊗≫ 𝟙 _ := by
          rw [c2]; bicategory
      _ = _ := by rw [c3]; bicategory
  have hT : ℓI ◁ ρY.inv ≫ rn.hom ≫ ρX.hom ▷ ℓ =
      𝟙 _ ⊗≫ ℓI ◁ aY ◁ ρ₂.hom ⊗≫ π.hom ▷ u2 ⊗≫ aX ◁ kR.inv ⊗≫ 𝟙 _ := by
    have hM : (ρX.inv ▷ ℓ ≫ rn.inv ≫ ℓI ◁ ρY.hom) ≫ (ℓI ◁ ρY.inv ≫ rn.hom ≫ ρX.hom ▷ ℓ) = 𝟙 _ := by simp
    calc _ = ((𝟙 _ ⊗≫ ℓI ◁ aY ◁ ρ₂.hom ⊗≫ π.hom ▷ u2 ⊗≫ aX ◁ kR.inv ⊗≫ 𝟙 _ : ℓI ≫ (aY ≫ uY) ⟶ (aX ≫ uX) ≫ ℓ) ≫
            (ρX.inv ▷ ℓ ≫ rn.inv ≫ ℓI ◁ ρY.hom)) ≫ (ℓI ◁ ρY.inv ≫ rn.hom ≫ ρX.hom ▷ ℓ) := by
          rw [hN, Category.id_comp]
      _ = _ := by rw [Category.assoc, hM, Category.comp_id]
  have hex1 : π.inv ▷ (v2 ≫ u2) ≫ (ℓI ≫ (aY ≫ a3)) ◁ (B2 ≫ u2 ◁ S2) =
      (aX ≫ a') ◁ (B2 ≫ u2 ◁ S2) ≫ π.inv ▷ (u2 ≫ bY) := by
    rw [whisker_exchange]
  have hcπ : π.inv ▷ (u2 ≫ bY) ≫ π.hom ▷ (u2 ≫ bY) = 𝟙 _ := by rw [inv_hom_whiskerRight]
  have hex2 : kR.hom ▷ b2 ≫ (a' ≫ u2) ◁ S2 = (uX ≫ ℓ) ◁ S2 ≫ kR.hom ▷ bY := by
    rw [whisker_exchange]
  have hck : aX ◁ kR.hom ▷ bY ≫ aX ◁ kR.inv ▷ bY = 𝟙 _ := by
    rw [← whiskerLeft_comp, hom_inv_whiskerRight, whiskerLeft_id]
  rw [hT, hsh]
  calc _ = 𝟙 _ ⊗≫ (aX ≫ vX) ◁ kR.hom ⊗≫ aX ◁ (kV.hom ▷ u2) ⊗≫ π.inv ▷ (v2 ≫ u2) ⊗≫
          (ℓI ≫ aY) ◁ (Wc ≫ bLY.hom ≫ ρ₂.hom ▷ bY) ⊗≫ π.hom ▷ (u2 ≫ bY) ⊗≫ aX ◁ kR.inv ▷ bY ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (aX ≫ vX) ◁ kR.hom ⊗≫ aX ◁ (kV.hom ▷ u2) ⊗≫
          (π.inv ▷ (v2 ≫ u2) ≫ (ℓI ≫ (aY ≫ a3)) ◁ (B2 ≫ u2 ◁ S2)) ⊗≫ π.hom ▷ (u2 ≫ bY) ⊗≫
          aX ◁ kR.inv ▷ bY ⊗≫ 𝟙 _ := by
        rw [hS]; bicategory
    _ = 𝟙 _ ⊗≫ aX ◁ ((α_ vX uX ℓ).hom ≫ vX ◁ kR.hom ≫ (α_ _ _ _).inv ≫ kV.hom ▷ u2 ≫ (α_ _ _ _).hom ≫ a' ◁ B2) ⊗≫
          (aX ≫ (a' ≫ u2)) ◁ S2 ⊗≫ (π.inv ▷ (u2 ≫ bY) ≫ π.hom ▷ (u2 ≫ bY)) ⊗≫ aX ◁ kR.inv ▷ bY ⊗≫ 𝟙 _ := by
        rw [hex1]; bicategory
    _ = 𝟙 _ ⊗≫ aX ◁ (bLX.hom ▷ ℓ) ⊗≫ aX ◁ uX ◁ kB.hom ⊗≫ aX ◁ (kR.hom ▷ b2 ≫ (a' ≫ u2) ◁ S2) ⊗≫
          aX ◁ kR.inv ▷ bY ⊗≫ 𝟙 _ := by
        rw [hW3, hcπ]; bicategory
    _ = 𝟙 _ ⊗≫ aX ◁ (bLX.hom ▷ ℓ) ⊗≫ aX ◁ uX ◁ kB.hom ⊗≫ (aX ≫ (uX ≫ ℓ)) ◁ S2 ⊗≫
          (aX ◁ kR.hom ▷ bY ≫ aX ◁ kR.inv ▷ bY) ⊗≫ 𝟙 _ := by
        rw [hex2]; bicategory
    _ = _ := by
        rw [hck]; bicategory

namespace MonoidalBicategory

open Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The naturality of `a` at `(U_X, U_Y, −)` (`k16Gen`, read backwards) at the 2-cell `boxOfRunit Z s`: the window of the box behind
`U_{X ⊗ Y} ⊗ R_Z` against the box behind `U_X ⊗ (U_Y ⊗ R_Z)`. -/
theorem k16Gen_window_boxOfRunit (X Y Z : B) (s : unitObj B ⟶ unitObj B) :
    (α_ _ _ _).hom ≫ (𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ s)) ◁ (k16Gen X Y (runit Z)).inv ≫ (α_ _ _ _).inv ≫
        (k16Gen X Y (𝟙 Z ⊗ₘ s)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ≫ (α_ _ _ _).hom ≫
        assoc X Y (Z ⊗ unitObj B) ◁
          ((tensorLeftComp X (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ s)) (𝟙 Y ⊗ₘ runit Z)).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (boxOfRunitL Y Z s).hom) ≫
            (tensorLeftComp X (𝟙 Y ⊗ₘ runit Z) (𝟙 Y ⊗ₘ scalarBox (X := Z) s)).inv) =
      (boxOfRunitL (X ⊗ Y) Z s).hom ▷ assoc X Y Z ≫ (α_ _ _ _).hom ≫
        (𝟙 (X ⊗ Y) ⊗ₘ runit Z) ◁ (k16Gen X Y (scalarBox (X := Z) s)).inv ≫ (α_ _ _ _).inv ≫
        (k16Gen X Y (runit Z)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ scalarBox (X := Z) s)) ≫ (α_ _ _ _).hom := by
  have hnat : (tensorFun B).map₂ (𝟙 (𝟙 (X ⊗ Y)) ×ₘ (boxOfRunit Z s).hom) ▷ assoc X Y Z ≫
        (k16Gen X Y (runit Z ≫ scalarBox (X := Z) s)).inv =
      (k16Gen X Y ((𝟙 Z ⊗ₘ s) ≫ runit Z)).inv ≫
        assoc X Y (Z ⊗ unitObj B) ◁
          (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (boxOfRunit Z s).hom)) := by
    rw [Iso.comp_inv_eq, Category.assoc, k16Gen_natural, Iso.inv_hom_id_assoc]
  have h := blockInterchange_window_abs
    (tXg := tensorLeftComp (X ⊗ Y) (𝟙 Z ⊗ₘ s) (runit Z))
    (tXh := tensorLeftComp (X ⊗ Y) (runit Z) (scalarBox (X := Z) s))
    (tYg := tensorLeftComp X (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ s)) (𝟙 Y ⊗ₘ runit Z) ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (tensorLeftComp Y (𝟙 Z ⊗ₘ s) (runit Z))))
    (tYh := tensorLeftComp X (𝟙 Y ⊗ₘ runit Z) (𝟙 Y ⊗ₘ scalarBox (X := Z) s) ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (tensorLeftComp Y (runit Z) (scalarBox (X := Z) s))))
    (big1 := (k16Gen X Y (𝟙 Z ⊗ₘ s)).symm) (big2 := (k16Gen X Y (runit Z)).symm)
    (bih1 := (k16Gen X Y (runit Z)).symm) (bih2 := (k16Gen X Y (scalarBox (X := Z) s)).symm)
    (biG := (k16Gen X Y ((𝟙 Z ⊗ₘ s) ≫ runit Z)).symm) (biH := (k16Gen X Y (runit Z ≫ scalarBox (X := Z) s)).symm)
    (k16Gen_comp_inv X Y (𝟙 Z ⊗ₘ s) (runit Z)) (k16Gen_comp_inv X Y (runit Z) (scalarBox (X := Z) s)) hnat
  simp only [boxOfRunitL, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv] at h ⊢
  rw [← map₂_id_mkHom_comp, ← map₂_id_mkHom_comp]
  simp only [Category.assoc] at h ⊢
  exact h

/-- The mate square `evalWindow_inv_boxOfRunit` at `(Y, Z)` under `U_X ⊗ −`: the window of `(Y, Z)` closed inside `U_X ⊗ −`, the box behind
`U_X ⊗ R_{Y ⊗ Z}` and `U_X ⊗ ρ_{Y,Z}` are the box behind `U_X ⊗ (U_Y ⊗ R_Z)` and `U_X ⊗ scalarBoxTensorLeft Y Z s`. -/
theorem tensorLeft_evalWindow_inv_boxOfRunit (X Y Z : B) (s : unitObj B ⟶ unitObj B) :
    ((tensorLeftComp₃ X (assoc Y Z (unitObj B)) (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ s)) (𝟙 Y ⊗ₘ runit Z)).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (evalWindow Y Z s).inv) ≫
          (tensorLeftComp X (𝟙 (Y ⊗ Z) ⊗ₘ s) (runit (Y ⊗ Z))).inv) ≫
        (boxOfRunitL X (Y ⊗ Z) s).hom ≫
        (tensorLeftIso₁₂ X (rightTwoUnitor Y Z)).hom ▷ (𝟙 X ⊗ₘ scalarBox (X := Y ⊗ Z) s) =
      (𝟙 X ⊗ₘ assoc Y Z (unitObj B)) ◁
          ((tensorLeftComp X (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ s)) (𝟙 Y ⊗ₘ runit Z)).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (boxOfRunitL Y Z s).hom) ≫
            (tensorLeftComp X (𝟙 Y ⊗ₘ runit Z) (𝟙 Y ⊗ₘ scalarBox (X := Z) s)).inv) ≫
        (α_ _ _ _).inv ≫
        ((𝟙 X ⊗ₘ assoc Y Z (unitObj B)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z))) ◁
          (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (scalarBoxTensorLeft Y Z s).hom) := by
  have h := scalarBoxMateSquare_transport_abs (tensorLeft X) (ρ := rightTwoUnitor Y Z) (evalWindow_inv_boxOfRunit Y Z s)
  simp only [tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv] at h
  exact h

end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(Q3)** `ScalarBoxSqAssoc X Y Z s`: the centrality of the scalar box at `a_{X,Y,Z}`, between the readings
`scalarBoxTensorLeft`, is the naturality of `a` at `(U_X, U_Y, [s]_Z)`. -/
theorem scalarBoxSqAssoc (X Y Z : B) (s : unitObj B ⟶ unitObj B) : ScalarBoxSqAssoc X Y Z s := by
  have hH := scalarBoxSqAssoc_transfer_abs (kR := (k16Gen X Y (runit Z)).symm) (kV := (k16Gen X Y (𝟙 Z ⊗ₘ s)).symm)
    (kB := (k16Gen X Y (scalarBox (X := Z) s)).symm) (π := pentagonator X Y Z (unitObj B))
    (ρ₂ := tensorLeftIso₁₂ X (rightTwoUnitor Y Z))
    (shiftCell_assoc X Y Z s) (rightTwoUnitor_runitNat_assoc_inv X Y Z)
    (k16Gen_window_boxOfRunit X Y Z s) (tensorLeft_evalWindow_inv_boxOfRunit X Y Z s)
  have key := scalarBoxSquare_of_shiftCell (assoc X Y Z) s _ hH
  unfold ScalarBoxSqAssoc
  have hz : (Cattrace.ZigzagBraided.zpAssocIdLeft X Y (scalarBox (X := Z) s)).hom = (k16Gen X Y (scalarBox (X := Z) s)).inv := by
    simp [Cattrace.ZigzagBraided.zpAssocIdLeft, k16Gen]
  rw [hz, whiskerLeft_comp, key]
  simp only [Category.assoc, Iso.symm_hom]

end TwoDualizableData

end Cattrace
