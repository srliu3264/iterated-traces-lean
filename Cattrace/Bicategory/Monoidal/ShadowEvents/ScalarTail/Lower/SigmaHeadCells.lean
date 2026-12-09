import Cattrace.Bicategory.Monoidal.ScalarBoxLeftUnit
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.SigmaHeadCells
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence

/-!
# The swap of two sources behind `L•_I` at a scalar head: the local square of the lower swap

One definition and three theorems, proved (by SHEAF G4 hand N3C, 2026-12-02). Generic cells: `I` is the unit 0-cell, `U_I` its identity
1-cell, `s : I ⟶ I` a scalar, `c : I ⟶ X` and `g : I ⟶ Y` two sources, `b` the braiding (`braid`), `b_{(f, g)}` its pseudonaturality cell
(`braidNat f g`), `L•_I` the inverse left unitor; no shadow datum, no event, no triangle 2-cell of a dual pair. The module is the lower
twin of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.SigmaHeadCells` (`R•_I` there, `L•_I` here), whose Eckmann–Hilton cell
`scalarSwapIso s : s ⊗ U_I ≅ U_I ⊗ s` it uses. In the declaration docstrings (s1) is the first cell of the swap `σ` of the lower necklaces
— insert `b_{I,I}` behind `L•_I` and carry it past the two sources —, (U_L) the unit square `braidUnitLunitInvIso_scalar`, and (B_h) the
square of `σ` at a scalar-headed source, proved in `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.SigmaHead` from
`sourceSwapL_scalarHead`. At a source `s ⊙ c` the scalar stands in the FIRST tensor factor before the braiding and in the SECOND behind it.

* `scalarSwapIso_scalarLunitInvSnd s` — the mate, behind `L•_I`: `L•_I ◁ scalarSwapIso s` followed by `scalarLunitInvSnd s` (the
  pseudonaturality of `L•` at `s`) is `scalarLunitInvFst s` (the bare block read as a left scalar box in front of `L•_I`, then
  `scalarBoxLUnit`). Proof: `scalarSwapIso_lunitNat`, the solved modification axiom `lUnit_whiskerRight_lunitInvNaturality` of the unit
  of `L ⊣ L•` at `s`, the right triangle identity of `L_I ⊣ L•_I`, two interchanges.
* `braidUnitLunitInvIso_scalar s` — (U_L): inserting `b_{I,I}` behind `L•_I` (the inverse of `braidUnitLunitInvIso`), passing it through
  the scalar in the first factor (the inverse of `braidNat U_I s`) and taking the scalar out of the second factor (`scalarLunitInvSnd s`)
  is taking it out of the first factor (`scalarLunitInvFst s`) and then inserting `b_{I,I}`. Proof: `scalarSwapIso_scalarLunitInvSnd` and
  one interchange.
* `sourceSwapL c g : L•_I ⊙ (c ⊗ g) ≅ L•_I ⊙ (g ⊗ c) ⊙ b_{Y,X}` — the swap of two sources: the inverse of `braidUnitLunitInvIso`, then the
  inverse of `braidNat g c`.
* **`sourceSwapL_scalarHead c g s`** — the local square: `sourceSwapL (s ⊙ c) g` followed by the extraction of the scalar from the second
  factor (`sourceHeadLSnd g c s`) is the extraction from the first factor (`sourceHeadLFst c g s`) followed by `s ◁ sourceSwapL c g`.
  Proof: the landed `braidNat_tensorIdCompLeft_hom` (the pseudonaturality of the braiding at a composite in its second slot), two
  interchanges, and `braidUnitLunitInvIso_scalar`.

**The class.** Typed over and binding `BraidedMonoidalBicategoryHexStructWeak`, the class of `braidUnitLunitInvIso`.

**The landed facts used.** `braidUnitLunitInvIso` (`Cattrace.Bicategory.Monoidal.BraidingUnit`); `braidNat_tensorIdCompLeft_hom`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp`); `lunitInvNaturality`
(`Cattrace.Bicategory.Monoidal.NecklaceMoves`); `braidNat` (`Cattrace.Bicategory.Monoidal.Weak.Braided`). The cells and facts of the
route: `scalarSwapIso` and `scalarSwapIso_lunitNat` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.SigmaHeadCells`);
`lUnit_whiskerRight_lunitInvNaturality` (`Cattrace.Bicategory.Monoidal.ScalarBoxLeftUnit`); `lUnit`, `lCounit`,
`boxOfLunitInv`, `scalarBoxLUnit`, `scalarLunitInvFst`, `scalarLunitInvSnd`, `sourceHeadLFst` and `sourceHeadLSnd`
(`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`); `scalarLunitFst` (`Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- **The Eckmann–Hilton cell behind `L•_I` (the mate)**: `scalarSwapIso s` turns `scalarLunitInvSnd s`, the pseudonaturality of `L•`
at `s`, into `scalarLunitInvFst s` — the bare block read as a left box in front of `L•_I` (the unit of `L_I ⊣ L•_I`), then
`scalarBoxLUnit` (`scalarLunitFst s` and the counit). `scalarSwapIso_lunitNat`, one interchange with the unit, the modification axiom
of the unit of `L` at `s` (`lUnit_whiskerRight_lunitInvNaturality`), one interchange with the counit, the right triangle identity of
`L_I ⊣ L•_I`. -/
theorem scalarSwapIso_scalarLunitInvSnd (s : unitObj B ⟶ unitObj B) :
    lunitInv (unitObj B) ◁ (scalarSwapIso s).hom ≫ (scalarLunitInvSnd s).hom = (scalarLunitInvFst s).hom := by
  have hS : (scalarLunitInvFst s).hom =
      𝟙 _ ⊗≫ (lunitInv (unitObj B) ≫ (s ⊗ₘ 𝟙 (unitObj B))) ◁ (lUnit (unitObj B)).hom ⊗≫
        lunitInv (unitObj B) ◁ (scalarLunitFst s).hom ▷ lunitInv (unitObj B) ⊗≫
        (lCounit (unitObj B)).hom ▷ (s ≫ lunitInv (unitObj B)) ⊗≫ 𝟙 _ := by
    simp only [scalarLunitInvFst, boxOfLunitInv, scalarBoxLUnit, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
      Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, Category.comp_id]
    bicategory
  have hA := scalarSwapIso_lunitNat (B := B) s
  have hmod := lUnit_whiskerRight_lunitInvNaturality (B := B) s
  have hmod' : (𝟙 (unitObj B) ⊗ₘ s) ◁ (lUnit (unitObj B)).hom ≫ (α_ _ _ _).inv ≫
        (lunitNat s).hom ▷ lunitInv (unitObj B) =
      (ρ_ _).hom ≫ (λ_ _).inv ≫ ((lUnit (unitObj B)).hom ▷ (𝟙 (unitObj B) ⊗ₘ s) ≫ (α_ _ _ _).hom ≫
        lunit (unitObj B) ◁ (lunitInvNaturality s).inv) ≫ (α_ _ _ _).inv := by
    rw [hmod]
    simp
  have htri : lunitInv (unitObj B) ◁ (lUnit (unitObj B)).hom ⊗≫ (lCounit (unitObj B)).hom ▷ lunitInv (unitObj B) =
      (ρ_ (lunitInv (unitObj B))).hom ≫ (λ_ (lunitInv (unitObj B))).inv :=
    ((lunitEquiv B).app (unitObj B)).right_triangle_hom
  have hex1 : (s ⊗ₘ 𝟙 (unitObj B)) ◁ (lUnit (unitObj B)).hom ≫
        (scalarSwapIso s).hom ▷ (lunit (unitObj B) ≫ lunitInv (unitObj B)) =
      (scalarSwapIso s).hom ▷ 𝟙 (unitObj B ⊗ unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s) ◁ (lUnit (unitObj B)).hom := by
    rw [whisker_exchange]
  have hex2 : (lunitInv (unitObj B) ≫ lunit (unitObj B)) ◁ (lunitInvNaturality s).inv ≫
        (lCounit (unitObj B)).hom ▷ (s ≫ lunitInv (unitObj B)) =
      (lCounit (unitObj B)).hom ▷ (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s)) ≫
        𝟙 (unitObj B) ◁ (lunitInvNaturality s).inv := by
    rw [whisker_exchange]
  symm
  rw [hS, ← hA]
  calc _ = 𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ ((s ⊗ₘ 𝟙 (unitObj B)) ◁ (lUnit (unitObj B)).hom ≫
            (scalarSwapIso s).hom ▷ (lunit (unitObj B) ≫ lunitInv (unitObj B))) ⊗≫
          lunitInv (unitObj B) ◁ (lunitNat s).hom ▷ lunitInv (unitObj B) ⊗≫
          (lCounit (unitObj B)).hom ▷ (s ≫ lunitInv (unitObj B)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ (scalarSwapIso s).hom ⊗≫
          lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ s) ◁ (lUnit (unitObj B)).hom ≫ (α_ _ _ _).inv ≫
            (lunitNat s).hom ▷ lunitInv (unitObj B)) ⊗≫
          (lCounit (unitObj B)).hom ▷ (s ≫ lunitInv (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [hex1]
        bicategory
    _ = 𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ (scalarSwapIso s).hom ⊗≫
          lunitInv (unitObj B) ◁ (lUnit (unitObj B)).hom ▷ (𝟙 (unitObj B) ⊗ₘ s) ⊗≫
          ((lunitInv (unitObj B) ≫ lunit (unitObj B)) ◁ (lunitInvNaturality s).inv ≫
            (lCounit (unitObj B)).hom ▷ (s ≫ lunitInv (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [hmod']
        bicategory
    _ = 𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ (scalarSwapIso s).hom ⊗≫
          (lunitInv (unitObj B) ◁ (lUnit (unitObj B)).hom ⊗≫
            (lCounit (unitObj B)).hom ▷ lunitInv (unitObj B)) ▷ (𝟙 (unitObj B) ⊗ₘ s) ⊗≫
          (lunitInvNaturality s).inv := by
        rw [hex2]
        bicategory
    _ = _ := by
        rw [htri]
        simp only [scalarLunitInvSnd, Iso.symm_hom]
        bicategory

/-- **(U_L), the unit square of `braidUnitLunitInvIso` at a scalar**: inserting `b_{I,I}` behind `L•_I` (`braidUnitLunitInvIso⁻¹`),
passing it through the scalar in the first factor (`b_{(U_I, s)}⁻¹`) and taking the scalar, now in the second factor, out to the left
(`scalarLunitInvSnd s`) is taking it out of the first factor (`scalarLunitInvFst s`) and then inserting `b_{I,I}`. No triangle 2-cell
of a dual pair; `scalarSwapIso_scalarLunitInvSnd` and one interchange. -/
theorem braidUnitLunitInvIso_scalar (s : unitObj B ⟶ unitObj B) :
    braidUnitLunitInvIso.inv ▷ (s ⊗ₘ 𝟙 (unitObj B)) ≫ (α_ _ _ _).hom ≫
        lunitInv (unitObj B) ◁ (braidNat (𝟙 (unitObj B)) s).inv ≫ (α_ _ _ _).inv ≫
        (scalarLunitInvSnd s).hom ▷ braid (unitObj B) (unitObj B) =
      (scalarLunitInvFst s).hom ≫ s ◁ braidUnitLunitInvIso.inv ≫ (α_ _ _ _).inv := by
  have hM := scalarSwapIso_scalarLunitInvSnd (B := B) s
  have hb : (braidUnitLunitInvIso (B := B)).inv =
      (ρ_ (lunitInv (unitObj B))).inv ≫ lunitInv (unitObj B) ◁ braidUnitBetaIso.inv := rfl
  have hχ : (λ_ (s ⊗ₘ 𝟙 (unitObj B))).inv ≫ braidUnitBetaIso.inv ▷ (s ⊗ₘ 𝟙 (unitObj B)) ≫
        (braidNat (𝟙 (unitObj B)) s).inv =
      (scalarSwapIso s).hom ≫ (ρ_ (𝟙 (unitObj B) ⊗ₘ s)).inv ≫ (𝟙 (unitObj B) ⊗ₘ s) ◁ braidUnitBetaIso.inv := by
    simp only [scalarSwapIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
      Iso.hom_inv_id_assoc, whiskerLeft_hom_inv, Category.comp_id]
  have hex : (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s)) ◁ braidUnitBetaIso.inv ≫
        (scalarLunitInvSnd s).hom ▷ braid (unitObj B) (unitObj B) =
      (scalarLunitInvSnd s).hom ▷ 𝟙 (unitObj B ⊗ unitObj B) ≫
        (s ≫ lunitInv (unitObj B)) ◁ braidUnitBetaIso.inv := by
    rw [whisker_exchange]
  calc _ = 𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ ((λ_ (s ⊗ₘ 𝟙 (unitObj B))).inv ≫
            braidUnitBetaIso.inv ▷ (s ⊗ₘ 𝟙 (unitObj B)) ≫ (braidNat (𝟙 (unitObj B)) s).inv) ⊗≫
          (scalarLunitInvSnd s).hom ▷ braid (unitObj B) (unitObj B) := by
        rw [hb]
        bicategory
    _ = 𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ (scalarSwapIso s).hom ⊗≫
          ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s)) ◁ braidUnitBetaIso.inv ≫
            (scalarLunitInvSnd s).hom ▷ braid (unitObj B) (unitObj B)) := by
        rw [hχ]
        bicategory
    _ = 𝟙 _ ⊗≫ (lunitInv (unitObj B) ◁ (scalarSwapIso s).hom ≫ (scalarLunitInvSnd s).hom) ⊗≫
          (s ≫ lunitInv (unitObj B)) ◁ braidUnitBetaIso.inv := by
        rw [hex]
        bicategory
    _ = _ := by
        rw [hM, hb]
        bicategory

variable {X Y : B}

/-- The swap of two sources behind `L•_I`: `L•_I ≫ (c ⊗ g) ≅ L•_I ≫ (g ⊗ c) ≫ b_{Y,X}` — insert `b_{I,I}` behind `L•_I`
(`braidUnitLunitInvIso⁻¹`) and carry it past the sources (`b_{(g, c)}⁻¹`); the cell `(s1)` of the lower swap `σ`, for arbitrary
sources (the lower twin of `sourceSwap`). -/
def sourceSwapL (c : unitObj B ⟶ X) (g : unitObj B ⟶ Y) :
    lunitInv (unitObj B) ≫ (c ⊗ₘ g) ≅ lunitInv (unitObj B) ≫ (g ⊗ₘ c) ≫ braid Y X :=
  whiskerRightIso braidUnitLunitInvIso.symm (c ⊗ₘ g) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (lunitInv (unitObj B)) (braidNat g c).symm

/-- **The local square of block (B_h)**: the swap of the sources at the source `s ≫ c`, followed by the extraction of the scalar from
the second factor (`sourceHeadLSnd`), is the extraction from the first factor (`sourceHeadLFst`) followed by the swap at `c`, whiskered
by `s`. The landed `braidNat_tensorIdCompLeft_hom`, two interchanges, and the unit square `braidUnitLunitInvIso_scalar`. -/
theorem sourceSwapL_scalarHead (c : unitObj B ⟶ X) (g : unitObj B ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    (sourceSwapL (s ≫ c) g).hom ≫ (α_ _ _ _).inv ≫ (sourceHeadLSnd g c s).hom ▷ braid Y X =
      (sourceHeadLFst c g s).hom ≫ s ◁ (sourceSwapL c g).hom ≫ s ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv := by
  have hBN : (braidNat g (s ≫ c)).inv =
      braid (unitObj B) (unitObj B) ◁ (tensorIdCompRight g s c).inv ≫
        (squarePaste (braidNat (𝟙 (unitObj B)) s) (braidNat g c)).inv ≫
        (tensorIdCompLeft g s c).hom ▷ braid Y X := by
    rw [← cancel_epi (braidNat g (s ≫ c)).hom, Iso.hom_inv_id, braidNat_tensorIdCompLeft_hom]
    simp
  have hU := braidUnitLunitInvIso_scalar (B := B) s
  have hx1 : braidUnitLunitInvIso.inv ▷ ((s ≫ c) ⊗ₘ g) ≫
        (lunitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) ◁ (tensorIdCompRight g s c).inv =
      lunitInv (unitObj B) ◁ (tensorIdCompRight g s c).inv ≫
        braidUnitLunitInvIso.inv ▷ ((s ⊗ₘ 𝟙 (unitObj B)) ≫ (c ⊗ₘ g)) := by
    rw [whisker_exchange]
  have hx2 : (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s)) ◁ (braidNat g c).inv ≫
        (scalarLunitInvSnd s).hom ▷ ((g ⊗ₘ c) ≫ braid Y X) =
      (scalarLunitInvSnd s).hom ▷ (braid (unitObj B) (unitObj B) ≫ (c ⊗ₘ g)) ≫
        (s ≫ lunitInv (unitObj B)) ◁ (braidNat g c).inv := by
    rw [whisker_exchange]
  simp only [sourceSwapL, sourceHeadLSnd, sourceHeadLFst, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [hBN]
  simp only [squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc,
    whiskerLeft_comp]
  calc _ = 𝟙 _ ⊗≫ (braidUnitLunitInvIso.inv ▷ ((s ≫ c) ⊗ₘ g) ≫
            (lunitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) ◁ (tensorIdCompRight g s c).inv) ⊗≫
          lunitInv (unitObj B) ◁ (braidNat (𝟙 (unitObj B)) s).inv ▷ (c ⊗ₘ g) ⊗≫
          lunitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ s) ◁ (braidNat g c).inv ⊗≫
          lunitInv (unitObj B) ◁ ((tensorIdCompLeft g s c).hom ≫ (tensorIdCompLeft g s c).inv) ▷ braid Y X ⊗≫
          (scalarLunitInvSnd s).hom ▷ (g ⊗ₘ c) ▷ braid Y X ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ (tensorIdCompRight g s c).inv ⊗≫
          braidUnitLunitInvIso.inv ▷ (s ⊗ₘ 𝟙 (unitObj B)) ▷ (c ⊗ₘ g) ⊗≫
          lunitInv (unitObj B) ◁ (braidNat (𝟙 (unitObj B)) s).inv ▷ (c ⊗ₘ g) ⊗≫
          ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s)) ◁ (braidNat g c).inv ≫
            (scalarLunitInvSnd s).hom ▷ ((g ⊗ₘ c) ≫ braid Y X)) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id (tensorIdCompLeft g s c), hx1]
        bicategory
    _ = 𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ (tensorIdCompRight g s c).inv ⊗≫
          (braidUnitLunitInvIso.inv ▷ (s ⊗ₘ 𝟙 (unitObj B)) ≫ (α_ _ _ _).hom ≫
            lunitInv (unitObj B) ◁ (braidNat (𝟙 (unitObj B)) s).inv ≫ (α_ _ _ _).inv ≫
            (scalarLunitInvSnd s).hom ▷ braid (unitObj B) (unitObj B)) ▷ (c ⊗ₘ g) ⊗≫
          (s ≫ lunitInv (unitObj B)) ◁ (braidNat g c).inv ⊗≫ 𝟙 _ := by
        rw [hx2]
        bicategory
    _ = 𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ (tensorIdCompRight g s c).inv ⊗≫
          ((scalarLunitInvFst s).hom ≫ s ◁ braidUnitLunitInvIso.inv ≫ (α_ _ _ _).inv) ▷ (c ⊗ₘ g) ⊗≫
          (s ≫ lunitInv (unitObj B)) ◁ (braidNat g c).inv ⊗≫ 𝟙 _ := by
        rw [hU]
    _ = _ := by
        bicategory

end Braided

end Cattrace.BraidedMonoidalBicategory
