import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSinkCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeCompRight

/-!
# The local carriers of a scalar at the inner sink of `κ`, and their squares

The ladder of `κ` at its inner sink (a later module of this family) follows a sink `x ≫ s` with a scalar tail `s : I ⟶ I` through the
twenty cells (k1)–(k20) of `κ_{R,S}(M, N)`, which carry the inner sink `x` of the word from the zigzag box to the necklace. In each
intermediate word the scalar is taken out by a LOCAL CARRIER on the suffix of the word that holds it. This module defines these
carriers for arbitrary 0-cells and 1-cells (no dual pair, no shadow word), proves the squares of the cells that hold by definition
or by the unit squares of the scalar box, and states three further squares as propositions (typed and proved by SHEAF G4 hand N3,
2026-12-02).

Notation: `[s] = scalarBox s = R• ≫ ((U ⊗ s) ≫ R)` is the scalar box of `Cattrace.Bicategory.Monoidal.ScalarBox`,
`R_A = runit A`, `U_A = 𝟙 A`, `b` the braiding, `ρ_{W,A} = rightTwoUnitor W A`, `g` a sink behind the word, `x` the sink that
carries the scalar. The j-th cell of `κ` is called (kj); "tail j" is the source word of the j-th of the landed tails `kappaTail₁`, …, `kappaTail₂₀`, the composite of
the cells (kj), …, (k20) (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`).

| tails | suffix that holds the scalar | carrier |
|---|---|---|
| 2–9 | `((U ⊗ (x ≫ s)) ⊗ 1)(R_A ⊗ 1)(f ⊗ 1) b g` | `scalarOutBox` — the box behind `R_A ⊗ 1` (`toBoxR`), the box passes `f ⊗ 1` (`boxNatR`), `boxExitR` |
| 10 | `((U ⊗ (x ≫ s)) ⊗ 1)((f ⊗ U) ⊗ 1)(R ⊗ 1) b g` | `scalarOutInterchange` — (k10) at `x ≫ s` (`k10Suffix`), `scalarOutBraid`, (k10)⁻¹ at `x` |
| 11–14 | `((U ⊗ (x ≫ s)) ⊗ 1)(R_A ⊗ 1) b g` | `scalarOutBraid` — `toBoxR`, then `boxExitR` (the box crosses `b`) |
| 15, 16 | `(1 ⊗ (U ⊗ (x ≫ s)))(1 ⊗ R_A) g` | `scalarOutTensorLeft` — the box behind `1 ⊗ R_A` (`toBoxL`), `boxExitL` |
| 17 | `(U ⊗ (x ≫ s)) (a (1 ⊗ R_A)) g` | `scalarOutTwoUnitor` — `ρ⁻¹`, `scalarOutRunit`, `ρ` |
| 18 | `(U ⊗ (x ≫ s)) R g` | `scalarOutRunit` — the box behind `R` (`toBox`), then `boxOut g s` |
| 19 | `((U ⊗ (x ≫ s))(g ⊗ U)) R_I` | `sinkTailSndSplit` — bare: the tensorator, the interchange `blockInterchange g s`, `scalarRunitSnd s` |
| 20, end | `(g ⊗ (x ≫ s)) R_I`, `… L_I` | `sinkTailSndRunit`, `sinkTailSnd` of `Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells` |

The building cells: `toBox A x s : (U_A ⊗ (x ≫ s)) ≫ R_A ≅ ((U_A ⊗ x) ≫ R_A) ≫ [s]` (the tensorator `tensorLeftComp A x s`, then
`boxOfRunit A s` of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`), its forms `toBoxL`, `toBoxR` under `U_W ⊗ −`, `− ⊗ U_W`;
`boxOut g s : [s] ≫ g ≅ g ≫ s` (`scalarBoxNat g s`, then `scalarBoxUnit s`); `boxExitL` (`scalarBoxTensorLeft`, then `boxOut`);
`boxNatR` (`scalarBoxNat f s` under `− ⊗ U_W`); `boxExitR` (the pseudonaturality cell `braidNat [s] (𝟙 W)` of `b`, then `boxExitL`).

Proved here:
* `boxOfRunit_boxOut` — the two unit squares `boxOfRunit_scalarBoxNat` (U1), `boxOfRunit_scalarBoxUnit` (U3) of
  `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit` together: the box behind `R_X`, carried out through the sink `g`, is the bare
  block carried out through `g`;
* (k18) `runitNat_inv_sinkTailSndSplit` (called the unit square (u2) in its docstring; from `boxOfRunit_boxOut`), (k19)
  `unitBlockMerge_sinkTailSndRunit` (from the landed `unitBlockMerge_comp_right_interchange`,
  `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeCompRight`), (k20) `unitorsAgreeInv_sinkTailSnd` (the `υ_I` of
  `scalarRunitSnd` cancels; one interchange);
* (k17) `rightTwoUnitor_inv_scalarOutRunit` and (k10) `k10Suffix_scalarOutBraid`, `k10Gen_scalarOutBraid` — by the definitions of
  the carriers `scalarOutTwoUnitor`, `scalarOutInterchange`; `k10Gen` is the landed cell of
  `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells`.

Stated here as propositions, with no proof in this module:
* `ScalarOutAssocSquare W A g x s` — (k16), the landed cell `k16Gen W A x`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells`) at the sink `x ≫ s`, between `scalarOutTensorLeft` and
  `scalarOutTwoUnitor`;
* `ScalarOutBoxSquare W f g x s` — (k9), the landed cell `k9Gen f W` (`…ThreeBlockCells.BoxMoveGenericCells`) behind the
  scalar-tailed block, between `scalarOutBox` and `scalarOutInterchange` (called (u1) under `− ⊗ U_W` in its docstring);
* `ScalarOutBraidSquare W A a g x s` — (k14), the cell `braidPassCell a (U_A ⊗ x) R_A W` of the namespace `ShadowEvents` at the
  sink `x ≫ s`, between `scalarOutBraid` and `scalarOutTensorLeft`.

Classes: the cells and squares without the braiding are typed over `[MonoidalBicategoryWeak B]` in the namespace
`Cattrace.MonoidalBicategory`; `boxExitR`, `scalarOutBraid`, `scalarOutBox`, `k10Suffix`, `scalarOutInterchange`, the two (k10)
squares and the propositions `ScalarOutBoxSquare`, `ScalarOutBraidSquare` are typed over `[SymmetricMonoidalBicategoryWeak B]` in the
namespace `Cattrace.BraidedMonoidalBicategory`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Plain

variable {X Y : B}

/-- The scalar tail of a sink under `U_A ⊗ −`, read as a scalar box behind `R_A`: `(U_A ⊗ (x ≫ s)) ≫ R_A ≅ ((U_A ⊗ x) ≫ R_A) ≫ [s]` — the
tensorator `tensorLeftComp A x s`, then `boxOfRunit A s`. (The cell `Cattrace.ScalarBox.zigScalar` is this cell whiskered by the head of the zigzag.) -/
def toBox (A : B) (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (𝟙 A ⊗ₘ (x ≫ s)) ≫ runit A ≅ ((𝟙 A ⊗ₘ x) ≫ runit A) ≫ scalarBox s :=
  whiskerRightIso (tensorLeftComp A x s).symm (runit A) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (𝟙 A ⊗ₘ x) (boxOfRunit A s) ≪≫ (α_ _ _ _).symm

/-- A scalar box leaves through a sink: `[s] ≫ g ≅ g ≫ s` — `Cattrace.ScalarBox.scalarBoxNat g s`, then `Cattrace.ScalarBox.scalarBoxUnit s`. -/
def boxOut (g : X ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) : scalarBox s ≫ g ≅ g ≫ s :=
  scalarBoxNat g s ≪≫ whiskerLeftIso g (scalarBoxUnit s)

/-- The carrier at the word `(U_X ⊗ (x ≫ s)) ≫ R_X ≫ g` (tail 18): the box behind `R_X`, then `boxOut g s`. -/
def scalarOutRunit (g : X ⟶ unitObj B) (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (𝟙 X ⊗ₘ (x ≫ s)) ≫ runit X ≫ g ≅ ((𝟙 X ⊗ₘ x) ≫ runit X ≫ g) ≫ s :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (toBox X x s) g ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso ((𝟙 X ⊗ₘ x) ≫ runit X) (boxOut g s) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (α_ (𝟙 X ⊗ₘ x) (runit X) g) s

/-- The carrier at the word `((U_X ⊗ (x ≫ s)) ≫ (g ⊗ U_I)) ≫ R_I` (tail 19), bare: the tensorator `tensorLeftComp X x s`, the
interchange of the blocks `g` and `s`, then `scalarRunitSnd s`. -/
def sinkTailSndSplit (g : X ⟶ unitObj B) (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    ((𝟙 X ⊗ₘ (x ≫ s)) ≫ (g ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B) ≅
      (((𝟙 X ⊗ₘ x) ≫ (g ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)) ≫ s :=
  whiskerRightIso (whiskerRightIso (tensorLeftComp X x s).symm (g ⊗ₘ 𝟙 (unitObj B))) (runit (unitObj B)) ≪≫
    whiskerRightIso (α_ (𝟙 X ⊗ₘ x) (𝟙 X ⊗ₘ s) (g ⊗ₘ 𝟙 (unitObj B))) (runit (unitObj B)) ≪≫
    whiskerRightIso (whiskerLeftIso (𝟙 X ⊗ₘ x) (blockInterchange g s)) (runit (unitObj B)) ≪≫
    whiskerRightIso (α_ (𝟙 X ⊗ₘ x) (g ⊗ₘ 𝟙 (unitObj B)) (𝟙 (unitObj B) ⊗ₘ s)).symm (runit (unitObj B)) ≪≫
    α_ ((𝟙 X ⊗ₘ x) ≫ (g ⊗ₘ 𝟙 (unitObj B))) (𝟙 (unitObj B) ⊗ₘ s) (runit (unitObj B)) ≪≫
    whiskerLeftIso ((𝟙 X ⊗ₘ x) ≫ (g ⊗ₘ 𝟙 (unitObj B))) (scalarRunitSnd s) ≪≫
    (α_ _ _ _).symm

/-- **(k20), local, inner sink**: `υ_I⁻¹` behind the sinks passes the scalar tail of the second sink. -/
theorem unitorsAgreeInv_sinkTailSnd (g : X ⟶ unitObj B) (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (g ⊗ₘ (x ≫ s)) ◁ unitorsAgreeIso.inv ≫ (sinkTailSnd g x s).hom =
      (sinkTailSndRunit g x s).hom ≫ ((g ⊗ₘ x) ◁ unitorsAgreeIso.inv) ▷ s := by
  simp only [sinkTailSnd, sinkTailSndRunit, scalarRunitSnd, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc, whiskerLeft_comp]
  rw [whisker_exchange_assoc]
  simp [-unitorsAgreeIso_hom, -unitorsAgreeIso_inv]

/-- **(k19), local, inner sink**: the unit-block merge at the second sink with a scalar tail —
`unitBlockMerge_comp_right_interchange`. -/
theorem unitBlockMerge_sinkTailSndRunit (g : X ⟶ unitObj B) (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (unitBlockMerge g (x ≫ s)).hom ▷ runit (unitObj B) ≫ (sinkTailSndRunit g x s).hom =
      (sinkTailSndSplit g x s).hom ≫ ((unitBlockMerge g x).hom ▷ runit (unitObj B)) ▷ s := by
  rw [unitBlockMerge_comp_right_interchange]
  simp only [sinkTailSndRunit, sinkTailSndSplit, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, comp_whiskerRight]
  rw [hom_inv_whiskerRight_assoc]
  have ex : (unitBlockMerge g x).hom ▷ (𝟙 (unitObj B) ⊗ₘ s) ▷ runit (unitObj B) ≫
        (α_ (g ⊗ₘ x) (𝟙 (unitObj B) ⊗ₘ s) (runit (unitObj B))).hom ≫
        (g ⊗ₘ x) ◁ (scalarRunitSnd s).hom ≫ (α_ (g ⊗ₘ x) (runit (unitObj B)) s).inv =
      (α_ _ _ _).hom ≫ ((𝟙 X ⊗ₘ x) ≫ (g ⊗ₘ 𝟙 (unitObj B))) ◁ (scalarRunitSnd s).hom ≫ (α_ _ _ _).inv ≫
        (unitBlockMerge g x).hom ▷ runit (unitObj B) ▷ s := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]
  rw [ex]

/-- The unit squares (U1) at `g` and (U3), together: the box behind `R_X`, carried out through the sink `g`, is the bare block carried
out through `g` — `R_g⁻¹`, the interchange of `g` and `s`, `scalarRunitSnd s`, `R_g`. -/
theorem boxOfRunit_boxOut (g : X ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (boxOfRunit X s).hom ▷ g ≫ (α_ (runit X) (scalarBox s) g).hom ≫ runit X ◁ (boxOut g s).hom =
      (α_ (𝟙 X ⊗ₘ s) (runit X) g).hom ≫ (𝟙 X ⊗ₘ s) ◁ (runitNat g).inv ≫ (α_ _ _ _).inv ≫
        (blockInterchange g s).hom ▷ runit (unitObj B) ≫ (α_ _ _ _).hom ≫
        (g ⊗ₘ 𝟙 (unitObj B)) ◁ (scalarRunitSnd s).hom ≫ (α_ _ _ _).inv ≫ (runitNat g).hom ▷ s ≫ (α_ _ _ _).hom := by
  have h1 := boxOfRunit_scalarBoxNat g s
  have h3 := boxOfRunit_scalarBoxUnit (B := B) s
  have hex : (runitNat g).hom ▷ scalarBox s ≫ (α_ (runit X) g (scalarBox s)).hom ≫ runit X ◁ g ◁ (scalarBoxUnit s).hom =
      (α_ _ _ _).hom ≫ (g ⊗ₘ 𝟙 (unitObj B)) ◁ runit (unitObj B) ◁ (scalarBoxUnit s).hom ≫ (α_ _ _ _).inv ≫
        (runitNat g).hom ▷ s ≫ (α_ _ _ _).hom := by
    rw [← associator_naturality_right, ← whisker_exchange_assoc]
    simp
  simp only [boxOut, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp]
  rw [← Category.assoc, ← Category.assoc, Category.assoc ((boxOfRunit X s).hom ▷ g), h1]
  simp only [Category.assoc]
  rw [hex, ← h3]
  simp

/-- **(k18), local, inner sink — the unit square (u2)**: `R_g⁻¹` behind the scalar-tailed block passes the scalar — before it the box
behind `R_X` leaves through `g` (`scalarOutRunit`), after it the bare block is interchanged with `g` (`sinkTailSndSplit`). -/
theorem runitNat_inv_sinkTailSndSplit (g : X ⟶ unitObj B) (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (𝟙 X ⊗ₘ (x ≫ s)) ◁ (runitNat g).inv ≫
        (α_ (𝟙 X ⊗ₘ (x ≫ s)) (g ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B))).inv ≫ (sinkTailSndSplit g x s).hom =
      (scalarOutRunit g x s).hom ≫
        ((𝟙 X ⊗ₘ x) ◁ (runitNat g).inv ≫ (α_ (𝟙 X ⊗ₘ x) (g ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B))).inv) ▷ s := by
  have h2 := boxOfRunit_boxOut g s
  have key : ((𝟙 X ⊗ₘ (x ≫ s)) ◁ (runitNat g).inv ≫
        (α_ (𝟙 X ⊗ₘ (x ≫ s)) (g ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B))).inv ≫ (sinkTailSndSplit g x s).hom) ≫
        ((α_ (𝟙 X ⊗ₘ x) (g ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B))).hom ≫ (𝟙 X ⊗ₘ x) ◁ (runitNat g).hom) ▷ s =
      (scalarOutRunit g x s).hom := by
    symm
    calc (scalarOutRunit g x s).hom
        = 𝟙 _ ⊗≫ (tensorLeftComp X x s).inv ▷ (runit X ≫ g) ⊗≫
            (𝟙 X ⊗ₘ x) ◁ ((boxOfRunit X s).hom ▷ g ≫ (α_ (runit X) (scalarBox s) g).hom ≫ runit X ◁ (boxOut g s).hom) ⊗≫ 𝟙 _ := by
          simp only [scalarOutRunit, toBox, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
          bicategory
      _ = 𝟙 _ ⊗≫ (tensorLeftComp X x s).inv ▷ (runit X ≫ g) ⊗≫
            (𝟙 X ⊗ₘ x) ◁ ((α_ (𝟙 X ⊗ₘ s) (runit X) g).hom ≫ (𝟙 X ⊗ₘ s) ◁ (runitNat g).inv ≫ (α_ _ _ _).inv ≫
              (blockInterchange g s).hom ▷ runit (unitObj B) ≫ (α_ _ _ _).hom ≫
              (g ⊗ₘ 𝟙 (unitObj B)) ◁ (scalarRunitSnd s).hom ≫ (α_ _ _ _).inv ≫ (runitNat g).hom ▷ s ≫ (α_ _ _ _).hom) ⊗≫
            𝟙 _ := by
          rw [h2]
      _ = _ := by
          simp only [sinkTailSndSplit, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
          have hx : (𝟙 X ⊗ₘ (x ≫ s)) ◁ (runitNat g).inv ≫
                (α_ (𝟙 X ⊗ₘ (x ≫ s)) (g ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B))).inv ≫
                (tensorLeftComp X x s).inv ▷ (g ⊗ₘ 𝟙 (unitObj B)) ▷ runit (unitObj B) =
              (tensorLeftComp X x s).inv ▷ (runit X ≫ g) ≫ ((𝟙 X ⊗ₘ x) ≫ (𝟙 X ⊗ₘ s)) ◁ (runitNat g).inv ≫
                (α_ _ _ _).inv := by
            rw [← associator_inv_naturality_left, whisker_exchange_assoc]
          rw [reassoc_of% hx]
          bicategory
  rw [← key]
  simp only [Category.assoc]
  rw [← comp_whiskerRight, Category.assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id, id_whiskerRight, Category.comp_id]

end Plain

section TensorLeft

variable {Y : B}

/-- `toBox` under `U_W ⊗ −`: the scalar tail read as the box `U_W ⊗ [s]` behind `U_W ⊗ R_A`. -/
def toBoxL (W A : B) (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ (x ≫ s))) ≫ (𝟙 W ⊗ₘ runit A) ≅
      ((𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x)) ≫ (𝟙 W ⊗ₘ runit A)) ≫ (𝟙 W ⊗ₘ scalarBox (X := A) s) :=
  tensorLeftComp W (𝟙 A ⊗ₘ (x ≫ s)) (runit A) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (toBox A x s)) ≪≫
    (tensorLeftComp W ((𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox s)).symm ≪≫
    whiskerRightIso (tensorLeftComp W (𝟙 A ⊗ₘ x) (runit A)).symm (𝟙 W ⊗ₘ scalarBox s)

/-- The box `U_W ⊗ [s]` leaves through a sink `g : W ⊗ A ⟶ I`: `Cattrace.ScalarBox.scalarBoxTensorLeft`, then `boxOut g s` (the last three factors
of the cell `Cattrace.ScalarBox.scBoxEnd`). -/
def boxExitL (W A : B) (g : W ⊗ A ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (𝟙 W ⊗ₘ scalarBox (X := A) s) ≫ g ≅ g ≫ s :=
  whiskerRightIso (scalarBoxTensorLeft W A s) g ≪≫ boxOut g s

/-- The carrier at the word `(U_W ⊗ (U_A ⊗ (x ≫ s))) ≫ (U_W ⊗ R_A) ≫ g` (tails 15, 16). -/
def scalarOutTensorLeft (W A : B) (g : W ⊗ A ⟶ unitObj B) (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ (x ≫ s))) ≫ (𝟙 W ⊗ₘ runit A) ≫ g ≅ ((𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x)) ≫ (𝟙 W ⊗ₘ runit A) ≫ g) ≫ s :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (toBoxL W A x s) g ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso ((𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x)) ≫ (𝟙 W ⊗ₘ runit A)) (boxExitL W A g s) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (α_ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x)) (𝟙 W ⊗ₘ runit A) g) s

/-- The carrier at the word `(U_{W⊗A} ⊗ (x ≫ s)) ≫ (a ≫ (U_W ⊗ R_A)) ≫ g` (tail 17): `ρ_{W,A}⁻¹`, `scalarOutRunit`, `ρ_{W,A}`. -/
def scalarOutTwoUnitor (W A : B) (g : W ⊗ A ⟶ unitObj B) (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (𝟙 (W ⊗ A) ⊗ₘ (x ≫ s)) ≫ rightTwoUnitorTgt W A ≫ g ≅ ((𝟙 (W ⊗ A) ⊗ₘ x) ≫ rightTwoUnitorTgt W A ≫ g) ≫ s :=
  whiskerLeftIso (𝟙 (W ⊗ A) ⊗ₘ (x ≫ s)) (whiskerRightIso (rightTwoUnitor W A).symm g) ≪≫ scalarOutRunit g x s ≪≫
    whiskerRightIso (whiskerLeftIso (𝟙 (W ⊗ A) ⊗ₘ x) (whiskerRightIso (rightTwoUnitor W A) g)) s

/-- **(k17), local, inner sink**: `ρ_{W,A}⁻¹` behind the scalar-tailed block passes the scalar (by the definition of the carrier). -/
theorem rightTwoUnitor_inv_scalarOutRunit (W A : B) (g : W ⊗ A ⟶ unitObj B) (x : Y ⟶ unitObj B)
    (s : unitObj B ⟶ unitObj B) :
    (𝟙 (W ⊗ A) ⊗ₘ (x ≫ s)) ◁ (rightTwoUnitor W A).inv ▷ g ≫ (scalarOutRunit g x s).hom =
      (scalarOutTwoUnitor W A g x s).hom ≫ ((𝟙 (W ⊗ A) ⊗ₘ x) ◁ (rightTwoUnitor W A).inv ▷ g) ▷ s := by
  simp only [scalarOutTwoUnitor, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← comp_whiskerRight, ← whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id,
    id_whiskerRight, Category.comp_id]

/-- **(k16), local, inner sink** (a proposition; no proof in this module): `(k16) = k16Gen W A x` at the sink `x ≫ s` — `assocNat` at a composite
(`k16Gen_comp`) and the mate of `ρ_{W,A}` (`runitInvTensor` in `Cattrace.ScalarBox.scalarBoxTensorLeft`). -/
def ScalarOutAssocSquare (W A : B) (g : W ⊗ A ⟶ unitObj B) (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) : Prop :=
  (k16Gen W A (x ≫ s)).hom ▷ ((𝟙 W ⊗ₘ runit A) ≫ g) ⊗≫ (scalarOutTwoUnitor W A g x s).hom =
    𝟙 _ ⊗≫ assoc W A Y ◁ (scalarOutTensorLeft W A g x s).hom ⊗≫
      ((k16Gen W A x).hom ▷ ((𝟙 W ⊗ₘ runit A) ≫ g)) ▷ s ⊗≫ 𝟙 _

end TensorLeft

section TensorRight

variable {Y : B}

/-- `toBox` under `− ⊗ U_W`: the scalar tail read as the box `[s] ⊗ U_W` behind `R_A ⊗ U_W`. -/
def toBoxR (W A : B) (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    ((𝟙 A ⊗ₘ (x ≫ s)) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W) ≅
      (((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W)) ≫ (scalarBox (X := A) s ⊗ₘ 𝟙 W) :=
  tensorRightComp (𝟙 A ⊗ₘ (x ≫ s)) (runit A) W ≪≫
    (tensorFun B).map₂Iso (Iso.prod (toBox A x s) (Iso.refl (𝟙 W))) ≪≫
    (tensorRightComp ((𝟙 A ⊗ₘ x) ≫ runit A) (scalarBox s) W).symm ≪≫
    whiskerRightIso (tensorRightComp (𝟙 A ⊗ₘ x) (runit A) W).symm (scalarBox s ⊗ₘ 𝟙 W)

/-- `Cattrace.ScalarBox.scalarBoxNat f s` under `− ⊗ U_W`: the box `[s] ⊗ U_W` passes `f ⊗ U_W`. -/
def boxNatR (W : B) {A A' : B} (f : A ⟶ A') (s : unitObj B ⟶ unitObj B) :
    (scalarBox (X := A) s ⊗ₘ 𝟙 W) ≫ (f ⊗ₘ 𝟙 W) ≅ (f ⊗ₘ 𝟙 W) ≫ (scalarBox (X := A') s ⊗ₘ 𝟙 W) :=
  tensorRightComp (scalarBox s) f W ≪≫ (tensorFun B).map₂Iso (Iso.prod (scalarBoxNat f s) (Iso.refl (𝟙 W))) ≪≫
    (tensorRightComp f (scalarBox s) W).symm

end TensorRight

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open Cattrace.ScalarBox MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {Y : B}

/-- The box `[s] ⊗ U_W` leaves across the seam `b_{A,W}` and through a sink `g : W ⊗ A ⟶ I`: the pseudonaturality of `b` at
`([s], U_W)`, then `boxExitL` (the last four factors of the cell `Cattrace.ScalarBox.scBoxEnd`). -/
def boxExitR (W A : B) (g : W ⊗ A ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (scalarBox (X := A) s ⊗ₘ 𝟙 W) ≫ braid A W ≫ g ≅ (braid A W ≫ g) ≫ s :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (braidNat (scalarBox (X := A) s) (𝟙 W)) g ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (braid A W) (boxExitL W A g s) ≪≫ (α_ _ _ _).symm

/-- The carrier at the word `((U_A ⊗ (x ≫ s)) ⊗ 1) ≫ (R_A ⊗ 1) ≫ b_{A,W} ≫ g` (tails 11–14). -/
def scalarOutBraid (W A : B) (g : W ⊗ A ⟶ unitObj B) (x : Y ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    ((𝟙 A ⊗ₘ (x ≫ s)) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W) ≫ braid A W ≫ g ≅
      (((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W) ≫ braid A W ≫ g) ≫ s :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (toBoxR W A x s) (braid A W ≫ g) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W)) (boxExitR W A g s) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (α_ ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) (runit A ⊗ₘ 𝟙 W) (braid A W ≫ g)) s

/-- The carrier at the word `((U_A ⊗ (x ≫ s)) ⊗ 1) ≫ (R_A ⊗ 1) ≫ (f ⊗ 1) ≫ b_{A',W} ≫ g` (tails 2–9): the box behind `R_A ⊗ 1`, the
box passes `f ⊗ 1`, `boxExitR`. -/
def scalarOutBox (W : B) {A A' : B} (f : A ⟶ A') (g : W ⊗ A' ⟶ unitObj B) (x : Y ⟶ unitObj B)
    (s : unitObj B ⟶ unitObj B) :
    ((𝟙 A ⊗ₘ (x ≫ s)) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W) ≫ (f ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g ≅
      (((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W) ≫ (f ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g) ≫ s :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (toBoxR W A x s) ((f ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g) ≪⊗≫
    whiskerLeftIso (((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W)) (whiskerRightIso (boxNatR W f s) (braid A' W ≫ g)) ≪⊗≫
    whiskerLeftIso ((((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A ⊗ₘ 𝟙 W)) ≫ (f ⊗ₘ 𝟙 W)) (boxExitR W A' g s) ≪⊗≫
    Iso.refl _

/-- `(k10) = k10Gen x f W` on the suffix of the word of tail 10. -/
def k10Suffix (W : B) {A A' : B} (f : A ⟶ A') (g : W ⊗ A' ⟶ unitObj B) (x : Y ⟶ unitObj B) :
    ((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ ((f ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (runit A' ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g ≅
      ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ ((𝟙 A' ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ (runit A' ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (k10Gen x f W) ((runit A' ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g) ≪≫ α_ _ _ _

/-- The carrier at the word `((U_A ⊗ (x ≫ s)) ⊗ 1) ≫ ((f ⊗ U_I) ⊗ 1) ≫ (R_{A'} ⊗ 1) ≫ b ≫ g` (tail 10): `(k10)` at `x ≫ s`,
`scalarOutBraid`, `(k10)⁻¹` at `x`. -/
def scalarOutInterchange (W : B) {A A' : B} (f : A ⟶ A') (g : W ⊗ A' ⟶ unitObj B) (x : Y ⟶ unitObj B)
    (s : unitObj B ⟶ unitObj B) :
    ((𝟙 A ⊗ₘ (x ≫ s)) ⊗ₘ 𝟙 W) ≫ ((f ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (runit A' ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g ≅
      (((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ≫ ((f ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (runit A' ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g) ≫ s :=
  k10Suffix W f g (x ≫ s) ≪≫ whiskerLeftIso ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) (scalarOutBraid W A' g x s) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (k10Suffix W f g x).symm s

/-- **(k10), local, inner sink**: by the definition of the carrier `scalarOutInterchange`. -/
theorem k10Suffix_scalarOutBraid (W : B) {A A' : B} (f : A ⟶ A') (g : W ⊗ A' ⟶ unitObj B) (x : Y ⟶ unitObj B)
    (s : unitObj B ⟶ unitObj B) :
    (k10Suffix W f g (x ≫ s)).hom ≫ ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ◁ (scalarOutBraid W A' g x s).hom ≫ (α_ _ _ _).inv =
      (scalarOutInterchange W f g x s).hom ≫ (k10Suffix W f g x).hom ▷ s := by
  simp only [scalarOutInterchange, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]

/-- **(k10), local, inner sink**, on the cell `k10Gen` itself (the associators of `k10Suffix` absorbed). -/
theorem k10Gen_scalarOutBraid (W : B) {A A' : B} (f : A ⟶ A') (g : W ⊗ A' ⟶ unitObj B) (x : Y ⟶ unitObj B)
    (s : unitObj B ⟶ unitObj B) :
    (k10Gen (x ≫ s) f W).hom ▷ ((runit A' ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g) ⊗≫
        ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ◁ (scalarOutBraid W A' g x s).hom =
      𝟙 _ ⊗≫ (scalarOutInterchange W f g x s).hom ⊗≫
        ((k10Gen x f W).hom ▷ ((runit A' ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g)) ▷ s ⊗≫ 𝟙 _ := by
  have key := k10Suffix_scalarOutBraid W f g x s
  have e1 : (k10Suffix W f g (x ≫ s)).hom =
      (α_ _ _ _).inv ≫ (k10Gen (x ≫ s) f W).hom ▷ ((runit A' ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g) ≫ (α_ _ _ _).hom := rfl
  have e2 : (k10Suffix W f g x).hom =
      (α_ _ _ _).inv ≫ (k10Gen x f W).hom ▷ ((runit A' ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g) ≫ (α_ _ _ _).hom := rfl
  rw [e1, e2] at key
  calc _ = 𝟙 _ ⊗≫ (((α_ _ _ _).inv ≫ (k10Gen (x ≫ s) f W).hom ▷ ((runit A' ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g) ≫ (α_ _ _ _).hom) ≫
            ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ◁ (scalarOutBraid W A' g x s).hom ≫ (α_ _ _ _).inv) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((scalarOutInterchange W f g x s).hom ≫
            ((α_ _ _ _).inv ≫ (k10Gen x f W).hom ▷ ((runit A' ⊗ₘ 𝟙 W) ≫ braid A' W ≫ g) ≫ (α_ _ _ _).hom) ▷ s) ⊗≫ 𝟙 _ := by
        rw [key]
    _ = _ := by bicategory

/-- **(k9), local, inner sink — the unit square (u1) under `− ⊗ U_W`, with the composite law of the interchange** (a proposition; no proof in this
module): `(k9) = k9Gen f W` behind the scalar-tailed block. -/
def ScalarOutBoxSquare (W : B) {A A' : B} (f : A ⟶ A') (g : W ⊗ A' ⟶ unitObj B) (x : Y ⟶ unitObj B)
    (s : unitObj B ⟶ unitObj B) : Prop :=
  ((𝟙 A ⊗ₘ (x ≫ s)) ⊗ₘ 𝟙 W) ◁ (k9Gen f W).hom ▷ (braid A' W ≫ g) ⊗≫ (scalarOutInterchange W f g x s).hom =
    𝟙 _ ⊗≫ (scalarOutBox W f g x s).hom ⊗≫
      (((𝟙 A ⊗ₘ x) ⊗ₘ 𝟙 W) ◁ (k9Gen f W).hom ▷ (braid A' W ≫ g)) ▷ s ⊗≫ 𝟙 _

/-- **(k14), local, inner sink** (a proposition; no proof in this module): `(k14) = braidPassCell a (U_A ⊗ x) R_A W` at the sink `x ≫ s` — the
pseudonaturality of `b` at a composite, its part at `s` being the `braidNat [s] (𝟙 W)` of `boxExitR`. -/
def ScalarOutBraidSquare {X₀ : B} (W A : B) (a : X₀ ⟶ A ⊗ Y) (g : W ⊗ A ⟶ unitObj B) (x : Y ⟶ unitObj B)
    (s : unitObj B ⟶ unitObj B) : Prop :=
  (ShadowEvents.braidPassCell a (𝟙 A ⊗ₘ (x ≫ s)) (runit A) W).hom ▷ g ⊗≫
      (braid X₀ W ≫ (𝟙 W ⊗ₘ a)) ◁ (scalarOutTensorLeft W A g x s).hom =
    𝟙 _ ⊗≫ (a ⊗ₘ 𝟙 W) ◁ (scalarOutBraid W A g x s).hom ⊗≫
      ((ShadowEvents.braidPassCell a (𝟙 A ⊗ₘ x) (runit A) W).hom ▷ g) ▷ s ⊗≫ 𝟙 _

end Cattrace.BraidedMonoidalBicategory
