import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.KappaInner
import Cattrace.Bicategory.Monoidal.ScalarBoxLeftUnit
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesClosing
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompFirst
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.InnerCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift

/-!
# The box square of the cell (k2) of `κ` at the inner source with a scalar head

One definition and nine theorems, proved (by SHEAF G4 hand N3C, 2026-12-02; the text is generated, by the script
`lean/.sandbox/G4/scalar_tail_N3C/gen/gen_box_lo.py`). The head is

* `ShadowEvents.scalarHeadBoxSquareLo dR dS s M N : ScalarHeadBoxSquareLo dR dS s M N`

— the proposition `ScalarHeadBoxSquareLo` of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.KappaInner`, one of the four named squares
of the ladder of `κ_{R,S}(M, N)` at the scalar-headed inner source `s ⊙ C_S`. There (k2) is the cell `k2 dR M`, the pseudonaturality of
`L•` at `M` under `− ⊗ U_{R'}`, and (k3) is the cell `k3 dR dS M`, the interchange of the blocks `C_S` and `M` in the same slot; they are
the cells `k2` and `k3` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`). The square says: (k2) in front of the scalar-headed block,
followed by the carrier at the third source word (the conjugate by (k3) of the left box in front of `L•_R ⊗ U`), is the carrier at the
second source word (`innerHeadLo₂`: the left box in front of `L•_S ⊗ U` passes `M ⊗ U`) followed by `s ◁` (k2). The docstring of the head
calls it the square BOX of (C_h): (C_h) is the mark of the square `KappaInnerHeadSquareSnd`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage`) of `κ_{R,S}(M, N)` at its inner source, which the four named squares give.

The generic part (no events; `s : I ⟶ I`, `f : X ⟶ Y`; `rightStrandLift n W` is the lift of a 2-isomorphism `n : b ⊙ c ≅ b' ⊙ c'` into the
slot `− ⊗ U_W`, between two tensorators):
* `boxOfLunitInv_scalarBoxLNat` — the unit square of the left scalar box at a 1-cell, marked (U1_L) in the declaration docstrings:
  reading the bare block `s ⊗ U_Y` behind `L•_Y` as a left box in front of `L•_Y` (`boxOfLunitInv Y s`), passing `f` as a box (the inverse
  of `scalarBoxLNat f s`) and then `lunitInvNaturality f`, equals `lunitInvNaturality f`, the interchange `blockInterchange s f` and the
  box in front of `L•_X` (`boxOfLunitInv X s`). `boxOfLunitInv_scalarBoxLNat_hom` is the same square with the passage of the box written
  forwards; it is proved from the solved modification axiom of the unit of `L ⊣ L•` at `f` — the theorem
  `lUnit_whiskerRight_lunitInvNaturality` (`Cattrace.Bicategory.Monoidal.ScalarBoxLeftUnit`) —, by interchanges and coherence.
* `rightStrandLift_whiskerLeft_merge₃`, `rightStrandLift_whiskerRight_merge₃` — the slot lift of a 2-isomorphism on the last two, resp.
  the first two, of three letters, followed by the merge `tensorRightComp₃` of the three letters, is the merge followed by `⊗` applied to
  the whiskered 2-cell.
* `splitHeadR W A g₁ g₂ : ((g₁ ⊙ g₂) ⊗ U_A) ⊗ U_W ≅ ((g₁ ⊗ U_A) ⊗ U_W) ⊙ ((g₂ ⊗ U_A) ⊗ U_W)` — the split of a composite block by the two
  tensorators; `toBoxLHeadR_hom` — `toBoxLHeadR W A x s` as that split followed by the slot lift of `boxOfLunitInv A s`.
* `rightStrandLift_blockInterchange_comp` — the slot lift of the interchange `blockInterchange (g₁ ⊙ g₂) f` at a composite block is the
  pasting of the slot lifts at `g₁` and at `g₂` between the splits of the block.
* `boxOfLunitInv_rightStrandLift_boxLNatHeadR` — the unit square (U1_L) under `− ⊗ U_W`: `boxOfLunitInv_scalarBoxLNat` lifted on three
  letters by the two merge lemmas.
* `lunitInvNat_interchange_toBoxLHeadR` — the square of (k2) without the exit of the scalar: the slot lift of `lunitInvNaturality f` in
  front of the scalar-headed block `(s ⊙ x) ⊗ U`, the slot lift of `blockInterchange (s ⊙ x) f`, then `toBoxLHeadR W X x s`, equal
  `toBoxLHeadR W Y x s`, the box passing `f ⊗ U_W` (`boxLNatHeadR W f s`), then the two slot lifts at `x` behind the box.

**Proof of the head.** `lunitInvNat_interchange_toBoxLHeadR` at `f = M`, `x = C_S`, `W = R'`; one interchange (`whisker_exchange`) with
the exit of the scalar `boxExitHeadLo dR s`; the cancellation of (k3) at `C_S` against its inverse; coherence.

**The class.** The generic part is typed over and binds `MonoidalBicategoryWeak`; the head binds `SymmetricMonoidalBicategoryWeak`,
the class of the proposition it proves.

**The landed facts used.** `rightStrandLift` and `rightStrandLift_hom`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesClosing`); `tensorRightComp_natural_right` and
`map₂_mkHom_comp_id` (`Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`); `tensorRight_map₂_associator`,
`tensorRight_map₂_associator_inv` and `tensorRight_slot_pasting` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting`);
`tensorRight_map₂_whiskerRight_weak` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift`); `blockInterchange_comp_hom`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompFirst`); `blockInterchange`
(`Cattrace.Bicategory.Monoidal.ShadowRearrangement`); `lunitInvNaturality` (`Cattrace.Bicategory.Monoidal.NecklaceMoves`). The cells of
the route: `boxOfLunitInv` and `scalarBoxLNat` (`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`); `toBoxLHeadR`, `boxLNatHeadR`,
`innerHeadLo₂` and `innerHeadLo₄` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.InnerCells`); `boxExitHeadLo`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage`); `innerHeadCarrier₂`, `innerHeadCarrier₃` and `innerHeadCarrier₄`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.KappaInner`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- (U1_L) with the passage of the box written forwards: the box in front of `L•_Y` is the bare block passed through `L•`-naturality
and the interchange, read as a box in front of `L•_X`, and carried back past `f` (`scalarBoxLNat f s`). -/
theorem boxOfLunitInv_scalarBoxLNat_hom {X Y : B} (f : X ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    f ◁ (boxOfLunitInv Y s).hom ≫ (α_ f (scalarBoxL s) (lunitInv Y)).inv =
      (α_ f (lunitInv Y) (s ⊗ₘ 𝟙 Y)).inv ≫ (lunitInvNaturality f).hom ▷ (s ⊗ₘ 𝟙 Y) ≫ (α_ (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f) (s ⊗ₘ 𝟙 Y)).hom ≫
        lunitInv X ◁ (blockInterchange s f).hom ≫ (α_ (lunitInv X) (s ⊗ₘ 𝟙 X) (𝟙 (unitObj B) ⊗ₘ f)).inv ≫ (boxOfLunitInv X s).hom ▷ (𝟙 (unitObj B) ⊗ₘ f) ≫
        (α_ (scalarBoxL s) (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f)).hom ≫ scalarBoxL s ◁ (lunitInvNaturality f).inv ≫
        (α_ (scalarBoxL s) f (lunitInv Y)).inv ≫ (scalarBoxLNat f s).hom ▷ lunitInv Y := by
  have hmod := lUnit_whiskerRight_lunitInvNaturality f
  have hm : (lUnit X).hom ▷ (𝟙 (unitObj B) ⊗ₘ f) ≫ (α_ (lunit X) (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f)).hom ≫ lunit X ◁ (lunitInvNaturality f).inv ≫ (α_ (lunit X) f (lunitInv Y)).inv ≫ (lunitNat f).inv ▷ lunitInv Y =
      (λ_ (𝟙 (unitObj B) ⊗ₘ f)).hom ≫ (ρ_ (𝟙 (unitObj B) ⊗ₘ f)).inv ≫ (𝟙 (unitObj B) ⊗ₘ f) ◁ (lUnit Y).hom ≫ (α_ (𝟙 (unitObj B) ⊗ₘ f) (lunit Y) (lunitInv Y)).inv := by
    rw [reassoc_of% hmod]
    simp only [Iso.hom_inv_id_assoc, hom_inv_whiskerRight, Category.comp_id]
  have hΘ : ((α_ f (lunitInv Y) (s ⊗ₘ 𝟙 Y)).inv ≫ (lunitInvNaturality f).hom ▷ (s ⊗ₘ 𝟙 Y) ≫ (α_ (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f) (s ⊗ₘ 𝟙 Y)).hom ≫ lunitInv X ◁ (blockInterchange s f).hom) ≫ (lunitInv X ◁ (blockInterchange s f).inv ≫ (α_ (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f) (s ⊗ₘ 𝟙 Y)).inv ≫ (lunitInvNaturality f).inv ▷ (s ⊗ₘ 𝟙 Y) ≫ (α_ f (lunitInv Y) (s ⊗ₘ 𝟙 Y)).hom) = 𝟙 _ := by
    simp
  simp only [boxOfLunitInv, scalarBoxLNat, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.id_comp, Category.comp_id]
  symm
  calc _ = 𝟙 _ ⊗≫ ((α_ f (lunitInv Y) (s ⊗ₘ 𝟙 Y)).inv ≫ (lunitInvNaturality f).hom ▷ (s ⊗ₘ 𝟙 Y) ≫ (α_ (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f) (s ⊗ₘ 𝟙 Y)).hom ≫ lunitInv X ◁ (blockInterchange s f).hom) ⊗≫ lunitInv X ◁ (s ⊗ₘ 𝟙 X) ◁ ((lUnit X).hom ▷ (𝟙 (unitObj B) ⊗ₘ f) ≫ (α_ (lunit X) (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f)).hom ≫ lunit X ◁ (lunitInvNaturality f).inv ≫ (α_ (lunit X) f (lunitInv Y)).inv ≫ (lunitNat f).inv ▷ lunitInv Y) ⊗≫ (lunitInv X ◁ (blockInterchange s f).inv ≫ (α_ (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f) (s ⊗ₘ 𝟙 Y)).inv ≫ (lunitInvNaturality f).inv ▷ (s ⊗ₘ 𝟙 Y) ≫ (α_ f (lunitInv Y) (s ⊗ₘ 𝟙 Y)).hom) ▷ (lunit Y ≫ lunitInv Y) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((α_ f (lunitInv Y) (s ⊗ₘ 𝟙 Y)).inv ≫ (lunitInvNaturality f).hom ▷ (s ⊗ₘ 𝟙 Y) ≫ (α_ (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f) (s ⊗ₘ 𝟙 Y)).hom ≫ lunitInv X ◁ (blockInterchange s f).hom) ⊗≫ lunitInv X ◁ (s ⊗ₘ 𝟙 X) ◁ ((λ_ (𝟙 (unitObj B) ⊗ₘ f)).hom ≫ (ρ_ (𝟙 (unitObj B) ⊗ₘ f)).inv ≫ (𝟙 (unitObj B) ⊗ₘ f) ◁ (lUnit Y).hom ≫ (α_ (𝟙 (unitObj B) ⊗ₘ f) (lunit Y) (lunitInv Y)).inv) ⊗≫ (lunitInv X ◁ (blockInterchange s f).inv ≫ (α_ (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f) (s ⊗ₘ 𝟙 Y)).inv ≫ (lunitInvNaturality f).inv ▷ (s ⊗ₘ 𝟙 Y) ≫ (α_ f (lunitInv Y) (s ⊗ₘ 𝟙 Y)).hom) ▷ (lunit Y ≫ lunitInv Y) ⊗≫ 𝟙 _ := by
        rw [hm]
    _ = 𝟙 _ ⊗≫ ((α_ f (lunitInv Y) (s ⊗ₘ 𝟙 Y)).inv ≫ (lunitInvNaturality f).hom ▷ (s ⊗ₘ 𝟙 Y) ≫ (α_ (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f) (s ⊗ₘ 𝟙 Y)).hom ≫ lunitInv X ◁ (blockInterchange s f).hom) ⊗≫ ((lunitInv X ≫ ((s ⊗ₘ 𝟙 X) ≫ (𝟙 (unitObj B) ⊗ₘ f))) ◁ (lUnit Y).hom ≫ (lunitInv X ◁ (blockInterchange s f).inv ≫ (α_ (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f) (s ⊗ₘ 𝟙 Y)).inv ≫ (lunitInvNaturality f).inv ▷ (s ⊗ₘ 𝟙 Y) ≫ (α_ f (lunitInv Y) (s ⊗ₘ 𝟙 Y)).hom) ▷ (lunit Y ≫ lunitInv Y)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((α_ f (lunitInv Y) (s ⊗ₘ 𝟙 Y)).inv ≫ (lunitInvNaturality f).hom ▷ (s ⊗ₘ 𝟙 Y) ≫ (α_ (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f) (s ⊗ₘ 𝟙 Y)).hom ≫ lunitInv X ◁ (blockInterchange s f).hom) ⊗≫ ((lunitInv X ◁ (blockInterchange s f).inv ≫ (α_ (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f) (s ⊗ₘ 𝟙 Y)).inv ≫ (lunitInvNaturality f).inv ▷ (s ⊗ₘ 𝟙 Y) ≫ (α_ f (lunitInv Y) (s ⊗ₘ 𝟙 Y)).hom) ▷ 𝟙 (unitObj B ⊗ Y) ≫ (f ≫ (lunitInv Y ≫ (s ⊗ₘ 𝟙 Y))) ◁ (lUnit Y).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (((α_ f (lunitInv Y) (s ⊗ₘ 𝟙 Y)).inv ≫ (lunitInvNaturality f).hom ▷ (s ⊗ₘ 𝟙 Y) ≫ (α_ (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f) (s ⊗ₘ 𝟙 Y)).hom ≫ lunitInv X ◁ (blockInterchange s f).hom) ≫ (lunitInv X ◁ (blockInterchange s f).inv ≫ (α_ (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f) (s ⊗ₘ 𝟙 Y)).inv ≫ (lunitInvNaturality f).inv ▷ (s ⊗ₘ 𝟙 Y) ≫ (α_ f (lunitInv Y) (s ⊗ₘ 𝟙 Y)).hom)) ▷ 𝟙 (unitObj B ⊗ Y) ⊗≫ (f ≫ (lunitInv Y ≫ (s ⊗ₘ 𝟙 Y))) ◁ (lUnit Y).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hΘ]
        bicategory

/-- **(U1_L), the unit square of the scalar box at a 1-cell**: reading the bare block as a box in front of `L•_Y`, passing `f` as a
box (`scalarBoxLNat f s`, inverted) and then `L•` natural at `f`, is `L•` natural at `f`, the interchange of `f` and `s`
(inverted), and the box in front of `L•_X`. -/
theorem boxOfLunitInv_scalarBoxLNat {X Y : B} (f : X ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    f ◁ (boxOfLunitInv Y s).hom ≫ ((α_ f (scalarBoxL s) (lunitInv Y)).inv ≫ (scalarBoxLNat f s).inv ▷ lunitInv Y ≫ (α_ (scalarBoxL s) f (lunitInv Y)).hom) ≫ scalarBoxL s ◁ (lunitInvNaturality f).hom =
      ((α_ f (lunitInv Y) (s ⊗ₘ 𝟙 Y)).inv ≫ (lunitInvNaturality f).hom ▷ (s ⊗ₘ 𝟙 Y) ≫ (α_ (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f) (s ⊗ₘ 𝟙 Y)).hom) ≫ lunitInv X ◁ (blockInterchange s f).hom ≫ ((α_ (lunitInv X) (s ⊗ₘ 𝟙 X) (𝟙 (unitObj B) ⊗ₘ f)).inv ≫ (boxOfLunitInv X s).hom ▷ (𝟙 (unitObj B) ⊗ₘ f) ≫ (α_ (scalarBoxL s) (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f)).hom) := by
  have h' := boxOfLunitInv_scalarBoxLNat_hom f s
  simp only [Category.assoc]
  rw [reassoc_of% h']
  simp only [hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom, Category.comp_id]

/-- **Lifting on three letters, a 2-cell on the last two**: the slot lift of `n : b ⊙ c ≅ b' ⊙ c'` behind `[a]`, followed by the
merge of the three letters, is the merge followed by `⊗` of `a ◁ n`. -/
@[reassoc]
theorem rightStrandLift_whiskerLeft_merge₃ (W : B) {X₀ X₁ X₂ X₂' X₃ : B} (a : X₀ ⟶ X₁) {b : X₁ ⟶ X₂} {c : X₂ ⟶ X₃}
    {b' : X₁ ⟶ X₂'} {c' : X₂' ⟶ X₃} (n : b ≫ c ≅ b' ≫ c') :
    (a ⊗ₘ 𝟙 W) ◁ (rightStrandLift n W).hom ≫ (tensorRightComp₃ a b' c' W).hom =
      (tensorRightComp₃ a b c W).hom ≫ (tensorFun B).map₂ ((a ◁ n.hom) ×ₘ 𝟙 (𝟙 W)) := by
  have hn := tensorRightComp_natural_right a n.hom W
  simp only [tensorRightComp₃, rightStrandLift_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc,
    whiskerLeft_inv_hom_assoc]
  rw [hn]

/-- **Lifting on three letters, a 2-cell on the first two**: the slot lift of `m : a ⊙ b ≅ a' ⊙ b'` in front of `[c]` (between its
two associators), followed by the merge of the three letters, is the merge followed by `⊗` of `α⁻¹ ; (m ▷ c) ; α`. -/
@[reassoc]
theorem rightStrandLift_whiskerRight_merge₃ (W : B) {X₀ X₁ X₁' X₂ X₃ : B} {a : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {a' : X₀ ⟶ X₁'}
    {b' : X₁' ⟶ X₂} (m : a ≫ b ≅ a' ≫ b') (c : X₂ ⟶ X₃) :
    (α_ (a ⊗ₘ 𝟙 W) (b ⊗ₘ 𝟙 W) (c ⊗ₘ 𝟙 W)).inv ≫ (rightStrandLift m W).hom ▷ (c ⊗ₘ 𝟙 W) ≫
        (α_ (a' ⊗ₘ 𝟙 W) (b' ⊗ₘ 𝟙 W) (c ⊗ₘ 𝟙 W)).hom ≫ (tensorRightComp₃ a' b' c W).hom =
      (tensorRightComp₃ a b c W).hom ≫
        (tensorFun B).map₂ (((α_ a b c).inv ≫ m.hom ▷ c ≫ (α_ a' b' c).hom) ×ₘ 𝟙 (𝟙 W)) := by
  rw [← map₂_mkHom_comp_id, ← map₂_mkHom_comp_id, tensorRight_map₂_associator_inv, tensorRight_map₂_whiskerRight_weak,
    tensorRight_map₂_associator]
  simp [tensorRightComp₃, rightStrandLift_hom]

/-- The split of a composite block under `(− ⊗ U_A) ⊗ U_W`: the two tensorators. -/
def splitHeadR (W A : B) {Y Y₁ Y' : B} (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y') :
    ((g₁ ≫ g₂) ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W ≅ ((g₁ ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ ((g₂ ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) :=
  (tensorFun B).map₂Iso (Iso.prod (tensorRightComp g₁ g₂ A).symm (Iso.refl (𝟙 W))) ≪≫
    (tensorRightComp (g₁ ⊗ₘ 𝟙 A) (g₂ ⊗ₘ 𝟙 A) W).symm

/-- `toBoxLHeadR` in its lifted pieces: the split of the head, then the slot lift of `boxOfLunitInv A s`. -/
theorem toBoxLHeadR_hom {Y : B} (W A : B) (x : unitObj B ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    (toBoxLHeadR W A x s).hom =
      (lunitInv A ⊗ₘ 𝟙 W) ◁ (splitHeadR W A s x).hom ≫
        (α_ (lunitInv A ⊗ₘ 𝟙 W) ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ((x ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)).inv ≫
        (rightStrandLift (boxOfLunitInv A s) W).hom ▷ ((x ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫
        (α_ (scalarBoxL (X := A) s ⊗ₘ 𝟙 W) (lunitInv A ⊗ₘ 𝟙 W) ((x ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)).hom := by
  have h3 := rightStrandLift_whiskerRight_merge₃ W (boxOfLunitInv A s) (x ⊗ₘ 𝟙 A)
  have hn := tensorRightComp_natural_right (lunitInv A) (tensorRightComp s x A).inv W
  rw [← cancel_mono (tensorRightComp₃ (scalarBoxL (X := A) s) (lunitInv A) (x ⊗ₘ 𝟙 A) W).hom]
  simp only [Category.assoc]
  rw [h3]
  simp only [toBoxLHeadR, toBoxLHead, splitHeadR, tensorRightComp₃, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, Category.assoc,
    whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hn, map₂_mkHom_comp_id]

/-- **`(k3)` at a composite source block**: the slot lift of the interchange of `g₁ ≫ g₂` and `f` is the pasting of the slot lifts
at `g₁` and at `g₂` between the splits of the block — the landed `blockInterchange_comp_hom` lifted by `tensorRight_slot_pasting`. -/
theorem rightStrandLift_blockInterchange_comp (W : B) {X Y Z Z₁ Z' : B} (f : X ⟶ Y) (g₁ : Z ⟶ Z₁) (g₂ : Z₁ ⟶ Z') :
    (rightStrandLift (blockInterchange (g₁ ≫ g₂) f) W).hom =
      ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 W) ◁ (splitHeadR W Y g₁ g₂).hom ≫
        (α_ ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 W) ((g₁ ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ((g₂ ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)).inv ≫
        (rightStrandLift (blockInterchange g₁ f) W).hom ▷ ((g₂ ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫
        (α_ ((g₁ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ((𝟙 Z₁ ⊗ₘ f) ⊗ₘ 𝟙 W) ((g₂ ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)).hom ≫
        ((g₁ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ◁ (rightStrandLift (blockInterchange g₂ f) W).hom ≫
        (α_ ((g₁ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ((g₂ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ((𝟙 Z' ⊗ₘ f) ⊗ₘ 𝟙 W)).inv ≫
        (splitHeadR W X g₁ g₂).inv ▷ ((𝟙 Z' ⊗ₘ f) ⊗ₘ 𝟙 W) := by
  have key := tensorRight_slot_pasting (𝟙 Z ⊗ₘ f) (𝟙 Z₁ ⊗ₘ f) (𝟙 Z' ⊗ₘ f) (g₁ ⊗ₘ 𝟙 Y) (g₂ ⊗ₘ 𝟙 Y) (g₁ ⊗ₘ 𝟙 X) (g₂ ⊗ₘ 𝟙 X)
    (tensorRightComp g₁ g₂ Y).inv (tensorRightComp g₁ g₂ X).hom (blockInterchange g₁ f).hom (blockInterchange g₂ f).hom W
  rw [← blockInterchange_comp_hom] at key
  simp only [rightStrandLift_hom, splitHeadR, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc] at key ⊢
  exact key

/-- **The unit square (U1_L) under `− ⊗ U_W`**: the left box in front of `L•_Y ⊗ U`, passing `f ⊗ U` (`boxLNatHeadR`), then `(k2)`
behind the box, is `(k2)` in front of the bare block, `(k3)` at `s`, then the box in front of `L•_X ⊗ U` —
`boxOfLunitInv_scalarBoxLNat` lifted on three letters. -/
theorem boxOfLunitInv_rightStrandLift_boxLNatHeadR {X Y : B} (f : X ⟶ Y) (s : unitObj B ⟶ unitObj B) (W : B) :
    (f ⊗ₘ 𝟙 W) ◁ (rightStrandLift (boxOfLunitInv Y s) W).hom ≫ (α_ (f ⊗ₘ 𝟙 W) (scalarBoxL (X := Y) s ⊗ₘ 𝟙 W) (lunitInv Y ⊗ₘ 𝟙 W)).inv ≫ (boxLNatHeadR W f s).hom ▷ (lunitInv Y ⊗ₘ 𝟙 W) ≫ (α_ (scalarBoxL (X := X) s ⊗ₘ 𝟙 W) (f ⊗ₘ 𝟙 W) (lunitInv Y ⊗ₘ 𝟙 W)).hom ≫ (scalarBoxL (X := X) s ⊗ₘ 𝟙 W) ◁ (rightStrandLift (lunitInvNaturality f) W).hom =
      (α_ (f ⊗ₘ 𝟙 W) (lunitInv Y ⊗ₘ 𝟙 W) ((s ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)).inv ≫ (rightStrandLift (lunitInvNaturality f) W).hom ▷ ((s ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (α_ (lunitInv X ⊗ₘ 𝟙 W) ((𝟙 (unitObj B) ⊗ₘ f) ⊗ₘ 𝟙 W) ((s ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)).hom ≫ (lunitInv X ⊗ₘ 𝟙 W) ◁ (rightStrandLift (blockInterchange s f) W).hom ≫ (α_ (lunitInv X ⊗ₘ 𝟙 W) ((s ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ((𝟙 (unitObj B) ⊗ₘ f) ⊗ₘ 𝟙 W)).inv ≫ (rightStrandLift (boxOfLunitInv X s) W).hom ▷ ((𝟙 (unitObj B) ⊗ₘ f) ⊗ₘ 𝟙 W) ≫ (α_ (scalarBoxL (X := X) s ⊗ₘ 𝟙 W) (lunitInv X ⊗ₘ 𝟙 W) ((𝟙 (unitObj B) ⊗ₘ f) ⊗ₘ 𝟙 W)).hom := by
  have hbn : (boxLNatHeadR W f s).hom = (rightStrandLift (scalarBoxLNat f s).symm W).hom := rfl
  have hB : f ◁ (boxOfLunitInv Y s).hom ≫ ((α_ f (scalarBoxL s) (lunitInv Y)).inv ≫ (scalarBoxLNat f s).symm.hom ▷ lunitInv Y ≫ (α_ (scalarBoxL s) f (lunitInv Y)).hom) ≫ scalarBoxL s ◁ (lunitInvNaturality f).hom =
      ((α_ f (lunitInv Y) (s ⊗ₘ 𝟙 Y)).inv ≫ (lunitInvNaturality f).hom ▷ (s ⊗ₘ 𝟙 Y) ≫ (α_ (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f) (s ⊗ₘ 𝟙 Y)).hom) ≫ lunitInv X ◁ (blockInterchange s f).hom ≫ ((α_ (lunitInv X) (s ⊗ₘ 𝟙 X) (𝟙 (unitObj B) ⊗ₘ f)).inv ≫ (boxOfLunitInv X s).hom ▷ (𝟙 (unitObj B) ⊗ₘ f) ≫ (α_ (scalarBoxL s) (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f)).hom) := boxOfLunitInv_scalarBoxLNat f s
  rw [hbn, ← cancel_mono (tensorRightComp₃ (scalarBoxL (X := X) s) (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f) W).hom]
  simp only [Category.assoc]
  rw [rightStrandLift_whiskerLeft_merge₃ W (scalarBoxL (X := X) s) (lunitInvNaturality f),
    rightStrandLift_whiskerRight_merge₃_assoc W (scalarBoxLNat f s).symm (lunitInv Y),
    rightStrandLift_whiskerLeft_merge₃_assoc W f (boxOfLunitInv Y s),
    rightStrandLift_whiskerRight_merge₃ W (boxOfLunitInv X s) (𝟙 (unitObj B) ⊗ₘ f),
    rightStrandLift_whiskerLeft_merge₃_assoc W (lunitInv X) (blockInterchange s f),
    rightStrandLift_whiskerRight_merge₃_assoc W (lunitInvNaturality f) (s ⊗ₘ 𝟙 Y)]
  rw [map₂_mkHom_comp_id, map₂_mkHom_comp_id, map₂_mkHom_comp_id, map₂_mkHom_comp_id, hB]

/-- **The square of `(k2)` without the exit**: `(k2)` in front of the scalar-headed block, `(k3)` at `s ≫ x`, then the box in
front of `L•_X ⊗ U` (`toBoxLHeadR`) is the box in front of `L•_Y ⊗ U`, passing `f ⊗ U` (`boxLNatHeadR`), then `(k2)` and `(k3)` at
`x` behind the box. -/
theorem lunitInvNat_interchange_toBoxLHeadR {Z X Y : B} (f : X ⟶ Y) (x : unitObj B ⟶ Z) (s : unitObj B ⟶ unitObj B) (W : B) :
    (rightStrandLift (lunitInvNaturality f) W).hom ▷ (((s ≫ x) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⊗≫ (lunitInv X ⊗ₘ 𝟙 W) ◁ (rightStrandLift (blockInterchange (s ≫ x) f) W).hom ⊗≫ (toBoxLHeadR W X x s).hom ▷ ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 W) =
      𝟙 _ ⊗≫ (f ⊗ₘ 𝟙 W) ◁ (toBoxLHeadR W Y x s).hom ⊗≫ (boxLNatHeadR W f s).hom ▷ ((lunitInv Y ⊗ₘ 𝟙 W) ≫ ((x ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫ (scalarBoxL (X := X) s ⊗ₘ 𝟙 W) ◁ ((rightStrandLift (lunitInvNaturality f) W).hom ▷ ((x ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫ (scalarBoxL (X := X) s ⊗ₘ 𝟙 W) ◁ ((lunitInv X ⊗ₘ 𝟙 W) ◁ (rightStrandLift (blockInterchange x f) W).hom) ⊗≫ 𝟙 _ := by
  have h3 := boxOfLunitInv_rightStrandLift_boxLNatHeadR f s W
  have hex1 : (rightStrandLift (lunitInvNaturality f) W).hom ▷ (((s ≫ x) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ ((lunitInv X ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ f) ⊗ₘ 𝟙 W)) ◁ (splitHeadR W Y s x).hom =
      ((f ⊗ₘ 𝟙 W) ≫ (lunitInv Y ⊗ₘ 𝟙 W)) ◁ (splitHeadR W Y s x).hom ≫ (rightStrandLift (lunitInvNaturality f) W).hom ▷ (((s ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ ((x ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) := (whisker_exchange _ _).symm
  have hc : (splitHeadR W X s x).inv ≫ (splitHeadR W X s x).hom = 𝟙 _ := Iso.inv_hom_id _
  have hex2 : ((lunitInv X ⊗ₘ 𝟙 W) ≫ ((s ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W)) ◁ (rightStrandLift (blockInterchange x f) W).hom ≫ (rightStrandLift (boxOfLunitInv X s) W).hom ▷ (((x ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 W)) =
      (rightStrandLift (boxOfLunitInv X s) W).hom ▷ (((𝟙 (unitObj B) ⊗ₘ f) ⊗ₘ 𝟙 W) ≫ ((x ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ≫ ((scalarBoxL (X := X) s ⊗ₘ 𝟙 W) ≫ (lunitInv X ⊗ₘ 𝟙 W)) ◁ (rightStrandLift (blockInterchange x f) W).hom := whisker_exchange _ _
  rw [rightStrandLift_blockInterchange_comp, toBoxLHeadR_hom W X x s, toBoxLHeadR_hom W Y x s]
  calc _ = 𝟙 _ ⊗≫ ((rightStrandLift (lunitInvNaturality f) W).hom ▷ (((s ≫ x) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ ((lunitInv X ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ f) ⊗ₘ 𝟙 W)) ◁ (splitHeadR W Y s x).hom) ⊗≫ (lunitInv X ⊗ₘ 𝟙 W) ◁ ((rightStrandLift (blockInterchange s f) W).hom ▷ ((x ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫ ((lunitInv X ⊗ₘ 𝟙 W) ≫ ((s ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W)) ◁ (rightStrandLift (blockInterchange x f) W).hom ⊗≫ (lunitInv X ⊗ₘ 𝟙 W) ◁ (((splitHeadR W X s x).inv ≫ (splitHeadR W X s x).hom) ▷ ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 W)) ⊗≫ (rightStrandLift (boxOfLunitInv X s) W).hom ▷ (((x ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((f ⊗ₘ 𝟙 W) ≫ (lunitInv Y ⊗ₘ 𝟙 W)) ◁ (splitHeadR W Y s x).hom ⊗≫ (rightStrandLift (lunitInvNaturality f) W).hom ▷ (((s ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ ((x ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫ (lunitInv X ⊗ₘ 𝟙 W) ◁ ((rightStrandLift (blockInterchange s f) W).hom ▷ ((x ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ⊗≫ (((lunitInv X ⊗ₘ 𝟙 W) ≫ ((s ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W)) ◁ (rightStrandLift (blockInterchange x f) W).hom ≫ (rightStrandLift (boxOfLunitInv X s) W).hom ▷ (((x ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 _ := by
        rw [hex1, hc]
        bicategory
    _ = 𝟙 _ ⊗≫ ((f ⊗ₘ 𝟙 W) ≫ (lunitInv Y ⊗ₘ 𝟙 W)) ◁ (splitHeadR W Y s x).hom ⊗≫ ((α_ (f ⊗ₘ 𝟙 W) (lunitInv Y ⊗ₘ 𝟙 W) ((s ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)).inv ≫ (rightStrandLift (lunitInvNaturality f) W).hom ▷ ((s ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (α_ (lunitInv X ⊗ₘ 𝟙 W) ((𝟙 (unitObj B) ⊗ₘ f) ⊗ₘ 𝟙 W) ((s ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)).hom ≫ (lunitInv X ⊗ₘ 𝟙 W) ◁ (rightStrandLift (blockInterchange s f) W).hom ≫ (α_ (lunitInv X ⊗ₘ 𝟙 W) ((s ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ((𝟙 (unitObj B) ⊗ₘ f) ⊗ₘ 𝟙 W)).inv ≫ (rightStrandLift (boxOfLunitInv X s) W).hom ▷ ((𝟙 (unitObj B) ⊗ₘ f) ⊗ₘ 𝟙 W) ≫ (α_ (scalarBoxL (X := X) s ⊗ₘ 𝟙 W) (lunitInv X ⊗ₘ 𝟙 W) ((𝟙 (unitObj B) ⊗ₘ f) ⊗ₘ 𝟙 W)).hom) ▷ ((x ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⊗≫ ((scalarBoxL (X := X) s ⊗ₘ 𝟙 W) ≫ (lunitInv X ⊗ₘ 𝟙 W)) ◁ (rightStrandLift (blockInterchange x f) W).hom ⊗≫ 𝟙 _ := by
        rw [hex2]
        bicategory
    _ = 𝟙 _ ⊗≫ ((f ⊗ₘ 𝟙 W) ≫ (lunitInv Y ⊗ₘ 𝟙 W)) ◁ (splitHeadR W Y s x).hom ⊗≫ ((f ⊗ₘ 𝟙 W) ◁ (rightStrandLift (boxOfLunitInv Y s) W).hom ≫ (α_ (f ⊗ₘ 𝟙 W) (scalarBoxL (X := Y) s ⊗ₘ 𝟙 W) (lunitInv Y ⊗ₘ 𝟙 W)).inv ≫ (boxLNatHeadR W f s).hom ▷ (lunitInv Y ⊗ₘ 𝟙 W) ≫ (α_ (scalarBoxL (X := X) s ⊗ₘ 𝟙 W) (f ⊗ₘ 𝟙 W) (lunitInv Y ⊗ₘ 𝟙 W)).hom ≫ (scalarBoxL (X := X) s ⊗ₘ 𝟙 W) ◁ (rightStrandLift (lunitInvNaturality f) W).hom) ▷ ((x ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ⊗≫ ((scalarBoxL (X := X) s ⊗ₘ 𝟙 W) ≫ (lunitInv X ⊗ₘ 𝟙 W)) ◁ (rightStrandLift (blockInterchange x f) W).hom ⊗≫ 𝟙 _ := by
        rw [← h3]
    _ = _ := by
        bicategory

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- **Square BOX of (C_h), `(k2)`, the box square**: `ScalarHeadBoxSquareLo dR dS s M N` — `lunitInvNat_interchange_toBoxLHeadR` at
`M` and `C_S` under `− ⊗ U_{R'}`, one interchange with the exit `boxExitHeadLo`, and `(k3) ≫ (k3)⁻¹ = 𝟙` at `C_S`. -/
theorem scalarHeadBoxSquareLo : ScalarHeadBoxSquareLo dR dS s M N := by
  have key : (k2 dR M).hom ▷ (((s ≫ dS.coev) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ⊗≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ (k3 dR (dS.withSource (s ≫ dS.coev)) M).hom ⊗≫ (toBoxLHeadR dR.dual R dS.coev s).hom ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) =
      𝟙 _ ⊗≫ (M ⊗ₘ 𝟙 dR.dual) ◁ (toBoxLHeadR dR.dual S dS.coev s).hom ⊗≫ (boxLNatHeadR dR.dual M s).hom ▷ ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (scalarBoxL (X := R) s ⊗ₘ 𝟙 dR.dual) ◁ ((k2 dR M).hom ▷ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (scalarBoxL (X := R) s ⊗ₘ 𝟙 dR.dual) ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ (k3 dR dS M).hom) ⊗≫ 𝟙 _ :=
    lunitInvNat_interchange_toBoxLHeadR M dS.coev s dR.dual
  have e3 : (innerHeadCarrier₃ dR dS s M N).hom =
      (dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ ((k3 dR (dS.withSource (s ≫ dS.coev)) M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫ (innerHeadCarrier₄ dR dS s M N).hom ⊗≫
        s ◁ (dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ ((k3 dR dS M).inv ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) := rfl
  have e4 : (innerHeadCarrier₄ dR dS s M N).hom =
      𝟙 _ ⊗≫ (innerHeadLo₄ dR dS s).hom ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫ 𝟙 _ := rfl
  have eh4 : (innerHeadLo₄ dR dS s).hom =
      𝟙 _ ⊗≫ dR.coev ◁ (toBoxLHeadR dR.dual R dS.coev s).hom ⊗≫ (boxExitHeadLo dR s).hom ▷ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ⊗≫ 𝟙 _ := rfl
  have e2 : (innerHeadCarrier₂ dR dS s M N).hom =
      𝟙 _ ⊗≫ (innerHeadLo₂ dR dS s M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ 𝟙 _ := rfl
  have eh2 : (innerHeadLo₂ dR dS s M).hom =
      𝟙 _ ⊗≫ dR.coev ◁ ((M ⊗ₘ 𝟙 dR.dual) ◁ (toBoxLHeadR dR.dual S dS.coev s).hom) ⊗≫ dR.coev ◁ ((boxLNatHeadR dR.dual M s).hom ▷ ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))) ⊗≫
        (boxExitHeadLo dR s).hom ▷ ((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ 𝟙 _ := rfl
  have hexT : (dR.coev ≫ (scalarBoxL (X := R) s ⊗ₘ 𝟙 dR.dual)) ◁ (((k2 dR M).hom ▷ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (α_ (lunitInv R ⊗ₘ 𝟙 dR.dual) ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)).hom ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ (k3 dR dS M).hom) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫ (boxExitHeadLo dR s).hom ▷ (((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual))) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
      (boxExitHeadLo dR s).hom ▷ ((((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫ (s ≫ dR.coev) ◁ (((k2 dR M).hom ▷ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (α_ (lunitInv R ⊗ₘ 𝟙 dR.dual) ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)).hom ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ (k3 dR dS M).hom) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) := whisker_exchange _ _
  have hc : (k3 dR dS M).hom ≫ (k3 dR dS M).inv = 𝟙 _ := Iso.hom_inv_id _
  unfold ScalarHeadBoxSquareLo
  rw [e3, e4, eh4, e2, eh2]
  calc _ = 𝟙 _ ⊗≫ dR.coev ◁ (((k2 dR M).hom ▷ (((s ≫ dS.coev) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ⊗≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ (k3 dR (dS.withSource (s ≫ dS.coev)) M).hom ⊗≫ (toBoxLHeadR dR.dual R dS.coev s).hom ▷ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫ (boxExitHeadLo dR s).hom ▷ (((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual))) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫ s ◁ (dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ ((k3 dR dS M).inv ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ dR.coev ◁ (((M ⊗ₘ 𝟙 dR.dual) ◁ (toBoxLHeadR dR.dual S dS.coev s).hom) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫ dR.coev ◁ (((boxLNatHeadR dR.dual M s).hom ▷ ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫ ((dR.coev ≫ (scalarBoxL (X := R) s ⊗ₘ 𝟙 dR.dual)) ◁ (((k2 dR M).hom ▷ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (α_ (lunitInv R ⊗ₘ 𝟙 dR.dual) ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)).hom ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ (k3 dR dS M).hom) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫ (boxExitHeadLo dR s).hom ▷ (((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual))) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ⊗≫ s ◁ (dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ ((k3 dR dS M).inv ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫ 𝟙 _ := by
        rw [key]
        bicategory
    _ = 𝟙 _ ⊗≫ dR.coev ◁ (((M ⊗ₘ 𝟙 dR.dual) ◁ (toBoxLHeadR dR.dual S dS.coev s).hom) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫ dR.coev ◁ (((boxLNatHeadR dR.dual M s).hom ▷ ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫ ((boxExitHeadLo dR s).hom ▷ ((((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫ (s ≫ dR.coev) ◁ (((k2 dR M).hom ▷ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (α_ (lunitInv R ⊗ₘ 𝟙 dR.dual) ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)).hom ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ (k3 dR dS M).hom) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ⊗≫ s ◁ (dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ ((k3 dR dS M).inv ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫ 𝟙 _ := by
        rw [hexT]
    _ = 𝟙 _ ⊗≫ dR.coev ◁ (((M ⊗ₘ 𝟙 dR.dual) ◁ (toBoxLHeadR dR.dual S dS.coev s).hom) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫ dR.coev ◁ (((boxLNatHeadR dR.dual M s).hom ▷ ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫ (boxExitHeadLo dR s).hom ▷ ((((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫ s ◁ (dR.coev ◁ ((k2 dR M).hom ▷ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫ s ◁ (dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ (((k3 dR dS M).hom ≫ (k3 dR dS M).inv) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hc]
        bicategory

end Cattrace.ShadowEvents
