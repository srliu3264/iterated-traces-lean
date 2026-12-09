import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions
import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.InnerCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.LeftBoxMate
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.LeftBoxNatUnit
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.LeftBoxTransfer
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqBlock
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqTensorLeft
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorShift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevLambda
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The left scalar box under `− ⊗ U_W` is natural in the strand: `ScalarBoxLNatTensorRight g W s`

Three theorems, proved, no `sorry` (proved by SHEAF G2 hand FR for G4, 2026-12-02); the third is the proposition
`ScalarBoxLNatTensorRight g W s` of `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions`, which that module lists as its
region (c3): the reading of the left scalar box under `− ⊗ U_W` is natural in the strand. Generic: 1-cells `g : X ⟶ Y`, `e : V ⟶ V'`, a
0-cell `W`, a scalar `s : I ⟶ I`; no datum, no syllepsis cell, no triangle 2-cell of a duality.

`I` is the unit 0-cell, `U_W` the identity 1-cell, `L_W : I ⊗ W ⟶ W` the left unitor with its pseudonaturality square `L_e`
(`lunitNat e`). The left scalar box is `[s]_W = L•_W ⊙ (s ⊗ U_W) ⊙ L_W` (`scalarBoxL s`); `cL_e : [s]_V ⊙ e ≅ e ⊙ [s]_{V'}` is its centrality
(`scalarBoxLNat e s`), `STR(A, W) : [s]_A ⊗ U_W ≅ [s]_{A⊗W}` its reading under `− ⊗ U_W` (`scalarBoxLTensorRight A W s`),
`β_V : (s ⊗ U_V) ⊙ L_V ≅ L_V ⊙ [s]_V` the bare block read as a box behind `L_V` (`boxOfLunit V s`) and `βR(V, W)` the same under `− ⊗ U_W`
(`boxOfLunitR V W s`). `compNat` pastes two squares along their common 1-cell, `whiskerNatRight n (𝟙 W)` is the square `n` under
`− ⊗ U_W` between the tensorators, and `IsModif n n' θ θ'` is the modification axiom at one 1-cell (`x ◁ θ ; n' = n ; θ' ▷ y`).

* `boxOfLunit_isModif e s` — the unit square of the box as a modification axiom: `β` is a modification from the pasting of the
  interchange of `s` and `e` with `L_e` to the pasting of `L_e` with the inverse centrality `cL_e⁻¹`, with components `β_{V'}`, `β_V`.
* `boxOfLunitR_window e W s` — the same square under `− ⊗ U_W`: the images of the inverse of `L_e` and of the inverse interchange under
  `− ⊗ U_W`, followed by `βR(V', W)`, equal `βR(V, W) ▷ (e ⊗ U_W)` followed by the images of `cL_e` and of the inverse of `L_e`, with the
  associators of the bicategory between: 2-cells
  `(((s ⊗ U_V) ⊗ U_W) ⊙ (L_V ⊗ U_W)) ⊙ (e ⊗ U_W) ⟹ ((U_I ⊗ e) ⊗ U_W) ⊙ ((L_{V'} ⊗ U_W) ⊙ ([s]_{V'} ⊗ U_W))`.
* `scalarBoxLNat_tensorRight g W s : ScalarBoxLNatTensorRight g W s` — the inverse centrality `cL_g⁻¹` under `− ⊗ U_W`, between the two
  tensorators (`tensorRightComp g [s]_Y W`, then `⊗` applied to `(cL_g⁻¹, 𝟙)`, then the inverse of `tensorRightComp [s]_X g W`), equals
  `(g ⊗ U_W) ◁ STR(Y, W)`, then the inverse centrality of the box of the tensor objects at `g ⊗ U_W`, then `STR(X, W)⁻¹ ▷ (g ⊗ U_W)`:
  2-cells `(g ⊗ U_W) ⊙ ([s]_Y ⊗ U_W) ⟹ ([s]_X ⊗ U_W) ⊙ (g ⊗ U_W)`.

**The class.** The first two theorems are typed over and bind `MonoidalBicategoryWeak`. The third binds
`SymmetricMonoidalBicategoryWeak` because the proposition is typed over that class in its module; its proof uses no braiding and
no syllepsis.

**Proof.** The transfer `scalarBoxLSquare_of_shiftCellMirror` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.LeftBoxTransfer`) at
`ℓ = g ⊗ U_W` reduces the square of the box to a statement on the bare block, and that statement is the formal pasting `scalarBoxSqBlock_transfer_abs`
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqBlock`, over any bicategory) of three facts:
(1) the carrying cell `shiftCellMirror (g ⊗ U_W) s` in letters, by the formal `evaluatorShift_abs`
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqTensorLeft`) from `k16Gen_evaluator_shift_mirror g s` (the slot cell `k6Gen`
through the strand), `evalWindow_inv_mirror` and `whiskerNatRight_id_inv_weak`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorComp`, `…EvalGenMirrorShift`);
(2) the modification axiom of the 2-unitor `leftTwoUnitorAssocInv` at `(g, U_W)` read backwards
(`rightTwoUnitor_naturality_inv_mirror`, `rightTwoUnitorTgtNat_inv_eq_mirror`,
`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorComp`);
(3) `boxOfLunitR_window g W s`. The window is the unit square `boxOfLunit_scalarBoxLNat`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.LeftBoxNatUnit`) read as a modification axiom (`boxOfLunit_isModif`, by the formal
`unitSquare_eq_modification_abs`), carried through the pseudofunctor `− ⊗ U_W` (`IsModif.map₂`, `Cattrace.Bicategory.ComponentModification`;
`postNat_tensorRight`, `Cattrace.Bicategory.Monoidal.ModificationAxioms`) and composed with the modification axiom of the tensorator on
both sides (`tensorRightComp_whiskerNatRight_isModif_weak`,
`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevLambda`; the formal `modification_trans₃_abs`,
`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqTensorLeft`).
The transfer gives the square in the form `STR(X, W) ▷ ℓ ; cL_ℓ = (the tensored inverse centrality)⁻¹ ; ℓ ◁ STR(Y, W)`; the proposition
states it solved for the tensored inverse centrality (`boxLNatHeadR W g s`,
`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.InnerCells`, of which the left side of the proposition is the `hom`), and the last
lines of the proof invert both sides.

**Source.** No document states it; it is a formal consequence of the pseudonaturality of `L`, of the modification axioms of the
unit of `L ⊣ L•` and of the 2-unitor of `L`, and of the pseudofunctor `− ⊗ U_W`. The statement is the proposition
`ScalarBoxLNatTensorRight` of `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions`, unchanged. The proof is the left twin of
that of `scalarBoxSqTensorLeft` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqTensorLeft`), the same square for the right
scalar box, and cites its formal lemmas.

**The consumer.** The assembly `scalarSwapHeadEnd_of_regions` of `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions` takes
the proposition at a 1-cell `X : A ⟶ A` and the dual 0-cell of its datum.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The unit square (U1_L) as a modification axiom: `boxOfLunit` is a modification from "the bare block, then `L`" to "`L`, then the
left box", at the 1-cell `e` (the left twin of `boxOfRunit_isModif`). -/
theorem boxOfLunit_isModif {V V' : B} (e : V ⟶ V') (s : unitObj B ⟶ unitObj B) :
    IsModif (compNat (blockInterchange s e) (lunitNat e)) (compNat (lunitNat e) (scalarBoxLNat e s).symm)
      (boxOfLunit V' s).hom (boxOfLunit V s).hom := by
  unfold IsModif
  rw [compNat_hom, compNat_hom]
  exact unitSquare_eq_modification_abs (bi := (blockInterchange s e).symm) (boxOfLunit_scalarBoxLNat e s)

/-- (U1_L) under `− ⊗ U_W`: the window of `boxOfLunitR` at the images of the naturality squares of `e` (the left twin of
`boxOfRunitL_window`). -/
theorem boxOfLunitR_window {V V' : B} (e : V ⟶ V') (W : B) (s : unitObj B ⟶ unitObj B) :
    (α_ _ _ _).hom ≫ ((s ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ◁ (whiskerNatRight (lunitNat e) (𝟙 W)).inv ≫ (α_ _ _ _).inv ≫
        (whiskerNatRight (blockInterchange s e) (𝟙 W)).inv ▷ (lunit V' ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        ((𝟙 (unitObj B) ⊗ₘ e) ⊗ₘ 𝟙 W) ◁ (boxOfLunitR V' W s).hom =
      (boxOfLunitR V W s).hom ▷ (e ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        (lunit V ⊗ₘ 𝟙 W) ◁ (whiskerNatRight (scalarBoxLNat e s).symm (𝟙 W)).inv ≫ (α_ _ _ _).inv ≫
        (whiskerNatRight (lunitNat e) (𝟙 W)).inv ▷ (scalarBoxL (X := V') s ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom := by
  have h1 := tensorRightComp_whiskerNatRight_isModif_weak (blockInterchange s e) (lunitNat e) (𝟙 W)
  have h2 := IsModif.map₂ (tensorRight W) (boxOfLunit_isModif e s)
  rw [postNat_tensorRight, postNat_tensorRight] at h2
  have h3 := tensorRightComp_whiskerNatRight_isModif_weak (lunitNat e) (scalarBoxLNat e s).symm (𝟙 W)
  unfold IsModif at h1 h2 h3
  have key := modification_trans₃_abs h1 h2 h3
  simp only [compNat, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc] at key
  exact key

end MonoidalBicategory

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(c3)** `ScalarBoxLNatTensorRight g W s`: the centrality of the left scalar box at `g ⊗ U_W`, between the readings
`scalarBoxLTensorRight`, is its centrality at `g` under `− ⊗ U_W`. -/
theorem scalarBoxLNat_tensorRight {X Y : B} (g : X ⟶ Y) (W : B) (s : unitObj B ⟶ unitObj B) :
    ScalarBoxLNatTensorRight g W s := by
  have hρ : (leftTwoUnitorAssocInv X W).hom ▷ (g ⊗ₘ 𝟙 W) ≫ (lunitNat (g ⊗ₘ 𝟙 W)).inv =
      (α_ _ _ _).hom ≫ assocInv (unitObj B) X W ◁ (whiskerNatRight (lunitNat g) (𝟙 W)).symm.hom ≫ (α_ _ _ _).inv ≫
        (assocInvNat (𝟙 (unitObj B)) g (𝟙 W)).inv ▷ (lunit Y ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        (𝟙 (unitObj B) ⊗ₘ (g ⊗ₘ 𝟙 W)) ◁ (leftTwoUnitorAssocInv Y W).hom := by
    have h0 := rightTwoUnitor_naturality_inv_mirror (𝟙 W) g
    rw [rightTwoUnitorTgtNat_inv_eq_mirror] at h0
    simp only [Category.assoc] at h0
    exact h0.symm
  have hw := whiskerNatRight_id_inv_weak W (blockInterchange s g)
  have hK := k16Gen_evaluator_shift_mirror (X' := W) g s
  rw [← hw] at hK
  have hsh := evaluatorShift_abs (sh := shiftCellMirror (g ⊗ₘ 𝟙 W) s) (WX := evalWindowMirror W X s)
    (WY := evalWindowMirror W Y s) (kX := k6Gen s X W) (kY := k6Gen s Y W)
    (biV := (whiskerNatRight (blockInterchange s g) (𝟙 W)).symm) (bi := (blockInterchange s (g ⊗ₘ 𝟙 W)).symm)
    (ρX := (leftTwoUnitorAssocInv X W).symm) (ρY := (leftTwoUnitorAssocInv Y W).symm)
    (by unfold shiftCellMirror; simp only [Iso.symm_hom]) (evalWindow_inv_mirror W X s)
    (by simp [evalWindowMirror]) hρ hK
  have key := scalarBoxLSquare_of_shiftCellMirror (g ⊗ₘ 𝟙 W) s (whiskerNatRight (scalarBoxLNat g s).symm (𝟙 W)).inv
    (scalarBoxSqBlock_transfer_abs (biR := (whiskerNatRight (lunitNat g) (𝟙 W)).symm)
      (biV := (whiskerNatRight (blockInterchange s g) (𝟙 W)).symm)
      (biB := (whiskerNatRight (scalarBoxLNat g s).symm (𝟙 W)).symm)
      (ρX := (leftTwoUnitorAssocInv X W).symm) (ρY := (leftTwoUnitorAssocInv Y W).symm)
      hsh hρ (boxOfLunitR_window g W s))
  rw [whiskerNatRight_id_inv_weak] at key
  -- `key` is the square solved for the centrality at `g ⊗ U_W`; (c3) is the same square solved for the tensored centrality
  have key' : (scalarBoxLTensorRight X W s).hom ▷ (g ⊗ₘ 𝟙 W) ≫ (scalarBoxLNat (g ⊗ₘ 𝟙 W) s).hom =
      (boxLNatHeadR W g s).inv ≫ (g ⊗ₘ 𝟙 W) ◁ (scalarBoxLTensorRight Y W s).hom := by
    simpa only [boxLNatHeadR, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
      Category.assoc] using key
  have e : whiskerRightIso (scalarBoxLTensorRight X W s) (g ⊗ₘ 𝟙 W) ≪≫ scalarBoxLNat (g ⊗ₘ 𝟙 W) s =
      (boxLNatHeadR W g s).symm ≪≫ whiskerLeftIso (g ⊗ₘ 𝟙 W) (scalarBoxLTensorRight Y W s) := Iso.ext key'
  have e' := congrArg Iso.inv e
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv] at e'
  unfold ScalarBoxLNatTensorRight
  show (boxLNatHeadR W g s).hom = _
  rw [e', whiskerLeft_hom_inv_assoc]

end MonoidalBicategory

end Cattrace
