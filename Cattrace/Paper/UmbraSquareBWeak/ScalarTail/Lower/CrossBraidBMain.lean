import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraidBGlue
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.CrossBraidAMain
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.LeftBoxMate
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapIndependent
import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.ScalarBoxLeftAssoc
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxInterchange
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.WhiskerNatLean
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.AdjunctionTriangle
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence

/-!
# The right scalar box across the braiding, second half: the helper cell against the swap at a tensor object (no hypothesis)

Two theorems, proved, no `sorry` (proved by SHEAF G4 hand S1W, 2026-12-02). Generic at 0-cells and a scalar `s : I ⟶ I`: no datum, no
syllepsis cell, no triangle 2-cell of a duality. The declaration docstrings call the second theorem (B-w) — part (B) of the proof of
the proposition `ScalarBoxCrossBraid` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraid`, there called (Ξ)), whiskered.

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `a•` the inverse associator, `L_W`, `R_W` the unitors,
`u_W : b_{I,W} ⊙ R_W ≅ L_W` the unit cell `braidUnitUIso W`. The right scalar box is `[s]_R^W = R•_W ⊙ (U_W ⊗ s) ⊙ R_W` (`Cattrace.ScalarBox.scalarBox s`,
`Cattrace.Bicategory.Monoidal.ScalarBox`), the left one `[s]_L^W = L•_W ⊙ (s ⊗ U_W) ⊙ L_W` (`scalarBoxL s`), read to the left of two
strands by `scalarBoxLTensorRight A A' s : [s]_L^A ⊗ U_{A'} ≅ [s]_L^{A⊗A'}` (`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`). A bare
block is a box behind the unitor by `boxOfRunit W s` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`) and `boxOfLunit W s`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.LeftBoxMate`). The swap `bigSqBoxSwap W s : [s]_R^W ≅ [s]_L^W`
(`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`) is built through `u_W`; `bigSqBoxSwapOf W s u` is the same text for an arbitrary
trivialization `u : b_{I,W} ⊙ R_W ≅ L_W` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapIndependent`). `crossKR A A' s` is the helper
cell of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.CrossBraidAMain`: the box `[s]_R^A ⊗ U_{A'}` behind `R_A ⊗ U_{A'}` is the box
`[s]_R^{A⊗A'}` behind it.

* `bigSqBoxSwapOf_behind X s u` — THE SWAP READ BEHIND `L_X`, for any trivialization `u`: `u ▷ [s]_R^X`, then `L_X ◁ bigSqBoxSwapOf X s u`,
  equals the box read back as a bare block behind `R_X` (`boxOfRunit X s`, inverted, whiskered by `b_{I,X}`), the inverse of the
  pseudonaturality square of the braiding at `(s, U_X)` (`braidNat s (𝟙 X)`, whiskered by `R_X`), `(s ⊗ U_X) ◁ u`, and the bare block
  read as a left box behind `L_X` (`boxOfLunit X s`): 2-cells `(b_{I,X} ⊙ R_X) ⊙ [s]_R^X ⟹ L_X ⊙ [s]_L^X`.
* `crossBraidB A A' s` — `crossKR A A' s` followed by the swap at the tensor object (`(R_A ⊗ U_{A'}) ◁ bigSqBoxSwap (A ⊗ A') s`) equals
  `R_A ⊗ U_{A'}` whiskered onto the swap at `A` under `− ⊗ U_{A'}` (`⊗` applied to `(bigSqBoxSwap A s, 𝟙)`) followed by
  `scalarBoxLTensorRight A A' s`; both sides whiskered on the left by `a•_{I,A,A'} ⊙ (b_{I,A} ⊗ U_{A'})`. No hypothesis.

**The class.** Typed over and binds `SymmetricMonoidalBicategoryWeak` (the class of the modules of the swap).

**Proof.** `bigSqBoxSwapOf_behind` is `swapCore_behind` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraidBGlue`) at the unit
and counit of `L ⊣ L•` with their left triangle identity and the unit of `R ⊣ R•`, after `bigSqBoxSwapOf_hom`. `crossBraidB` is one
application of `crossB_applied` (the same module) with:
`bigSqBoxSwap_tensor_eq_split` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapIndependent`: the swap at `A ⊗ A'` is the swap text
at the trivialization `braidUnitUSplitW A A'`, the split chain of `Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor`; the
proposition `BraidUnitUTensorWeak` is not used); that chain cell by cell, by `rfl`; the modification axiom of the hexagon variation
`R̂` at `(s, U_A, U_{A'})`, `hexRVar₁_isModif` (`Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor`); `braidNat_natural` at the unit
constraint of `⊗` (`Cattrace.Bicategory.Monoidal.BraidingNaturality`); `bigSqBoxSwapOf_behind` at `A ⊗ A'` and — carried by the
pseudofunctor `− ⊗ A'` (`swapBehind_map`, `tensorRight_mapComp_eq` of `Cattrace.Bicategory.Monoidal.TensorWith`,
`whiskerNatRight_id_hom` of `Cattrace.Bicategory.Monoidal.WhiskerNatLean`) — at `A`; the mate square of the left box,
`k6Tau_boxOfLunit` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.LeftBoxMate`).

**Source.** No document states them; they are formal consequences of the pseudonaturality of the braiding and of the unitors and
of the modification axiom of the hexagon.

**The consumer.** `scalarBoxCrossBraid_of_runit` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraidBridge`) takes
`crossBraidB`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The swap read behind `L`**, for any trivialization `u : b_{I,X} ⊙ R_X ≅ L_X`: the right box behind `b_{I,X} ⊙ R_X`, swapped and
read behind `L_X`, is the bare block carried through `R_X` (`boxOfRunit`, inverted), across `b_{I,X}` (`braidNat s (𝟙 X)`,
inverted), `u`, and read as a left box behind `L_X` (`boxOfLunit`). -/
theorem bigSqBoxSwapOf_behind (X : B) (s : unitObj B ⟶ unitObj B) (u : braid (unitObj B) X ≫ runit X ≅ lunit X) :
    u.hom ▷ Cattrace.ScalarBox.scalarBox (X := X) s ≫ lunit X ◁ (bigSqBoxSwapOf X s u).hom =
      (α_ _ _ _).hom ≫ braid (unitObj B) X ◁ (boxOfRunit X s).inv ≫ (α_ _ _ _).inv ≫
        (braidNat s (𝟙 X)).inv ▷ runit X ≫ (α_ _ _ _).hom ≫ (s ⊗ₘ 𝟙 X) ◁ u.hom ≫ (boxOfLunit X s).hom := by
  rw [bigSqBoxSwapOf_hom]
  exact swapCore_behind (lUnit X) (lCounit X) ((lunitEquiv B).app X).adj.left_triangle_explicit (Cattrace.ScalarBox.rUnit X)
    (braidNat s (𝟙 X)) u

/-- **(B-w)**: part (B) of the bridge of (Ξ), whiskered by `a•_{I,A,A'} ⊙ (b_{I,A} ⊗ U_{A'})` and read behind `R_A ⊗ U_{A'}`. -/
theorem crossBraidB (A A' : B) (s : unitObj B ⟶ unitObj B) :
    (assocInv (unitObj B) A A' ≫ (braid (unitObj B) A ⊗ₘ 𝟙 A')) ◁
        ((crossKR A A' s).hom ≫ (runit A ⊗ₘ 𝟙 A') ◁ (bigSqBoxSwap (A ⊗ A') s).hom) =
      (assocInv (unitObj B) A A' ≫ (braid (unitObj B) A ⊗ₘ 𝟙 A')) ◁
        ((runit A ⊗ₘ 𝟙 A') ◁ ((tensorFun B).map₂ ((bigSqBoxSwap A s).hom ×ₘ 𝟙 (𝟙 A')) ≫
          (scalarBoxLTensorRight A A' s).hom)) := by
  have hu₁ : braidUnitUSplitW A A' =
      whiskerRightIso (hexRVar₁ (unitObj B) A A') (runit (A ⊗ A')) ≪⊗≫
        whiskerLeftIso (assocInv (unitObj B) A A' ≫ (braid (unitObj B) A ⊗ₘ 𝟙 A') ≫ assoc A (unitObj B) A' ≫
            (𝟙 A ⊗ₘ braid (unitObj B) A'))
          (rightTwoUnitorAssocInv A A') ≪⊗≫
        whiskerLeftIso (assocInv (unitObj B) A A' ≫ (braid (unitObj B) A ⊗ₘ 𝟙 A') ≫ assoc A (unitObj B) A')
          (tlComp₂₁ A (braidUnitUIso A')) ≪⊗≫
        whiskerLeftIso (assocInv (unitObj B) A A' ≫ (braid (unitObj B) A ⊗ₘ 𝟙 A')) (middleTwoUnitor A A').symm ≪⊗≫
        whiskerLeftIso (assocInv (unitObj B) A A') (trComp₂₁ (braidUnitUIso A) A') ≪⊗≫
        leftTwoUnitorAssocInv A A' :=
    rfl
  have hR : (braidNat s (𝟙 A ⊗ₘ 𝟙 A')).hom =
      𝟙 ((s ⊗ₘ (𝟙 A ⊗ₘ 𝟙 A')) ≫ braid (unitObj B) (A ⊗ A')) ⊗≫
        (s ⊗ₘ (𝟙 A ⊗ₘ 𝟙 A')) ◁ (hexRVar₁ (unitObj B) A A').hom ⊗≫
        (assocInvNat s (𝟙 A) (𝟙 A')).hom ▷
          ((braid (unitObj B) A ⊗ₘ 𝟙 A') ≫ assoc A (unitObj B) A' ≫ (𝟙 A ⊗ₘ braid (unitObj B) A') ≫
            assocInv A A' (unitObj B)) ⊗≫
        assocInv (unitObj B) A A' ◁ ((whiskerNatRight (braidNat s (𝟙 A)) (𝟙 A')).hom ▷
          (assoc A (unitObj B) A' ≫ (𝟙 A ⊗ₘ braid (unitObj B) A') ≫ assocInv A A' (unitObj B))) ⊗≫
        assocInv (unitObj B) A A' ◁ (braid (unitObj B) A ⊗ₘ 𝟙 A') ◁ ((assocNat (𝟙 A) s (𝟙 A')).hom ▷
          ((𝟙 A ⊗ₘ braid (unitObj B) A') ≫ assocInv A A' (unitObj B))) ⊗≫
        assocInv (unitObj B) A A' ◁ (braid (unitObj B) A ⊗ₘ 𝟙 A') ◁ assoc A (unitObj B) A' ◁
          ((whiskerNatLeft (𝟙 A) (braidNat s (𝟙 A'))).hom ▷ assocInv A A' (unitObj B)) ⊗≫
        assocInv (unitObj B) A A' ◁ (braid (unitObj B) A ⊗ₘ 𝟙 A') ◁ assoc A (unitObj B) A' ◁
          (𝟙 A ⊗ₘ braid (unitObj B) A') ◁ (assocInvNat (𝟙 A) (𝟙 A') s).hom ⊗≫
        (hexRVar₁ (unitObj B) A A').inv ▷ ((𝟙 A ⊗ₘ 𝟙 A') ⊗ₘ s) ⊗≫
        𝟙 (braid (unitObj B) (A ⊗ A') ≫ ((𝟙 A ⊗ₘ 𝟙 A') ⊗ₘ s)) := by
    have H := (hexRVar₁_isModif s (𝟙 A) (𝟙 A')).eq
    rw [(Iso.eq_comp_inv (whiskerRightIso (hexRVar₁ (unitObj B) A A') ((𝟙 A ⊗ₘ 𝟙 A') ⊗ₘ s))).mpr H.symm]
    simp only [compNat_hom, whiskerRightIso_inv]
    bicategory
  have hn₁ : (tensorIdRight s A A').hom ▷ braid (unitObj B) (A ⊗ A') ≫ (braidNat s (𝟙 (A ⊗ A'))).hom =
      (braidNat s (𝟙 A ⊗ₘ 𝟙 A')).hom ≫ braid (unitObj B) (A ⊗ A') ◁ (tensorIdLeft A A' s).hom :=
    braidNat_natural (𝟙 s) ((tensorFun B).mapId (A, A')).hom
  have hℓ₁ := bigSqBoxSwapOf_behind (A ⊗ A') s (braidUnitUSplitW A A')
  have hℓ₀ : (trComp₂₁ (braidUnitUIso A) A').hom ▷ (Cattrace.ScalarBox.scalarBox (X := A) s ⊗ₘ 𝟙 A') ≫
        (lunit A ⊗ₘ 𝟙 A') ◁ (tensorFun B).map₂ ((bigSqBoxSwap A s).hom ×ₘ 𝟙 (𝟙 A')) =
      (α_ _ _ _).hom ≫ (braid (unitObj B) A ⊗ₘ 𝟙 A') ◁ (boxOfRunitR A' A s).inv ≫ (α_ _ _ _).inv ≫
        (whiskerNatRight (braidNat s (𝟙 A)) (𝟙 A')).inv ▷ (runit A ⊗ₘ 𝟙 A') ≫ (α_ _ _ _).hom ≫
        ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 A') ◁ (trComp₂₁ (braidUnitUIso A) A').hom ≫ (boxOfLunitR A A' s).hom :=
    swapBehind_map (tensorRight A') (braidUnitUIso A) (bigSqBoxSwapOf A s (braidUnitUIso A)).hom (boxOfRunit A s)
      (braidNat s (𝟙 A)) (boxOfLunit A s) (bigSqBoxSwapOf_behind A s (braidUnitUIso A))
      (trComp₂₁ (braidUnitUIso A) A') (boxOfRunitR A' A s) (whiskerNatRight (braidNat s (𝟙 A)) (𝟙 A')) (boxOfLunitR A A' s)
      (by rw [tensorRight_mapComp_eq]; rfl)
      (by rw [tensorRight_mapComp_eq, tensorRight_mapComp_eq]; rfl)
      (by rw [whiskerNatRight_id_hom, tensorRight_mapComp_eq, tensorRight_mapComp_eq]; rfl)
      (by rw [tensorRight_mapComp_eq, tensorRight_mapComp_eq]; rfl)
  have hLTR : k6Tau A A' s ≫ (boxOfLunit (A ⊗ A') s).hom =
      (α_ _ _ _).hom ≫ assocInv (unitObj B) A A' ◁ (boxOfLunitR A A' s).hom ≫ (α_ _ _ _).inv ≫
        (assocInv (unitObj B) A A' ≫ (lunit A ⊗ₘ 𝟙 A')) ◁ (scalarBoxLTensorRight A A' s).hom ≫
        (leftTwoUnitorAssocInv A A').hom ▷ scalarBoxL (X := A ⊗ A') s := by
    rw [k6Tau_boxOfLunit]
    bicategory
  rw [bigSqBoxSwap_tensor_eq_split]
  exact crossB_applied _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl hu₁ hR hn₁ rfl hℓ₁ hℓ₀ hLTR

end TwoDualizableData

end Cattrace
