import Cattrace.Paper.UmbraSquareBWeak.ScalarBoxSquareTrade
import Cattrace.Paper.UmbraSquareBWeak.RightPullbackOfSquares
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ScalarBoxNatural
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatKit
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ZigScalarBoxSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# `ScBoxSinkTarget dR dS s M N` reduced to `ZigScalarBoxSink dR.coev dR.ev s`

One theorem and one formal lemma, proved, no `sorry` (proved by SHEAF G4 hand RF2, 2026-12-02):

`TwoDualizableData.scBoxSinkTarget_of_zigScalarBoxSink : ZigScalarBoxSink dR.coev dR.ev s → ScBoxSinkTarget dR dS s M N`

for `dR : ShadowEvents R`, `dS : ShadowEvents S` (each a source `coev` and a sink `ev` at a 0-cell with a dual), a scalar
`s : I ⟶ I` and 1-cells `M : R ⟶ S`, `N : S ⟶ R`. Both propositions are those of their statement modules, unchanged.

## In words

`[s]` is the right scalar box (`Cattrace.ScalarBox.scalarBox`), `Z_R = dR.T` the lower zigzag of `dR`, and the lower word of `dS` at a box
`X : S ⟶ S` is `dS.coev ⊙ ((X ⊗ U) ⊙ (b ⊙ dS.ev))` (`Cattrace.ScalarBox.shLo`; all in `Cattrace.Bicategory.Monoidal.ScalarBox`).

* `ScBoxSinkTarget dR dS s M N` (`Cattrace.Paper.UmbraSquareBWeak.ScalarBoxSquareTrade`) compares two ways of carrying the
  scalar out of the word of `dS` whose box is `N ⊙ (Z(dR.coev, (U ⊗ [s]) ⊙ dR.ev) ⊙ M)`: the box is taken out of the sink of the
  inner zigzag to its front (`Cattrace.ZigzagBraided.passLoSnk`, inverted) and then carried out of the word from between `N` and `Z_R ⊙ M`
  (`Cattrace.ScalarBox.scBox`); or the sink 2-cell `bigSqSinkScalar dR.ev s : (U ⊗ [s]) ⊙ dR.ev ≅ dR.ev ⊙ s` acts in the sink of the inner zigzag
  (`ShadowEvents.shSinkMapTgt`) and the scalar tail of that sink is carried out of the word (`Cattrace.ScalarBox.sc`).
* `ZigScalarBoxSink c e s` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ZigScalarBoxSink`) is the same comparison for the
  zigzag alone, without a word: the box out of the sink and through the zigzag is the sink 2-cell followed by `Cattrace.ScalarBox.zigScalar`.
  The declaration docstrings call it (F2).

## The proof

* `bigSq_sc_hom_tailBox` (`Cattrace.Paper.UmbraSquareBWeak.RightPullbackOfSquares`): `Cattrace.ScalarBox.sc` is "the scalar tail read as a box at
  the end of the word's box, then `Cattrace.ScalarBox.scBoxEnd`";
* `Cattrace.ScalarBox.scBox` by its definition: the centrality `Cattrace.ScalarBox.scalarBoxNat (Z_R ⊙ M) s` in the box slot, then `Cattrace.ScalarBox.scBoxEnd`;
* `Cattrace.ScalarBox.scalarBoxNat_comp dR.T M s` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatKit`): the centrality at
  `Z_R ⊙ M` is the pasting of the centrality cells at `Z_R` and at `M`;
* the formal lemma `scBoxSinkTarget_box_abs` (any bicategory): the identity of the two 2-cells of the box slot, by coherence and the
  hypothesis once;
* the box-slot map of the word respects composition, `Cattrace.ScalarBox.shLoMap_comp`, with `Cattrace.ScalarBox.shLoMapIso_hom`
  (`Cattrace.Bicategory.Monoidal.ScalarBoxNatural`) and `ShadowEvents.shMapIso_hom`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd`); `ShadowEvents.shSinkMapTgt`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare`) is the box-slot map of
  `Cattrace.ZigzagBraided.zbLoMapSnk` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`) by definition.

## The class

The theorem binds `SymmetricMonoidalBicategoryWeak`, the class over which both propositions are typed (the word of `dS` holds
the braiding 1-cell); the formal lemma holds in any bicategory. No syllepsis occurs.

## The consumer

`TwoDualizableData.scBoxSinkTarget` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSinkTargetClosed`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-- The box identity of `ScBoxSinkTarget` (any bicategory): with the centrality at `T ⊙ M` the pasting of the centrality cells at `T`
and at `M` (`hF1`) and `p ≫ S_T = k ≫ z` (`hF2`), "the box out of the sink (`p`), re-bracket, the centrality at `T ⊙ M`" is
"`k` in the sink, the tail as a box (`z`), the centrality at `M`". Coherence. -/
theorem scBoxSinkTarget_box_abs {B' : Type u} [Bicategory.{w, v} B'] {a b : B'} (N : a ⟶ b) (M : b ⟶ a)
    {Zp Zk T sbR : b ⟶ b} {sbS : a ⟶ a}
    {p : Zp ⟶ sbR ≫ T} {S_T : sbR ≫ T ⟶ T ≫ sbR} {S_M : sbR ≫ M ⟶ M ≫ sbS}
    {S_TM : sbR ≫ (T ≫ M) ⟶ (T ≫ M) ≫ sbS} {k : Zp ⟶ Zk} {z : Zk ⟶ T ≫ sbR}
    (hF1 : S_TM = (α_ sbR T M).inv ≫ S_T ▷ M ≫ (α_ T sbR M).hom ≫ T ◁ S_M ≫ (α_ T M sbS).inv)
    (hF2 : p ≫ S_T = k ≫ z) :
    (N ◁ (p ▷ M ≫ (α_ sbR T M).hom) ≫ (α_ N sbR (T ≫ M)).inv) ≫ (α_ N sbR (T ≫ M)).hom ≫
        (N ◁ S_TM ≫ (α_ N (T ≫ M) sbS).inv) =
      N ◁ (k ▷ M) ≫ N ◁ (z ▷ M ≫ (α_ T sbR M).hom ≫ T ◁ S_M) ≫
        (N ◁ (α_ T M sbS).inv ≫ (α_ N (T ≫ M) sbS).inv) := by
  subst hF1
  calc _ = N ◁ ((p ≫ S_T) ▷ M) ⊗≫ N ◁ (T ◁ S_M) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hF2]; bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- **`ScBoxSinkTarget` reduced to `ZigScalarBoxSink`**: `ScBoxSinkTarget dR dS s M N` from `ZigScalarBoxSink dR.coev dR.ev s`. Steps:
`bigSq_sc_hom_tailBox`, the definition of `Cattrace.ScalarBox.scBox`, `Cattrace.ScalarBox.scalarBoxNat_comp`, `scBoxSinkTarget_box_abs`, `Cattrace.ScalarBox.shLoMap_comp`.
-/
theorem scBoxSinkTarget_of_zigScalarBoxSink (h : ZigScalarBoxSink dR.coev dR.ev s) :
    ScBoxSinkTarget dR dS s M N := by
  have hsc := bigSq_sc_hom_tailBox dS.coev dS.ev dR.coev dR.ev s N M
  unfold ZigScalarBoxSink at h
  have hbox := scBoxSinkTarget_box_abs N M (Cattrace.ScalarBox.scalarBoxNat_comp dR.T M s) h
  have hE := congrArg
    (fun t => Cattrace.ScalarBox.shLoMap dS.coev dS.ev t ≫ (Cattrace.ScalarBox.scBoxEnd dS.coev dS.ev s (N ≫ (dR.T ≫ M))).hom) hbox
  have hsm : ∀ {X Y : S ⟶ S} (ξ : X ⟶ Y), dS.shMap ξ = Cattrace.ScalarBox.shLoMap dS.coev dS.ev ξ := fun _ => rfl
  have hst : ShadowEvents.shSinkMapTgt (bigSqEvBoxSink dR s) dS (bigSqSinkScalar dR.ev s).hom M N =
      Cattrace.ScalarBox.shLoMap dS.coev dS.ev (N ◁ (Cattrace.ZigzagBraided.zbLoMapSnk dR.coev (bigSqSinkScalar dR.ev s).hom ▷ M)) := rfl
  unfold ScBoxSinkTarget
  rw [hsc, hst]
  simp only [Cattrace.ScalarBox.scBox, Cattrace.ScalarBox.shLoMapIso_hom, ShadowEvents.shMapIso_hom, hsm, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Cattrace.ScalarBox.shLoMap_comp, Category.assoc] at hE ⊢
  exact hE

end TwoDualizableData

end Cattrace
