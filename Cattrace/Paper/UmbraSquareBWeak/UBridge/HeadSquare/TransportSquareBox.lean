import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame
import Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.TransportSquareAbstract
import Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.TransportSquareLetters
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct

/-!
# The box `N` under `U_{R'} ⊗ −`, in the letters of the mirror opening: the left tensorator identity of the transport square

Three definitions and two theorems, proved, no `sorry` (proved by SHEAF G3 hand CA for G4, 2026-12-02). They serve
`headTransportSquare` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.TransportSquare`). Raw events: no datum, no triangle
2-cell.

`R' = dR.dual`, `S' = dS.dual`, `c_S = dS.coev`, `e_S = dS.ev`, `T_S = dS.T`; `U_W` is the identity 1-cell, `a•` the adjoint inverse of the
associator (`assocInv`), `L` the left unitor (`lunit`), `R•` the inverse right unitor (`runitInv`). `tensorLeftComp X f g :
(U_X ⊗ f) ⊙ (U_X ⊗ g) ≅ U_X ⊗ (f ⊙ g)` is the tensorator of `U_X ⊗ −`, and `tensorLeftIso₁₁ X θ` is `U_X ⊗ θ` for a 2-isomorphism `θ`.

* `headTransportSquareBoxPass dS N :
  (a•_{S,S',S} ⊙ (e_S ⊗ U_S) ⊙ L_S) ⊙ N ≅ (U_S ⊗ (U_{S'} ⊗ N)) ⊙ a•_{S,S',R} ⊙ (e_S ⊗ U_R) ⊙ L_R` — the box `N` passing the sink half of the
  upper zigzag: past `L_S` by the inverse of `lunitNat N`, past `e_S ⊗ U_S` by the inverse of `blockInterchange dS.ev N`, past `a•_{S,S',S}`
  by the inverses of `tensorIdLeft S dS.dual N` and `assocInvNat (𝟙 S) (𝟙 dS.dual) N` — the cells inside `k9Mirror`, `k10Mirror`,
  `k11Mirror` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`), composed by `headTransportSquarePass`.
* `headTransportSquare_box dS N` — `nThroughSinkUpper dS N` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame`) equals
  `headTransportSquareEnter` of that pass and of the tensorator `tensorLeftComp S dS.coev (𝟙 dS.dual ⊗ₘ N)`, which merges `N` into the
  source `c_S`: the two chains hold the same cells in the same order, and differ by coherence isomorphisms only.
* `headTransportSquareSplit dR dS M N :
  U_{R'} ⊗ (M ⊙ T_S ⊙ N) ⟶ headMirrorFactors dR dS M N ⊙ (U_{R'} ⊗ a•_{S,S',R}) ⊙ (U_{R'} ⊗ (e_S ⊗ U_R)) ⊙ (U_{R'} ⊗ L_R)` — `k1Mirror dR dS M N`,
  then `k9Mirror dR N`, `k10Mirror dR dS N`, `k11Mirror dR dS N`, whiskered as in `headTransportChain dR dS M N`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut`) but without the braiding `b_{R',R}` behind them.
* `headTransportSquareSplitL dR dS M N` — the split of `U_{R'} ⊗ (M ⊙ zigUpperN dS N)` into its six letters by nested inverse tensorators
  (`tensorLeftComp` three times, `tensorLeftComp₃` once): `headBoxSplit dR dS M N` of
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame` with `U_{R'} ⊗ −` in the place of `− ⊗ U_{R'}`.
* **`headTransportSquare_letters dR dS M N`** — `headTransportSquareSplit dR dS M N` followed by `headMergeN dR dS M N` (whiskered by
  the three letters of the sink half) equals `U_{R'} ⊗ (M ◁ nThroughSinkUpper dS N)` followed by `headTransportSquareSplitL dR dS M N`.
  In words: splitting `U_{R'} ⊗ (M ⊙ T_S ⊙ N)` into seven letters, carrying the box through the sink half letter by letter and merging it
  into the source is the same as applying `U_{R'} ⊗ −` to the box 2-isomorphism `M ◁ nThroughSinkUpper dS N` and then splitting into
  letters.

The declaration docstrings below write k1°, k9°, k10°, k11° for the cells `k1Mirror`, `k9Mirror`, `k10Mirror`, `k11Mirror`, `ν` for
`nThroughSinkUpper dS N`, and "the L-side identity" for `headTransportSquare_letters`: the identity between the tensorators of
`U_{R'} ⊗ −`, the left side of the braiding.

**The class.** The five declarations are typed over and bind `SymmetricMonoidalBicategoryWeak`, the class of the cells of the mirror
opening named above. No braiding, no syllepsis and no unit cell of the braiding occurs in them.

**Proof.** `headTransportSquare_letters`: after `headTransportSquare_box`, the abstract pasting
`HeadTransportSquareAbstract.letters_abs` (`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.TransportSquareAbstract`) applied
to `headTransportSquare_outer` and to `headTransportSquare_passComp` twice
(`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.TransportSquareLetters`); its two sides are matched with the cells above by
unfolding `k1Mirror`, `k9Mirror`, `k10Mirror`, `k11Mirror`, `headMergeN`, `tensorLeftComp₃` and by coherence. The landed cells named:
`lunitNat`, `tensorIdLeft`, `assocInvNat`, `tensorLeftComp`, `tensorLeftComp₃` (`Cattrace.Bicategory.Monoidal.Struct`),
`blockInterchange` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`), `tensorLeftIso₁₁` (`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`).

**The consumer.** `headTransportSquare` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.TransportSquare`), where
`headTransportSquare_letters` closes the hypothesis `hC1` of `HeadTransportSquareAbstract.final_abs` and
`headTransportSquareSplitL` is the split of `headTransportSquare_datum`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R)

/-- The box `N` passing the sink half of the upper zigzag: past `L_S` (k9°), past `e_S ⊗ U_S` (k10°), past `a•_{S,S',S}` (k11°). -/
def headTransportSquareBoxPass :
    (assocInv S dS.dual S ≫ (dS.ev ⊗ₘ 𝟙 S) ≫ lunit S) ≫ N ≅
      (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R :=
  headTransportSquarePass (headTransportSquarePass (lunitNat N).symm (blockInterchange dS.ev N).symm)
    (whiskerLeftIso (assocInv S dS.dual S) (tensorIdLeft S dS.dual N).symm ≪≫ (assocInvNat (𝟙 S) (𝟙 dS.dual) N).symm)

/-- `nThroughSinkUpper dS N` is the box passing the sink half and merging with the source (coherence). -/
theorem headTransportSquare_box :
    nThroughSinkUpper dS N =
      headTransportSquareEnter (ρ := runitInv S) (headTransportSquareBoxPass dS N)
        (tensorLeftComp S dS.coev (𝟙 dS.dual ⊗ₘ N)) := by
  apply Iso.ext
  simp only [nThroughSinkUpper, headTransportSquareEnter, headTransportSquareBoxPass, headTransportSquarePass,
    bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The cells k1°, k9°, k10°, k11° of `headTransportChain`, without their whiskering by `b_{R',R}`: `U_{R'} ⊗ (M ⊙ T_S ⊙ N)` split into
its seven letters, then the box `N` carried through the sink half. -/
def headTransportSquareSplit :
    𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N)) ⟶
      headMirrorFactors dR dS M N ≫
        (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) :=
  (k1Mirror dR dS M N).hom ⊗≫
    ((𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫
        (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S))) ◁ (k9Mirror dR N).hom ⊗≫
    ((𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫
        (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)) ◁ (k10Mirror dR dS N).hom ▷ (𝟙 dR.dual ⊗ₘ lunit R) ⊗≫
    ((𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev))) ◁ (k11Mirror dR dS N).hom ▷
        ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) ⊗≫
    𝟙 (headMirrorFactors dR dS M N ≫
        (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R))

/-- The split of `U_{R'} ⊗ (M ⊙ zigUpperN)` into its six letters (the mirror of `headBoxSplit`): nested `tensorLeftComp`s. -/
def headTransportSquareSplitL :
    𝟙 dR.dual ⊗ₘ (M ≫ zigUpperN dS N) ⟶
      (𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ headSrc dS N)) ≫
        (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) :=
  (tensorLeftComp dR.dual M (zigUpperN dS N)).inv ≫
    (𝟙 dR.dual ⊗ₘ M) ◁
      ((tensorLeftComp dR.dual (runitInv S)
            ((𝟙 S ⊗ₘ headSrc dS N) ≫ assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R)).inv ≫
        (𝟙 dR.dual ⊗ₘ runitInv S) ◁
          ((tensorLeftComp dR.dual (𝟙 S ⊗ₘ headSrc dS N) (assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R)).inv ≫
            (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ headSrc dS N)) ◁
              (tensorLeftComp₃ dR.dual (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).inv))

/-- **THE L-SIDE IDENTITY**: `k1°`, the cells k9°, k10°, k11° and the tensorator `headMergeN` are `U_{R'} ⊗ (M ◁ ν)`
(`ν = nThroughSinkUpper dS N`) followed by the split of `U_{R'} ⊗ (M ⊙ zigUpperN)` into its letters. -/
theorem headTransportSquare_letters :
    headTransportSquareSplit dR dS M N ⊗≫
        (headMergeN dR dS M N).hom ▷
          ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) ⊗≫
        𝟙 ((𝟙 dR.dual ⊗ₘ M) ≫ ((𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ headSrc dS N))) ≫
          (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) =
      (tensorLeftIso₁₁ dR.dual (whiskerLeftIso M (nThroughSinkUpper dS N))).hom ≫ headTransportSquareSplitL dR dS M N ⊗≫
        𝟙 ((𝟙 dR.dual ⊗ₘ M) ≫ ((𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ headSrc dS N))) ≫
          (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) := by
  have hO := headTransportSquare_outer dR.dual M (ρ := runitInv S) (headTransportSquareBoxPass dS N)
    (tensorLeftComp S dS.coev (𝟙 dS.dual ⊗ₘ N))
  have hP1 := headTransportSquare_passComp dR.dual
    (headTransportSquarePass (lunitNat N).symm (blockInterchange dS.ev N).symm)
    (whiskerLeftIso (assocInv S dS.dual S) (tensorIdLeft S dS.dual N).symm ≪≫ (assocInvNat (𝟙 S) (𝟙 dS.dual) N).symm)
  have hP2 := headTransportSquare_passComp dR.dual (lunitNat N).symm (blockInterchange dS.ev N).symm
  have key := Cattrace.HeadTransportSquareAbstract.letters_abs _ _ _ _ _ _ _ _ _ _ _ _ _ hO hP1 hP2
  rw [headTransportSquare_box]
  simp only [tensorLeftIso₁₁] at key ⊢
  refine Eq.trans ?_ (key.symm.trans ?_)
  · simp only [headTransportSquareSplit, k1Mirror, k9Mirror, k10Mirror, k11Mirror, headMergeN, bicategoricalIsoComp,
      Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  · simp only [headTransportSquareSplitL, tensorLeftComp₃, Iso.trans_inv, whiskerLeftIso_inv]
    bicategory

end ShadowEventsUpper

end Cattrace
