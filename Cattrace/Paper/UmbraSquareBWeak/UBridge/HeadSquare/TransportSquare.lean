import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.TransportSquareAbstract
import Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.TransportSquareCarry
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.TransportSquareBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Struct

/-!
# The transport square of the head square: `headTransportSquare`

One definition and three theorems, proved, no `sorry` (proved by SHEAF G3 hand CA for G4, 2026-12-02). The main theorem:

`headTransportSquare (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R) : HeadTransportSquare dR dS M N`.

The proposition is that of its statement module, unchanged: `HeadTransportSquare dR dS M N`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut`), one of the block squares from which `kappaHeadLeftSide_of_blocks` of
that module assembles the left side of the head square and `kappaHeadSquarePrime_of_squares` the head square. Raw events: no
datum, no triangle 2-cell.

## In words

`R' = dR.dual`, `S' = dS.dual`, `e_S = dS.ev`, `T_S = dS.T`; `U_W` is the identity 1-cell, `b` the braiding, `a•` the adjoint inverse of
the associator (`assocInv`), `L` the left unitor (`lunit`), `R•` the inverse right unitor (`runitInv`). `braidNat (𝟙 R') f :
(U_{R'} ⊗ f) ⊙ b ≅ b ⊙ (f ⊗ U_{R'})` is the pseudonaturality square of the braiding at `(U_{R'}, f)`; its inverse carries the strand `R'`
BACK across `f`.

The square is an equation between two 2-isomorphisms from `b_{R',R} ⊙ ((M ⊙ T_S ⊙ N) ⊗ U_{R'})` to
`(U_{R'} ⊗ M) ⊙ ((U_{R'} ⊗ R•_S) ⊙ (U_{R'} ⊗ (U_S ⊗ c″))) ⊙ b_{R',S⊗(S'⊗R)} ⊙ headSinkUp dR dS`, where `c″ = headSrc dS N` is the source of
`S` with the box `N` read in.

* LEFT (`headTransportChain dR dS M N`, then `headMergeN dR dS M N`): `R'` is carried back across the whole box word (the inverse of
  `braidNat (𝟙 R') (M ⊙ T_S ⊙ N)`); `k1Mirror` splits `U_{R'} ⊗ (M ⊙ T_S ⊙ N)` into seven letters; `k9Mirror`, `k10Mirror`, `k11Mirror`
  carry the box `N` through the sink half `a•_{S,S',S} ⊙ (e_S ⊗ U_S) ⊙ L_S` of the zigzag; `k14Mirror` carries `R'` forward again across
  the sink half `a•_{S,S',R} ⊙ (e_S ⊗ U_R) ⊙ L_R`; `headMergeN` merges `N` into the source.
* RIGHT (`headInBox dR dS M N`, then `sourcePassBack dR.dual (headSrc dS N)`): under `− ⊗ U_{R'}` the box `N` is carried through the sink
  half and merged into the source (`nThroughSinkUpper dS N`) and the word is split into six letters (`headBoxSplit dR dS M N`); then
  `R'` is carried back across `M` and across the source half `R•_S ⊙ (U_S ⊗ c″)`.

In short: `R'` is carried past `M`, the source half and `N`, and not past the sink half.

The declarations:

* `headTransportSquareK14 dR dS` — the cell `k14Mirror dR dS` between its two words regrouped as (three letters) `⊙ b_{R',R}` and
  `b_{R',S⊗(S'⊗R)} ⊙ headSinkUp dR dS` (coherence isomorphisms on both sides, nothing else).
* `headTransportSquare_base dR dS` — the back-carry of `R'` across the sink half `a•_{S,S',R} ⊙ (e_S ⊗ U_R) ⊙ L_R`, followed by the split
  `tensorLeftComp₃` of its three letters under `U_{R'} ⊗ −`, is the split `tensorRightComp₃` under `− ⊗ U_{R'}` followed by the inverse of
  `headTransportSquareK14 dR dS`: the definition of `k14Mirror` read backwards.
* `headTransportSquare_datum dR dS M N` — the back-carry of `R'` across `M ⊙ zigUpperN dS N`, followed by the split
  `headTransportSquareSplitL dR dS M N` of `U_{R'} ⊗ (M ⊙ zigUpperN dS N)` into its six letters, is `headBoxSplit dR dS M N`, the
  back-carry across `M`, the cell of `sourcePassBack dR.dual (headSrc dS N)` and the inverse of `headTransportSquareK14 dR dS`.
* `headTransportSquare dR dS M N` — the square.

The declaration docstrings below write k1°, k9°, k10°, k11°, k14° for the cells `k1Mirror`, `k9Mirror`, `k10Mirror`, `k11Mirror`,
`k14Mirror`, and `β⁻¹` for the inverse of `braidNat (𝟙 R') (M ⊙ T_S ⊙ N)`; "(LA)" there is this transport square, and "(HEAD′)" the
head square `KappaHeadSquarePrime dR dS M N` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Reduction`), whose left side
(`KappaHeadLeftSide dR dS M N`, `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame`) the block squares assemble.

## The class

The four declarations are typed over and bind `SymmetricMonoidalBicategoryWeak`, the class of the statement module. The landed
facts the proof uses are stated over `BraidedMonoidalBicategoryStructWeak`; no syllepsis, no hexagon modification and no unit cell
of the braiding occurs in the square or in its proof.

## Proof

* The back-carry is natural in the 1-cell: along the box 2-isomorphism `M ◁ nThroughSinkUpper dS N` it is conjugated by
  `− ⊗ U_{R'}` and `U_{R'} ⊗ −` of it — `headTransportSquare_carryConj`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.TransportSquareCarry`), which is the landed `braidNat_id_conj_weak`
  (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a`) inverted.
* `headTransportSquare_datum`: `HeadTransportSquareAbstract.step_abs` three times — one letter in front each time — on
  `headTransportSquare_carry₂`, which is the landed `braidNat_id_comp_weak` (same module) inverted, starting from
  `headTransportSquare_base`; the cell of `sourcePassBack` is recognised by `headTransportSquare_carry₂'`.
* The identity of the left tensorators, `headTransportSquare_letters`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.TransportSquareBox`): `k1Mirror`, `k9Mirror`, `k10Mirror`, `k11Mirror` and
  `headMergeN` are `U_{R'} ⊗ (M ◁ nThroughSinkUpper dS N)` followed by the split into letters.
* The pasting `HeadTransportSquareAbstract.final_abs`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.TransportSquareAbstract`): the merge `headMergeN` passes `k14Mirror`, and
  `k14Mirror` cancels the back-carry across the sink half.

The cells of the square are those of `Cattrace.Bicategory.Monoidal.ShadowEvents.Upper` (`k1Mirror`, `k9Mirror`, `k10Mirror`,
`k11Mirror`, `k14Mirror`), `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame` (`headInBox`, `headBoxN`, `headBoxSplit`,
`nThroughSinkUpper`) and `Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells` (`sourcePassBack`), unfolded by name.

## The consumer

`kappaHeadLeftSide_of_blocks` and `kappaHeadSquarePrime_of_squares`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut`), which take the proposition as a hypothesis.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R)

/-- The cell k14° between the words regrouped as (three letters) ⊙ `b_{R',R}` and `b` ⊙ `headSinkUp`. -/
def headTransportSquareK14 :
    ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) ≫ braid dR.dual R ≅
      braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ headSinkUp dR dS :=
  Iso.refl _ ≪⊗≫ k14Mirror dR dS ≪⊗≫ Iso.refl _

/-- The carry datum of the sink half: its back-carry behind the split `tensorLeftComp₃` is the split `tensorRightComp₃` and the
inverse of k14° (the definition of `k14Mirror`). -/
theorem headTransportSquare_base :
    (braidNat (𝟙 dR.dual) (assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R)).inv ≫
        (tensorLeftComp₃ dR.dual (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).inv ▷ braid dR.dual R =
      braid dR.dual (S ⊗ (dS.dual ⊗ R)) ◁ (tensorRightComp₃ (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual).inv ≫
        (headTransportSquareK14 dR dS).inv := by
  have hk : (headTransportSquareK14 dR dS).inv =
      𝟙 (braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ headSinkUp dR dS) ⊗≫
        braid dR.dual (S ⊗ (dS.dual ⊗ R)) ◁
          (tensorRightComp₃ (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual).hom ⊗≫
        (braidNat (𝟙 dR.dual) (assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R)).inv ⊗≫
        (tensorLeftComp₃ dR.dual (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).inv ▷ braid dR.dual R ⊗≫
        𝟙 (((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) ≫
          braid dR.dual R) := by
    simp only [headTransportSquareK14, k14Mirror, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, Iso.symm_inv,
      whiskerLeftIso_inv, whiskerRightIso_inv]
    bicategory
  rw [hk]
  symm
  calc braid dR.dual (S ⊗ (dS.dual ⊗ R)) ◁ (tensorRightComp₃ (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual).inv ≫
        (𝟙 (braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ headSinkUp dR dS) ⊗≫
          braid dR.dual (S ⊗ (dS.dual ⊗ R)) ◁
            (tensorRightComp₃ (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual).hom ⊗≫
          (braidNat (𝟙 dR.dual) (assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R)).inv ⊗≫
          (tensorLeftComp₃ dR.dual (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).inv ▷ braid dR.dual R ⊗≫
          𝟙 (((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) ≫
            braid dR.dual R))
      = braid dR.dual (S ⊗ (dS.dual ⊗ R)) ◁
            ((tensorRightComp₃ (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual).inv ≫
              (tensorRightComp₃ (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual).hom) ⊗≫
          (braidNat (𝟙 dR.dual) (assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R)).inv ⊗≫
          (tensorLeftComp₃ dR.dual (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).inv ▷ braid dR.dual R ⊗≫
          𝟙 (((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) ≫
            braid dR.dual R) := by bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory

/-- **The carry datum of the normal form**: the back-carry of `R'` across `M ⊙ zigUpperN`, behind the split of
`U_{R'} ⊗ (M ⊙ zigUpperN)` into its letters, is the split `headBoxSplit` of the right side, the back-carry across `M`, the cell of
`sourcePassBack` and the inverse of k14°. -/
theorem headTransportSquare_datum :
    (braidNat (𝟙 dR.dual) (M ≫ zigUpperN dS N)).inv ≫
        (headTransportSquareSplitL dR dS M N ⊗≫
          𝟙 ((𝟙 dR.dual ⊗ₘ M) ≫ ((𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ headSrc dS N))) ≫
            (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R))) ▷
          braid dR.dual R =
      braid dR.dual R ◁
          ((headBoxSplit dR dS M N).hom ⊗≫ 𝟙 ((M ⊗ₘ 𝟙 dR.dual) ≫ headBoxSrc dR dS N ≫ headSinkUp dR dS)) ⊗≫
        (braidNat (𝟙 dR.dual) M).inv ▷ (headBoxSrc dR dS N ≫ headSinkUp dR dS) ⊗≫
        (𝟙 dR.dual ⊗ₘ M) ◁ (sourcePassBack dR.dual (A := S) (headSrc dS N)).hom ▷ headSinkUp dR dS ⊗≫
        ((𝟙 dR.dual ⊗ₘ M) ≫ ((𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ headSrc dS N)))) ◁
          (headTransportSquareK14 dR dS).inv ⊗≫
        𝟙 (((𝟙 dR.dual ⊗ₘ M) ≫ ((𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ headSrc dS N))) ≫
            (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) ≫
          braid dR.dual R) := by
  have h2 := Cattrace.HeadTransportSquareAbstract.step_abs
    (braidNat (𝟙 dR.dual) ((𝟙 S ⊗ₘ headSrc dS N) ≫ assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R))
    (braidNat (𝟙 dR.dual) (𝟙 S ⊗ₘ headSrc dS N))
    (braidNat (𝟙 dR.dual) (assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R))
    (tensorLeftComp dR.dual (𝟙 S ⊗ₘ headSrc dS N) (assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R))
    (tensorRightComp (𝟙 S ⊗ₘ headSrc dS N) (assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R) dR.dual)
    (tensorLeftComp₃ dR.dual (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).inv
    (tensorRightComp₃ (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual).inv
    (headTransportSquareK14 dR dS).inv
    (headTransportSquare_carry₂ dR.dual _ _) (headTransportSquare_base dR dS)
  have h1 := Cattrace.HeadTransportSquareAbstract.step_abs
    (braidNat (𝟙 dR.dual) (runitInv S ≫ (𝟙 S ⊗ₘ headSrc dS N) ≫ assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R))
    (braidNat (𝟙 dR.dual) (runitInv S))
    (braidNat (𝟙 dR.dual) ((𝟙 S ⊗ₘ headSrc dS N) ≫ assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R))
    (tensorLeftComp dR.dual (runitInv S) ((𝟙 S ⊗ₘ headSrc dS N) ≫ assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R))
    (tensorRightComp (runitInv S) ((𝟙 S ⊗ₘ headSrc dS N) ≫ assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R) dR.dual)
    _ _ _ (headTransportSquare_carry₂ dR.dual _ _) h2
  have h0 := Cattrace.HeadTransportSquareAbstract.step_abs
    (braidNat (𝟙 dR.dual) (M ≫ zigUpperN dS N)) (braidNat (𝟙 dR.dual) M) (braidNat (𝟙 dR.dual) (zigUpperN dS N))
    (tensorLeftComp dR.dual M (zigUpperN dS N)) (tensorRightComp M (zigUpperN dS N) dR.dual)
    _ _ _ (headTransportSquare_carry₂ dR.dual _ _) h1
  have hs : (sourcePassBack dR.dual (A := S) (headSrc dS N)).hom =
      𝟙 (braid dR.dual S ≫ (runitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ headSrc dS N) ⊗ₘ 𝟙 dR.dual)) ⊗≫
        (braidNat (𝟙 dR.dual) (runitInv S)).inv ▷ ((𝟙 S ⊗ₘ headSrc dS N) ⊗ₘ 𝟙 dR.dual) ⊗≫
        (𝟙 dR.dual ⊗ₘ runitInv S) ◁ (braidNat (𝟙 dR.dual) (𝟙 S ⊗ₘ headSrc dS N)).inv ⊗≫
        𝟙 (((𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ headSrc dS N))) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R))) := by
    simp only [sourcePassBack, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
    exact headTransportSquare_carry₂' dR.dual (runitInv S) (𝟙 S ⊗ₘ headSrc dS N)
  have h0' := congrArg
    (fun t : braid dR.dual R ≫ ((M ≫ zigUpperN dS N) ⊗ₘ 𝟙 dR.dual) ⟶
        ((𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ headSrc dS N)) ≫
          (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) ≫ braid dR.dual R =>
      t ⊗≫ 𝟙 (((𝟙 dR.dual ⊗ₘ M) ≫ ((𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ headSrc dS N))) ≫
          (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) ≫
        braid dR.dual R)) h0
  beta_reduce at h0'
  refine Eq.trans ?_ (h0'.trans ?_)
  · simp only [headTransportSquareSplitL]
    bicategory
  · rw [hs]
    simp only [headBoxSplit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    bicategory

/-- **(LA) THE TRANSPORT SQUARE** of the head square (HEAD′) (the proposition `HeadTransportSquare` of the statement module): `β⁻¹`, k1°,
k9°–k11°, k14° and the tensorator reading `N` into the source equal `headInBox` followed by the back-carry of `R'` across the
creation. -/
theorem headTransportSquare : HeadTransportSquare dR dS M N := by
  have key := Cattrace.HeadTransportSquareAbstract.final_abs
    (braidNat (𝟙 dR.dual) (M ≫ (dS.T ≫ N))) (braidNat (𝟙 dR.dual) (M ≫ zigUpperN dS N)) (braidNat (𝟙 dR.dual) M)
    (tensorLeftIso₁₁ dR.dual (whiskerLeftIso M (nThroughSinkUpper dS N)))
    (trWhisk (whiskerLeftIso M (nThroughSinkUpper dS N)) dR.dual)
    (headTransportSquareSplitL dR dS M N ⊗≫
      𝟙 ((𝟙 dR.dual ⊗ₘ M) ≫ ((𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ headSrc dS N))) ≫
        (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)))
    ((headBoxSplit dR dS M N).hom ⊗≫ 𝟙 ((M ⊗ₘ 𝟙 dR.dual) ≫ headBoxSrc dR dS N ≫ headSinkUp dR dS))
    (sourcePassBack dR.dual (A := S) (headSrc dS N)).hom
    (headTransportSquareK14 dR dS)
    (headTransportSquareSplit dR dS M N) (headMergeN dR dS M N).hom (headBoxN dR dS M N).hom
    (headTransportSquare_carryConj dR.dual (whiskerLeftIso M (nThroughSinkUpper dS N)))
    (by refine Eq.trans ?_ ((headTransportSquare_datum dR dS M N).trans ?_) <;> bicategory)
    (by refine Eq.trans ?_ ((headTransportSquare_letters dR dS M N).trans ?_) <;> bicategory)
    (by
      simp only [headBoxN, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom]
      bicategory)
  unfold HeadTransportSquare
  apply Iso.ext
  simp only [headTransportChain, headInBox, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  refine Eq.trans ?_ (key.trans ?_)
  · simp only [headTransportSquareSplit, headTransportSquareK14, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom]
    bicategory
  · bicategory

end ShadowEventsUpper

end Cattrace
