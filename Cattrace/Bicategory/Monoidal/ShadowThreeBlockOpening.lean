import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket

/-!
# The partial openings `ω^{top}`, `ω^{bot}` of the three-block necklace (lower side)

DAG node `def_shadow_three_block_necklace_lower`, paragraph PARTIAL OPENINGS: `ω^{top}_1 : Ψ^{top}_1 ⇒ Φ_3^{[1]}`
opens the pair `S` inside the top block `(M ⊙ (T_S ⊙ N)) ⊗ 1_R` of the two-block necklace
`Ψ^{top}_1 = Φ_{R,P}(M ⊙ T_S ⊙ N, Q)`, the new block taking the middle place; `ω^{bot}_1 : Ψ^{bot}_1 ⇒ Φ_3^{[1]}`
opens the pair `P` inside the bottom block `(N ⊙ (T_P ⊙ Q)) ⊗ 1_S` of `Ψ^{bot}_1 = Φ_{R,S}(M, N ⊙ T_P ⊙ Q)`, the
new block taking the bottom place. Each is a composite of the invertible constraint cells of
`Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells` (the node's (w1)-(w5)), glued by `≪⊗≫`:

* `omegaTopOpen` ((w1)-(w3) and the tensorators distributing the passive bottom block): the top block
  `C'_R ⊙ ((M ⊙ T_S ⊙ N) ⊗ 1)` is isolated inside `C'_P ⊗ (−)`, opened by `innerOpen dR dS M N`, and the result
  distributed into the word, `C'_S` joining `C'_P ⊗ C'_R` and `L•_I` giving `L•_I ⊙ (U_I ⊗ L•_I)`.
* `omegaTopClose` ((w4), (w5)): the closing word `f = blockClose dS P` crosses the cyclic shift
  (`strandShiftSecond`, landing on `P^{(3)} = cyclicShiftThree`) and is closed at the evaluations
  (`closeOpen dP dS`), `E'_S` joining `E'_R ⊗ E'_P` and `L_I` giving `(U_I ⊗ L_I) ⊙ L_I`.
* `omegaTop := omegaTopOpen ≪≫ omegaTopClose`.
* `omegaBotOpen` ((w1)-(w3) with the passive top block distributed): the bottom block `C'_S ⊙ ((N ⊙ T_P ⊙ Q) ⊗ 1_S)`
  is isolated inside `(−) ⊗ C'_R`, opened by `innerOpen dS dP N Q`, and the result distributed, `C'_P` joining
  `C'_S ⊗ C'_R` on the left and `L•_I` giving `L•_I ⊙ (L•_I ⊗ U_I)`.
* `omegaBotClose` ((w4), through `omegaBotTail`): the closing word `f' = blockClose dP R` crosses the cyclic shift
  in its first slot (`strandShiftFirst`, giving `cyclicShift ((R ⊗ P') ⊗ P) R' S S'`), is closed at the
  evaluations (`closeOpen dR dP`), and the evaluations are regrouped (`evalTail`).
* `omegaBotRebracketFront`, `omegaBotRebracketBack` ((w5)): the associator words of that route identified
  with those of `P^{(3)} = cyclicShiftThree` (`lunitInvUnitSplit`, the naturality of `a•` at the coevaluations
  and the boxes, `rebracketPre`, `braidNat` at the rebracketing of the five strands under the braiding,
  `rebracketPostA`, `rebracketPostB` of `Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket`).
* `omegaBot := omegaBotOpen ≪≫ omegaBotClose ≪≫ omegaBotRebracketFront ≪≫ omegaBotRebracketBack`.

The fixed choices (the node's "a fixed choice" in (w5)) are those of the cells module, of `cyclicShiftThree`
and of the rebracketing module; `P^{(3)}` is aligned with the top block, so `ω^{top}` needs no associator-level
cell beyond `strandShiftSecond` and the whole of (w5) falls on `ω^{bot}`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The second part of `omegaTopOpen`: with `C'_P ⊗ (C'_S ⊗ C'_R)` in place, the rest of the opened top block
`U_{P⊗P'} ⊗ (boxes ⊙ a• ⊙ (f ⊗ 1))` is split into three factors (`tensorLeftComp⁻¹`) and the passive block
`(Q ⊗ 1_P) ⊗ U` moved back past `f ⊗ 1` and `a•` (`blockInterchange`) to merge with the boxes
(`unitBlockMerge`), giving the three-block boxes `(Q ⊗ 1_P) ⊗ ((N ⊗ 1_S) ⊗ (M ⊗ 1_R))`. -/
def omegaTopOpenRest :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
        (𝟙 (P ⊗ dP.dual) ⊗ₘ
          (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫
            (blockClose dS P ⊗ₘ 𝟙 dR.dual))) ≫
        ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
        cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) ≅
      lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
        ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫
        cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
      (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))
        (whiskerRightIso
          (tensorLeftComp (P ⊗ dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
            (assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual))).symm
          (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
            cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
      (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))
        (whiskerLeftIso (𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))
          (whiskerRightIso
            (tensorLeftComp (P ⊗ dP.dual) (assocInv (P ⊗ dS.dual) S dR.dual)
              (blockClose dS P ⊗ₘ 𝟙 dR.dual)).symm
            (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
              cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
      (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))
        (whiskerLeftIso (𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))
          (whiskerLeftIso (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
            (whiskerRightIso
              (blockInterchange (Q ⊗ₘ 𝟙 dP.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual))
              (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
      (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))
        (whiskerLeftIso (𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))
          (whiskerRightIso
            (blockInterchange (Q ⊗ₘ 𝟙 dP.dual) (assocInv (P ⊗ dS.dual) S dR.dual))
            ((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫
              cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
      (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))
        (whiskerRightIso
          (unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))
          ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
            (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫
            cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))))) ≪⊗≫
    Iso.refl _

/-- The first half of `ω^{top}_1`: `Ψ^{top}_1 ≅ L•_I ⊙ (U_I ⊗ L•_I) ⊙ (C'_P ⊗ (C'_S ⊗ C'_R)) ⊙ ((Q ⊗ 1_P) ⊗ ((N ⊗ 1_S) ⊗
(M ⊗ 1_R))) ⊙ (U_{R⊗P'} ⊗ a•_{P⊗S',S,R'}) ⊙ (U_{R⊗P'} ⊗ (f ⊗ 1_R)) ⊙ P_{R,P} ⊙ (E'_R ⊗ E'_P) ⊙ L_I`, `f = blockClose dS P`:
`unitBlockMerge⁻¹` and `compTensorLeftId` isolate `C'_R ⊙ (box ⊗ 1)` inside `C'_P ⊗ (−)`, `innerOpen dR dS M N`
opens it, `tensorIdCompLeft⁻¹`, `compTensorLeftId⁻¹`, `tensorLeftComp⁻¹` distribute the opened word, and
`blockInterchange`, `unitBlockMerge` put the passive block `Q ⊗ 1_P` back beside the two others. -/
def omegaTopOpen :
    passengerTop dR dS dP M N Q ≅
      lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
        ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫
        cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    -- the passive block `Q ⊗ 1_P` moved after the top block
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dR.coev)
      (whiskerRightIso
        (unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)).symm
        (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))) ≪⊗≫
    -- `C'_R ⊙ (box ⊗ 1)` isolated inside `C'_P ⊗ (−)`
    whiskerLeftIso (lunitInv (unitObj B))
      (whiskerRightIso (compTensorLeftId dP.coev dR.coev ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual))
        (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
          cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ≪⊗≫
    -- (w1)-(w3): the inner opening
    whiskerLeftIso (lunitInv (unitObj B))
      (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl dP.coev) (innerOpen dR dS M N)))
        (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
          cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ≪⊗≫
    -- the opened word distributed: `L•_I` out
    whiskerLeftIso (lunitInv (unitObj B))
      (whiskerRightIso
        (tensorIdCompLeft dP.coev (lunitInv (unitObj B))
          ((dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
            assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual))).symm
        (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
          cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ≪⊗≫
    -- `C'_S ⊗ C'_R` out
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
      (whiskerRightIso
        (compTensorLeftId dP.coev (dS.coev ⊗ₘ dR.coev)
          (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
            assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual))).symm
        (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
          cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))) ≪⊗≫
    omegaTopOpenRest dR dS dP M N Q

/-- The tail of `ω^{top}_1` ((w4), (w5)): `(U_{R⊗P'} ⊗ (f ⊗ 1_R)) ⊙ P_{R,P} ⊙ (E'_R ⊗ E'_P) ⊙ L_I ≅ P_{R,Y}^{(P')} ⊙
(U_{R'⊗R} ⊗ rebr) ⊙ (E'_R ⊗ (E'_P ⊗ E'_S)) ⊙ (U_I ⊗ L_I) ⊙ L_I` with `Y = (P ⊗ S') ⊗ S`, `f = blockClose dS P`,
`rebr = a•_{P',P⊗S',S} ⊙ (a•_{P',P,S'} ⊗ U_S) ⊙ a_{P'⊗P,S',S}`: `f` crosses the cyclic shift (`strandShiftSecond`),
is isolated inside `E'_R ⊗ (−)` (`tensorIdCompLeft`) and closed there (`closeOpen dP dS`), and the result is
distributed (`tensorIdCompLeft⁻¹`, `compTensorLeftId⁻¹`, `tensorLeftComp₃`). -/
def omegaTopTail :
    (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫
        (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) ≅
      cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ≫
        (𝟙 (dR.dual ⊗ R) ⊗ₘ
          (assocInv dP.dual (P ⊗ dS.dual) S ≫ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫
            assoc (dP.dual ⊗ P) dS.dual S)) ≫
        (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (strandShiftSecond R dR.dual P dP.dual ((P ⊗ dS.dual) ⊗ S) (blockClose dS P))
      ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≪⊗≫
    whiskerLeftIso (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual)
      (whiskerRightIso (tensorIdCompLeft dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev)
        (lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual)
      (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl dR.ev) (closeOpen dP dS)))
        (lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual)
      (whiskerRightIso
        (tensorIdCompLeft dR.ev (assocInv dP.dual (P ⊗ dS.dual) S)
          ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫
            (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).symm
        (lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual)
      (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)
        (whiskerRightIso
          (tensorIdCompLeft dR.ev (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)
            (assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).symm
          (lunit (unitObj B)))) ≪⊗≫
    whiskerLeftIso (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual)
      (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)
        (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))
          (whiskerRightIso
            (tensorIdCompLeft dR.ev (assoc (dP.dual ⊗ P) dS.dual S)
              ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).symm
            (lunit (unitObj B))))) ≪⊗≫
    whiskerLeftIso (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual)
      (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)
        (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))
          (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)
            (whiskerRightIso (compTensorLeftId dR.ev (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B))).symm
              (lunit (unitObj B)))))) ≪⊗≫
    whiskerLeftIso (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual)
      (whiskerRightIso
        (tensorLeftComp₃ (dR.dual ⊗ R) (assocInv dP.dual (P ⊗ dS.dual) S)
          (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S))
        ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ≪⊗≫
    Iso.refl _

/-- The second half of `ω^{top}_1`: `omegaTopTail` whiskered into the word after the three-block boxes and
`U_{R⊗P'} ⊗ a•_{P⊗S',S,R'}`; the result is `Φ_3^{[1]}` with `P^{(3)}_{[1]} = cyclicShiftThree` unfolded. -/
def omegaTopClose :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
        ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫
        cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) ≅
      necklaceThree dR dS dP M N Q :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
    (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))
      (whiskerLeftIso ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))
        (whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
          (omegaTopTail dR dS dP))))) ≪⊗≫
    Iso.refl _

/-- The partial opening `ω^{top}_1 : Ψ^{top}_1 ≅ Φ_3^{[1]}` (the node's PARTIAL OPENINGS): the pair `S` inside the
top block of `Ψ^{top}_1 = Φ_{R,P}(M ⊙ (T_S ⊙ N), Q)` is opened by the cells (w1)-(w5), `omegaTopOpen` then
`omegaTopClose`. `ω^{top}_2 = omegaTop dS dP dR N Q M`, `ω^{top}_3 = omegaTop dP dR dS Q M N`. -/
def omegaTop : passengerTop dR dS dP M N Q ≅ necklaceThree dR dS dP M N Q :=
  omegaTopOpen dR dS dP M N Q ≪≫ omegaTopClose dR dS dP M N Q

/-! ### `ω^{bot}` -/

/-- The evaluations of the bottom route regrouped: `((E'_R ⊗ E'_P) ⊗ E'_S) ⊙ (L_I ⊗ U_I) ⊙ L_I ≅ a_{R'⊗R,P'⊗P,S'⊗S} ⊙
(E'_R ⊗ (E'_P ⊗ E'_S)) ⊙ (U_I ⊗ L_I) ⊙ L_I` (`lunitUnitMerge`, the naturality of `a` at `(E'_R, E'_P, E'_S)`). -/
def evalTail :
    ((dR.ev ⊗ₘ dP.ev) ⊗ₘ dS.ev) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B) ≅
      assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫
        (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B) :=
  whiskerLeftIso ((dR.ev ⊗ₘ dP.ev) ⊗ₘ dS.ev) lunitUnitMerge ≪⊗≫
    whiskerRightIso (assocNat dR.ev dP.ev dS.ev) ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- The second part of `omegaBotOpen`: the passive top block `U_{R⊗S'} ⊗ (M ⊗ 1_R)` moved back past `f' ⊗ U_{S'}` and
`a•` (`blockInterchange⁻¹`) to merge with the boxes of the opened bottom block (`blockUnitMerge`), giving
`((Q ⊗ 1_P) ⊗ (N ⊗ 1_S)) ⊗ (M ⊗ 1_R)`. -/
def omegaBotOpenRest :
    lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
        (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫
        (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫
        ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫
        (𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
        cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) ≅
      lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
        (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
        (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
      (whiskerLeftIso ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev)
        (whiskerLeftIso (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (R ⊗ dR.dual))
          (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (R ⊗ dR.dual))
            (whiskerRightIso
              (blockInterchange (blockClose dP R ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).symm
              (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
      (whiskerLeftIso ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev)
        (whiskerLeftIso (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (R ⊗ dR.dual))
          (whiskerRightIso
            (blockInterchange (assocInv (R ⊗ dP.dual) P dS.dual) (M ⊗ₘ 𝟙 dR.dual)).symm
            (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
              cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
      (whiskerLeftIso ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev)
        (whiskerRightIso
          (blockUnitMerge ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (M ⊗ₘ 𝟙 dR.dual))
          ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
            ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
            cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) ≪⊗≫
    Iso.refl _

/-- The first half of `ω^{bot}_1`: `Ψ^{bot}_1 ≅ L•_I ⊙ (L•_I ⊗ U_I) ⊙ ((C'_P ⊗ C'_S) ⊗ C'_R) ⊙ (((Q ⊗ 1_P) ⊗ (N ⊗ 1_S)) ⊗
(M ⊗ 1_R)) ⊙ (a•_{R⊗P',P,S'} ⊗ U_{S⊗R'}) ⊙ ((f' ⊗ 1_S) ⊗ U_{S⊗R'}) ⊙ P_{R,S} ⊙ (E'_R ⊗ E'_S) ⊙ L_I`, `f' = blockClose dP R`:
`blockUnitMerge⁻¹` and `compTensorRightId` isolate `C'_S ⊙ (box' ⊗ 1_S)` inside `(−) ⊗ C'_R`, `innerOpen dS dP N Q`
opens it, `tensorIdCompRight⁻¹`, `compTensorRightId⁻¹`, `tensorRightComp⁻¹` distribute the opened word, and
`omegaBotOpenRest` puts the passive top block `M ⊗ 1_R` back beside the two others. -/
def omegaBotOpen :
    passengerBot dR dS dP M N Q ≅
      lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
        (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
        (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    -- the passive top block `M ⊗ 1_R` moved after the bottom block
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerRightIso
        (blockUnitMerge ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).symm
        (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ≪⊗≫
    -- `C'_S ⊙ (box' ⊗ 1_S)` isolated inside `(−) ⊗ C'_R`
    whiskerLeftIso (lunitInv (unitObj B))
      (whiskerRightIso (compTensorRightId dR.coev dS.coev ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual))
        ((𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
          cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≪⊗≫
    -- (w1)-(w3): the inner opening
    whiskerLeftIso (lunitInv (unitObj B))
      (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (innerOpen dS dP N Q) (Iso.refl dR.coev)))
        ((𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
          cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≪⊗≫
    -- the opened word distributed: `L•_I` out
    whiskerLeftIso (lunitInv (unitObj B))
      (whiskerRightIso
        (tensorIdCompRight dR.coev (lunitInv (unitObj B))
          ((dP.coev ⊗ₘ dS.coev) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫
            assocInv (R ⊗ dP.dual) P dS.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dS.dual))).symm
        ((𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
          cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≪⊗≫
    -- `C'_P ⊗ C'_S` out
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
      (whiskerRightIso
        (compTensorRightId dR.coev (dP.coev ⊗ₘ dS.coev)
          (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫
            assocInv (R ⊗ dP.dual) P dS.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dS.dual))).symm
        ((𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
          cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ≪⊗≫
    -- the boxes, `a•`, `f' ⊗ 1_S` as separate factors
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
      (whiskerLeftIso ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev)
        (whiskerRightIso
          ((tensorRightComp ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))
              (assocInv (R ⊗ dP.dual) P dS.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dS.dual)) (R ⊗ dR.dual)).symm ≪≫
            whiskerLeftIso (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (R ⊗ dR.dual))
              (tensorRightComp (assocInv (R ⊗ dP.dual) P dS.dual) (blockClose dP R ⊗ₘ 𝟙 dS.dual)
                (R ⊗ dR.dual)).symm)
          ((𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
            cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) ≪⊗≫
    omegaBotOpenRest dR dS dP M N Q

/-- The tail of `ω^{bot}_1` ((w4)): `((f' ⊗ 1_S) ⊗ U_{S⊗R'}) ⊙ P_{R,S} ⊙ (E'_R ⊗ E'_S) ⊙ L_I ≅ P_{Y',S}^{(R')} ⊙ (φ ⊗ U_{S'⊗S}) ⊙
a_{R'⊗R,P'⊗P,S'⊗S} ⊙ (E'_R ⊗ (E'_P ⊗ E'_S)) ⊙ (U_I ⊗ L_I) ⊙ L_I` with `Y' = (R ⊗ P') ⊗ P`, `f' = blockClose dP R`,
`φ = a•_{R',R⊗P',P} ⊙ (a•_{R',R,P'} ⊗ U_P) ⊙ a_{R'⊗R,P',P}`: `f'` crosses the cyclic shift (`strandShiftFirst`), is
isolated inside `(−) ⊗ E'_S` (`tensorIdCompRight`) and closed there (`closeOpen dR dP`), the result is distributed
(`tensorIdCompRight⁻¹`, `compTensorRightId⁻¹`, `tensorRightComp₃`) and the evaluations regrouped (`evalTail`). -/
def omegaBotTail :
    ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫
        (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) ≅
      cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ≫
        ((assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫
            assoc (dR.dual ⊗ R) dP.dual P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
        assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫
        (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (strandShiftFirst R dR.dual S dS.dual ((R ⊗ dP.dual) ⊗ P) (blockClose dP R))
      ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≪⊗≫
    whiskerLeftIso (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual)
      (whiskerRightIso (tensorIdCompRight dS.ev (𝟙 dR.dual ⊗ₘ blockClose dP R) dR.ev)
        (lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual)
      (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (closeOpen dR dP) (Iso.refl dS.ev)))
        (lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual)
      (whiskerRightIso
        ((tensorIdCompRight dS.ev (assocInv dR.dual (R ⊗ dP.dual) P)
            ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫
              (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).symm ≪≫
          whiskerLeftIso (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S))
            ((tensorIdCompRight dS.ev (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P)
                (assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).symm ≪≫
              whiskerLeftIso ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dS.dual ⊗ S))
                ((tensorIdCompRight dS.ev (assoc (dR.dual ⊗ R) dP.dual P)
                    ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).symm ≪≫
                  whiskerLeftIso (assoc (dR.dual ⊗ R) dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S))
                    (compTensorRightId dS.ev (dR.ev ⊗ₘ dP.ev) (lunit (unitObj B))).symm)))
        (lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual)
      (whiskerRightIso
        (tensorRightComp₃ (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P)
          (assoc (dR.dual ⊗ R) dP.dual P) (dS.dual ⊗ S))
        (((dR.ev ⊗ₘ dP.ev) ⊗ₘ dS.ev) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual)
      (whiskerLeftIso
        ((assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫
            assoc (dR.dual ⊗ R) dP.dual P) ⊗ₘ 𝟙 (dS.dual ⊗ S))
        (evalTail dR dS dP)) ≪⊗≫
    Iso.refl _

/-- The common suffix of the words of `ω^{bot}_1` after the braiding: `(φ ⊗ U_{S'⊗S}) ⊙ a_{R'⊗R,P'⊗P,S'⊗S} ⊙
(E'_R ⊗ (E'_P ⊗ E'_S)) ⊙ (U_I ⊗ L_I) ⊙ L_I`, `φ` the associators of `closeOpen dR dP`. -/
abbrev omegaBotSuffix : (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) ⊗ (dS.dual ⊗ S) ⟶ unitObj B :=
  ((assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫
      assoc (dR.dual ⊗ R) dP.dual P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
    assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫
    (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)

/-- (w5) for `ω^{bot}_1`, before the braiding: the word of the bottom route (after `omegaBotTail`) brought to the
shape of `Φ_3^{[1]}` up to the braiding of `R'`: `lunitInvUnitSplit` at the unit end, the naturality of `a•` at
`(C'_P, C'_S, C'_R)` and at the three boxes, `rebracketPre` for the associators before the braiding, and
`braidNat ρ U_{R'}` crossing the braiding with the rebracketing `ρ = a•_{R⊗P',P⊗S',S} ⊙ (a•_{R⊗P',P,S'} ⊗ U_S)` of the
five strands. -/
def omegaBotRebracketFront :
    lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
        (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
        (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ≫
        ((assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫
            assoc (dR.dual ⊗ R) dP.dual P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
        assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫
        (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B) ≅
      lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
        ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
        assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫
        braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ≫
        (𝟙 dR.dual ⊗ₘ
          (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ≫
        assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ≫
        (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ≫
        assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ≫
        ((assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫
            assoc (dR.dual ⊗ R) dP.dual P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
        assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫
        (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso lunitInvUnitSplit
      (((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
        (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
        (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ≫ omegaBotSuffix dR dS dP) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
      (whiskerRightIso (assocInvNat dP.coev dS.coev dR.coev).symm
        ((((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
          (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
          cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ≫ omegaBotSuffix dR dS dP))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
      (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))
        (whiskerRightIso
          (assocInvNat (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).symm
          ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
            cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ≫ omegaBotSuffix dR dS dP)))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
      (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))
        (whiskerLeftIso ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))
          (whiskerRightIso (rebracketPre (R ⊗ dP.dual) P dS.dual S dR.dual)
            (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ≫
              assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ≫
              (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ≫
              assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ≫ omegaBotSuffix dR dS dP))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
      (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))
        (whiskerLeftIso ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))
          (whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
            (whiskerLeftIso (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual)
              (whiskerRightIso
                (braidNat
                  (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))
                  (𝟙 dR.dual))
                (assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ≫
                  (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ≫
                  assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ≫ omegaBotSuffix dR dS dP))))))) ≪⊗≫
    Iso.refl _

/-- (w5) for `ω^{bot}_1`, after the braiding: `rebracketPostA` and `rebracketPostB` at `(R', R, P', P, S', S)`,
whiskered after the braiding of `Φ_3^{[1]}`; the result is `Φ_3^{[1]}` with `P^{(3)}_{[1]} = cyclicShiftThree`
unfolded. -/
def omegaBotRebracketBack :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
        ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
        assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫
        braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ≫
        (𝟙 dR.dual ⊗ₘ
          (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ≫
        assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ≫
        (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ≫
        assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ≫ omegaBotSuffix dR dS dP ≅
      necklaceThree dR dS dP M N Q :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
      (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))
        (whiskerLeftIso ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))
          (whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
            (whiskerLeftIso (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual)
              (whiskerLeftIso (braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual)
                (whiskerRightIso
                  (rebracketPostA dR.dual R dP.dual P dS.dual S ≪≫
                    rebracketPostB dR.dual R dP.dual P dS.dual S)
                  ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫
                    lunit (unitObj B))))))))) ≪⊗≫
    Iso.refl _

/-- The second half of `ω^{bot}_1` before the rebracketing: `omegaBotTail` whiskered into the word of
`omegaBotOpen`. -/
def omegaBotClose :
    lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
        (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
        (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) ≅
      lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
        (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
        (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ≫ omegaBotSuffix dR dS dP :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
    (whiskerLeftIso ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev)
      (whiskerLeftIso (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual))
          (omegaBotTail dR dS dP))))) ≪⊗≫
    Iso.refl _

/-- The partial opening `ω^{bot}_1 : Ψ^{bot}_1 ≅ Φ_3^{[1]}` (the node's PARTIAL OPENINGS): the pair `P` inside the
bottom block of `Ψ^{bot}_1 = Φ_{R,S}(M, N ⊙ (T_P ⊙ Q))` is opened by the cells (w1)-(w5): `omegaBotOpen`
((w1)-(w3)), `omegaBotClose` ((w4)), `omegaBotRebracketFront` and `omegaBotRebracketBack` ((w5)).
`ω^{bot}_2 = omegaBot dS dP dR N Q M`, `ω^{bot}_3 = omegaBot dP dR dS Q M N`. -/
def omegaBot : passengerBot dR dS dP M N Q ≅ necklaceThree dR dS dP M N Q :=
  omegaBotOpen dR dS dP M N Q ≪≫ omegaBotClose dR dS dP M N Q ≪≫
    omegaBotRebracketFront dR dS dP M N Q ≪≫ omegaBotRebracketBack dR dS dP M N Q

end ShadowDatum

end Cattrace
