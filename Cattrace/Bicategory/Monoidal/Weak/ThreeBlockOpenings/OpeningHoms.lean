import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening

/-!
# The partial openings `ω^{top}`, `ω^{bot}` in `hom` form

Step S1 of the two transports `lem_three_block_swaps_transport_bot` / `lem_three_block_swaps_transport_top` (G4; design
`lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` v3.4 §3; registry `BRICKS.md` "G4 (TT)"): every `≪⊗≫`-glued part of
`omegaTop` and `omegaBot` (`Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening`) written as a `⊗≫`-chain of its whiskered
cells, so that the sorting proofs can `rw` with them (G2's recipe, 2026-11-14: `simp only [X, bicategoricalIsoComp, …]; bicategory`).
The tails `omegaTopTail` / `omegaBotTail` already have hom forms in `Weak/ThreeBlockOpenings/EvalLinkCloseTop` /
`EvalLinkCloseBot` (rightB), and `omegaBotOpen` / `omegaBotRebracketFront` in SB's `SortBotLevelsOpen` (`omegaBotOpen_hom`, flat at the
outer level) / `SortBotLevelsTail` (`omegaBotRebracketFront_hom`, through `renestGen`), landed 2026-11-14 15:09Z / 14:59Z — not restated here; the cells `innerOpen`, `closeOpen`, `omegaTopOpenRest`, `omegaBotOpenRest`, `omegaTopTail`,
`omegaBotTail`, `evalTail` stay named here. Generic in the data `(dR, dS, dP; M, N, Q)`: the transports use them at the instances
`(dR, dS, dP; M, N, Q)`, `(dS, dP, dR; N, Q, M)` and `(dP, dR, dS; Q, M, N)`. Source: the agent's bookkeeping for Campbell–Ponto,
proof of Proposition 6.11 (`iterated_traces.tex` l. 1111); no mathematics beyond the definitions.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- `omegaTopOpenRest` in `hom` form: two `tensorLeftComp⁻¹`, two `blockInterchange`, `unitBlockMerge`, each whiskered into
its place. -/
theorem omegaTopOpenRest_hom :
    (omegaTopOpenRest dR dS dP M N Q).hom =
      𝟙 _ ⊗≫
        lunitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁
          ((tensorLeftComp (P ⊗ dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
              (assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual))).inv ▷
            (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
              cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁
          (𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁
            ((tensorLeftComp (P ⊗ dP.dual) (assocInv (P ⊗ dS.dual) S dR.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual)).inv ▷
              (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
                cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁
          (𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁
            (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
              ((blockInterchange (Q ⊗ₘ 𝟙 dP.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual)).hom ▷
                (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁
          (𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁
            ((blockInterchange (Q ⊗ₘ 𝟙 dP.dual) (assocInv (P ⊗ dS.dual) S dR.dual)).hom ▷
              ((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫
                cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁
          ((unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))).hom ▷
            ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
              (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫
              cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
  simp only [omegaTopOpenRest, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom]
  bicategory

/-- `omegaTopOpen` in `hom` form: `unitBlockMerge⁻¹`, `compTensorLeftId`, `innerOpen dR dS M N` in the slot `C'_P ⊗ (−)`,
`tensorIdCompLeft⁻¹`, `compTensorLeftId⁻¹`, then `omegaTopOpenRest`. -/
theorem omegaTopOpen_hom :
    (omegaTopOpen dR dS dP M N Q).hom =
      𝟙 _ ⊗≫
        lunitInv (unitObj B) ◁ (dP.coev ⊗ₘ dR.coev) ◁
          ((unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)).inv ▷
            (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁
          ((compTensorLeftId dP.coev dR.coev ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)).hom ▷
            (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
              cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁
          ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (innerOpen dR dS M N).hom) ▷
            (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
              cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁
          ((tensorIdCompLeft dP.coev (lunitInv (unitObj B))
              ((dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
                assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual))).inv ▷
            (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
              cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁
          ((compTensorLeftId dP.coev (dS.coev ⊗ₘ dR.coev)
              (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
                assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual))).inv ▷
            (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
              cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (omegaTopOpenRest dR dS dP M N Q).hom := by
  simp only [omegaTopOpen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `omegaTopClose` in `hom` form: `omegaTopTail dR dS dP` whiskered after the prefix, the coevaluations, the boxes and
`U ⊗ a•`. -/
theorem omegaTopClose_hom :
    (omegaTopClose dR dS dP M N Q).hom =
      lunitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁
        ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁
          (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (omegaTopTail dR dS dP).hom ⊗≫ 𝟙 _ := by
  simp only [omegaTopClose, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom]
  bicategory

/-- `omegaTop` is `omegaTopOpen` then `omegaTopClose`. -/
theorem omegaTop_hom :
    (omegaTop dR dS dP M N Q).hom = (omegaTopOpen dR dS dP M N Q).hom ≫ (omegaTopClose dR dS dP M N Q).hom :=
  rfl

/-- `evalTail` in `hom` form: `lunitUnitMerge` under the evaluations, then the naturality of `a` at `(E'_R, E'_P, E'_S)`. -/
theorem evalTail_hom :
    (evalTail dR dS dP).hom =
      ((dR.ev ⊗ₘ dP.ev) ⊗ₘ dS.ev) ◁ lunitUnitMerge.hom ⊗≫
        (assocNat dR.ev dP.ev dS.ev).hom ▷ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
  simp only [evalTail, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `omegaBotOpenRest` in `hom` form: two `blockInterchange⁻¹` and `blockUnitMerge`, whiskered into place. -/
theorem omegaBotOpenRest_hom :
    (omegaBotOpenRest dR dS dP M N Q).hom =
      𝟙 _ ⊗≫
        lunitInv (unitObj B) ◁ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ◁
          (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁
            (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁
              ((blockInterchange (blockClose dP R ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).inv ▷
                (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ◁
          (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁
            ((blockInterchange (assocInv (R ⊗ dP.dual) P dS.dual) (M ⊗ₘ 𝟙 dR.dual)).inv ▷
              (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
                cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ◁
          ((blockUnitMerge ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (M ⊗ₘ 𝟙 dR.dual)).hom ▷
            ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
              ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
              cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
  simp only [omegaBotOpenRest, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom]
  bicategory

/-- `omegaBotClose` in `hom` form: `omegaBotTail dR dS dP` whiskered after the prefix, the coevaluations, the boxes and
`a• ⊗ U`. -/
theorem omegaBotClose_hom :
    (omegaBotClose dR dS dP M N Q).hom =
      lunitInv (unitObj B) ◁ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ◁
        (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁
          (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (omegaBotTail dR dS dP).hom ⊗≫ 𝟙 _ := by
  simp only [omegaBotClose, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom]
  bicategory

/-- `omegaBotRebracketBack` in `hom` form ((w5) after the braiding): `rebracketPostA` then `rebracketPostB`, whiskered after
the braiding of `R'`. -/
theorem omegaBotRebracketBack_hom :
    (omegaBotRebracketBack dR dS dP M N Q).hom =
      𝟙 _ ⊗≫
        lunitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁
          ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁
            (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
              assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
                braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁
                  (((rebracketPostA dR.dual R dP.dual P dS.dual S).hom ≫
                      (rebracketPostB dR.dual R dP.dual P dS.dual S).hom) ▷
                    ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
  simp only [omegaBotRebracketBack, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- `omegaBot` is its four parts in order. -/
theorem omegaBot_hom :
    (omegaBot dR dS dP M N Q).hom =
      (omegaBotOpen dR dS dP M N Q).hom ≫ (omegaBotClose dR dS dP M N Q).hom ≫
        (omegaBotRebracketFront dR dS dP M N Q).hom ≫ (omegaBotRebracketBack dR dS dP M N Q).hom :=
  rfl

end Cattrace.ShadowDatum
