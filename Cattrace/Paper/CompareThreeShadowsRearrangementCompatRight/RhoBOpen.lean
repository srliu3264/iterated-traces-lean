import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.G1RhoBOpenHelpers

/-! # `CompareThreeShadowsRearrangementCompatRight.RhoBOpen`: `pentRRhoB` against the opened encoding of `B'^{Z₀'}`

STATEMENT MODULE (G3, right residue worker, 2026-10-30; one `sorry`, `rcR_RhoB_opened`; prefix `rcR_`). Piece (2) of RESIDUE_R.md
(WIDENING_REQUEST.md §5.5): the `_of_bridges` square `sideB` composes `(g1rB Z₀')⁻¹` with `pentRRhoB : B'^{Z₀'} ≅ B3'`; the route `g1rB`
is conjugated into the opened encoding from its START word `twistBSlotR d M N P (pentRZ0 d)` (`g1rBWord0`), whose F-form slot `Z₀' = b ≫ E_6 ≫
E*_y ≫ b'` sits under the strand `A` between the crossings `c₁ = ⟦A* ▷ A⟧`, `c₂ = ⟦A ▷ A*⟧` (the twelfth factor). This module opens it
(`rcR_openB0`: `openSlotFour` nested under `[A]`, `nestSplit₄`) into the word `rcRWB0Text` with the events `c₁ b E_6 E*_y b' c₂` under `A`,
and writes `pentRRhoB`'s content in that encoding: the adjacent inverse crossings `c₁ ⊙ b` and `b' ⊙ c₂` cancel by the syllepsis
(`rcR_crossCancel`, `ν_{A*,A}` twice), and what remains is `B3'` itself (`rcR_RhoBOpen`). The theorem says `pentRRhoB` is the opening
followed by the two cancellations.

## Proof (natural language)
`pentRRhoB = Step1 ≪≫ Step2 ≪≫ Step3 ≪≫ Close` with `Step1 = pre₁₀ ◁ (… tlComp₃₁ A (slotConj Z₀' R) …)` fusing `c₁ ⊙ F(Z₀') ⊙ c₂` into
`F(b_{A*,A} ⊙ Z₀' ⊙ b_{A,A*})` (`tensorRightComp₃`, `assocUnit` twice), `Step2 = pre₁₀ ◁ ((slotIso (ν_{A*,A} on the two pairs) R) ▷ _)` cancelling
`b' ⊙ b` twice inside the slot, `Step3 = pre₁₀ ◁ (tlComp₁₂ A (slotSinkSrc E_6 E*_y R) ▷ _ ≪≫ α_)` splitting `F(E_6 ⊙ E*_y)` into the two events,
`Close` the associators. The opened side: `rcR_openB0 = pre₁₁ ◁ (nestIso [A] (openSlotFour b E_6 E*_y b' R) ▷ _ ≪≫ nestSplit₄ [A] …)`
(`tensorRightComp⁻¹` thrice, `assocUnit` twice, `lunitUnitIso'`, the tensorators of `𝟙 A ⊗ −`), then `rcR_RhoBOpen`: under `pre₁₀`,
`α⁻¹ ≪≫ rcR_crossCancel ▷ _ ≪≫ λ_` on `c₁ ⊙ b` and, under `pre₁₂`, the same on `b' ⊙ c₂`, where `rcR_crossCancel = tlComp₂₁ A
(assocUnit⁻¹ in the middle, tensorRightComp, trWhisk (syllepsis), mapId, the unitor, assocCounit) ≪≫ mapId`. Both sides are composites of the
same structural cells — `tensorRightComp` and its inverse at the factors `b, E_6, E*_y, b'` (the cocycle `tensorRightComp₃ = tensorRightComp
∘ tensorRightComp` and its naturality move the syllepsis from inside `(…) ⊗ 𝟙 R` to the split events), `assocUnit`/`assocCounit` (which cancel
in pairs), `syllepsis d.dual A` twice at the same two pairs, `lunitUnitIso'` once on each side (`slotSinkSrc` versus `openSlotFour`), the
tensorators of `𝟙 A ⊗ −` (`tensorLeftComp`, cancelling between `tlComp₃₁`/`tlComp₁₂` and `nestSplit₄`/`tlComp₂₁`), `mapId`, unitors and
associators of `⊙`: `ext`, unfold `≪⊗≫`, the naturality of `tensorRightComp` in its two factors and of `tensorLeftComp` in its, then
`bicategory` for the coherence of `⊙`. No braid relation beyond the syllepsis is used. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- Two adjacent inverse crossing events `⟦y₁ ▷ y₂⟧ ⊙ ⟦y₂ ▷ y₁⟧` on the rest `T` cancel: the counit of `a` between them, the tensorator,
the syllepsis `ν_{y₁,y₂}`, the unit constraint of `⊗`, the unitor, the counit of `a`. -/
def rcR_crossCancel (y₁ y₂ T : B) :
    (((assocInv y₁ y₂ T) ≫ ((braid y₁ y₂) ⊗ₘ 𝟙 T)) ≫ (assoc y₂ y₁ T)) ≫ (((assocInv y₂ y₁ T) ≫ ((braid y₂ y₁) ⊗ₘ 𝟙 T)) ≫ (assoc y₁ y₂ T)) ≅
      𝟙 (y₁ ⊗ (y₂ ⊗ T)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ T ≫ (braid y₁ y₂ ⊗ₘ 𝟙 T))
      (whiskerRightIso (assocUnit y₂ y₁ T).symm ((braid y₂ y₁ ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ T)
      (whiskerRightIso (tensorRightComp (braid y₁ y₂) (braid y₂ y₁) T ≪≫ trWhisk (syllepsis y₁ y₂) T ≪≫
        (tensorFun B).mapId (y₁ ⊗ y₂, T)) (assoc y₁ y₂ T)) ≪⊗≫
    assocCounit y₁ y₂ T

/-- `B'^{Z₀'}` (`twistBSlotR d M N P (pentRZ0 d)`, the start word of `g1rB`) with the slot content opened into the events `b`, `E_6`, `E*_y`, `b'`
under the strand `A` (between the crossings `c₁`, `c₂`): `Cc, E8, C7, C1, M, Eb, N, G2a, G2b, G1, c₁, b, E6, Ey, b', c₂, Ed, P, C2, Ca`. -/
abbrev rcRWB0Text (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))) ≫ (𝟙 A ⊗ₘ (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- `openF` at the start word of `g1rB`: the F-form slot under `[A]` (the twelfth factor) opened by `openSlotFour` nested (`nestIso`),
whiskered into the word, then `nestSplit₄` distributes the nesting over the four events as the right-nested word writes them. -/
def rcR_openB0 (d : TwoDualizableData A) (M N P : A ⟶ A) : twistBSlotR d M N P (pentRZ0 d) ≅ rcRWB0Text d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (nestIso [A] (openSlotFour (braid A d.dual) d.ev d.evDual (braid d.dual A) _)) _ ≪≫ nestSplit₄ [A] _ _ _ _ _)))))))))))

/-- `pentRRhoB`'s content in the opened encoding: the adjacent inverse crossings `c₁ ⊙ b` (after ten factors) and `b' ⊙ c₂` (after twelve)
cancel by the syllepsis, each under `𝟙 A ⊗ −`; the result is `B3'`. -/
def rcR_RhoBOpen (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRWB0Text d M N P ≅ pentRB3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₁ A (rcR_crossCancel d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (A, _)) _ ≪≫ λ_ _)))))))))) ≪≫
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₁ A (rcR_crossCancel d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (A, _)) _ ≪≫ λ_ _))))))))))))

set_option maxHeartbeats 800000 in
/-- **`pentRRhoB` is the opening of its start word followed by the two syllepsis cancellations** (the module docstring): the fusion
`slotConj`, the syllepsis inside the slot and the split `slotSinkSrc` of `pentRRhoB`'s three steps are the same structural cells as
`openSlotFour` and `rcR_crossCancel`, up to the cocycle and naturality of the tensorators and the coherence of `⊙`. -/
theorem rcR_RhoB_opened (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRRhoB d M N P).hom = (rcR_openB0 d M N P).hom ≫ (rcR_RhoBOpen d M N P).hom := by
  -- The `kit_closure` steps below exceeded the default 200000 heartbeats in the global build 7315b62a (2026-10-31 06:29Z) after the
  -- proof-only landing 20261031T062021-G1 of `Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose` enlarged this module's import
  -- closure (more simp lemmas and instances in scope at the kit's defeq checks); the proof is unchanged, the budget raised
  -- (coord/repairs.txt, repaired by G3 RESIDUE_R 2026-10-31).
  have : Bicategory.Strict B := MonoidalBicategory.strict
  have : IsGrayMonoid B := MonoidalBicategory.isGrayMonoid
  exact IsCast.ext (rcRg1_isCast_pentRRhoB d M N P) (IsCast.comp (by kit_closure) (by kit_closure))

end

end TwoDualizableData

end Cattrace
