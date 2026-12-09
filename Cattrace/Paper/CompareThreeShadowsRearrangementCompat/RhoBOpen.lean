import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.G1RhoBOpenHelpers

/-!
# `pentLRhoB` against the opened encoding (left residue, G3; PIECES.md `RhoBOpen`)

`pentLRhoB : B^{Z₀'} ≅ B3` fuses the crossings `b4`, `b5` around the slot into the conjugated slot (step 1), cancels the two pairs `b' ⊙ b` by the
syllepsis inside it (step 2), splits the slot into the sink `E_x` and the source `E*_8` (step 3) — after which its words ARE the opened words:
`pentLRhoBWord3` is the opened start word `rcLW0BslotText` without its four crossings (checked text for text) — and finishes with four
swaps (`M` past `E8`, `N` past `G2b`, `G2a`, `G1`) and the closing associators. The opened route `rcL_rhoBOp` cancels the adjacent crossing
pairs `b4 ⊙ b` and `b' ⊙ b5` on the opened word (`blockSylPair d.dual A d.dual` under the strand `mA`: `tensorLeftComp`, the unit constraint
of `⊗`, `λ_`), then reuses the landed steps 4–7 and the closing. One named sorry `rcL_rhoB_open`: the landed steps 1–3 against the opening
`rcL_open0BSlot` followed by the two cancellations — casts (`slotConj`, `slotSinkSrc`-type splits, associators, tensorators) around the
same two syllepsis cells.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The opened start word without its first crossing pair `b4 ⊙ b`: `Cc, C1, Ex, E8, bp, b5, M, Eb, G1, G2a, G2b, N, Ed, P, C2, C5, E6, Ca`. -/
abbrev rcL_rhoBWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (((assocInv d.dual A d.dual) ≫ ((braid d.dual A) ⊗ₘ 𝟙 d.dual)) ≫ (assoc A d.dual d.dual))) ≫ (𝟙 A ⊗ₘ (((assocInv A d.dual d.dual) ≫ ((braid A d.dual) ⊗ₘ 𝟙 d.dual)) ≫ (assoc d.dual A d.dual))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))) ≫ ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ d.coevDual

/-- The cancelling pair of crossings `⟦X ▷ Y⟧ ⊙ ⟦Y ▷ X⟧` on the pair under ONE strand `x`, followed by the rest of the word, is the rest:
`tensorLeftComp` fuses the two nested crossings, `blockSylPair` cancels them, the unit constraint `mapId` of `⊗` and `λ_` remove the identity. -/
def nestedSylPairCancel (x X Y T : B) {V : B} (rest : x ⊗ (X ⊗ (Y ⊗ T)) ⟶ V) :
    (𝟙 x ⊗ₘ (((assocInv X Y T) ≫ ((braid X Y) ⊗ₘ 𝟙 T)) ≫ (assoc Y X T))) ≫
        ((𝟙 x ⊗ₘ (((assocInv Y X T) ≫ ((braid Y X) ⊗ₘ 𝟙 T)) ≫ (assoc X Y T))) ≫ rest) ≅ rest :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorLeftComp x _ _ ≪≫ tlWhisk x (blockSylPair X Y T) ≪≫ (tensorFun B).mapId (x, X ⊗ (Y ⊗ T))) rest ≪≫
    λ_ rest

/-- The first cancellation `b4 ⊙ b` (under `Cc`, `C1`; the strand `mA` above the pair, the rest `ccA*`). -/
def rcL_rhoBCancel1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLW0BslotText d M N P ≅ rcL_rhoBWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (nestedSylPairCancel A d.dual A d.dual _))

/-- The second cancellation `b' ⊙ b5` (under `Cc`, `C1`, `Ex`, `E8`). -/
def rcL_rhoBCancel2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcL_rhoBWord1 d M N P ≅ pentLRhoBWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (nestedSylPairCancel A d.dual A d.dual _))))

/-- The opened route `B^{Z₀'}` (opened) `≅ B3`: the two cancellations, then the landed steps 4–7 and the closing associators. -/
def rcL_rhoBOp (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLW0BslotText d M N P ≅ pentLB3 d M N P :=
  rcL_rhoBCancel1 d M N P ≪≫ rcL_rhoBCancel2 d M N P ≪≫ pentLRhoBStep4 d M N P ≪≫ pentLRhoBStep5 d M N P ≪≫
    pentLRhoBStep6 d M N P ≪≫ pentLRhoBStep7 d M N P ≪≫ pentLRhoBClose d M N P

/-- **`pentLRhoB` is the opening of the start word followed by the opened route** (one named sorry, AGENTS.md §5). SOURCE:
WIDENING_REQUEST.md §5.5. CLAIM: `(pentLRhoB).hom = (rcL_open0BSlot).hom ≫ (rcL_rhoBOp).hom`. PROOF: both sides end with the landed steps
4–7 and the closing, so it suffices that `Step1 ≪≫ Step2 ≪≫ Step3 = rcL_open0BSlot ≪≫ rcL_rhoBCancel1 ≪≫ rcL_rhoBCancel2`: `Step1` is `slotConj`
(the associators cancel, `tensorRightComp₃`: casts), `Step2` is the syllepsis `ν_{A*,A}` on the two pairs inside the fused content (whiskered
`syllepsis` cells), `Step3` is the split of the remaining content `E_x ≫ E*_8` into the two events (`slotSinkSrc`-type: casts);
`rcL_open0BSlot` is `openSlotFour` nested under `mA` with `nestSplit₄` (casts), and each `nestedSylPairCancel` is `blockSylPair` (the same
`syllepsis` conjugated by `tensorRightComp` and the unit/counit of `a`) with `tensorLeftComp`, `mapId`, `λ_` (casts). Cancelling the casts
(`Iso.hom_inv_id`, the coherence of the tensorators and associators) leaves the two `syllepsis A d.dual` cells on each side at the same
positions; `ext; simp only [...]`. Under the quasistrict fields (`σ` an identity) a cast-only identity. -/
theorem rcL_rhoB_open (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentLRhoB d M N P).hom = (rcL_open0BSlot d M N P).hom ≫ (rcL_rhoBOp d M N P).hom := by
  have : Bicategory.Strict B := MonoidalBicategory.strict
  have : IsGrayMonoid B := MonoidalBicategory.isGrayMonoid
  have h : (pentLRhoBStep1 d M N P).hom ≫ (pentLRhoBStep2 d M N P).hom ≫ (pentLRhoBStep3 d M N P).hom =
      (rcL_open0BSlot d M N P).hom ≫ (rcL_rhoBCancel1 d M N P).hom ≫ (rcL_rhoBCancel2 d M N P).hom :=
    IsCast.ext (rcLg1_isCast_pentLRhoBSteps123 d M N P)
      (IsCast.comp (rcLg1_isCast_open0BSlot d M N P) (IsCast.comp (by kit_closure) (by kit_closure)))
  simp only [pentLRhoB, rcL_rhoBOp, Iso.trans_hom]
  rw [← Category.assoc (pentLRhoBStep2 d M N P).hom, ← Category.assoc (pentLRhoBStep1 d M N P).hom, h]
  simp only [Category.assoc]

end

end TwoDualizableData

end Cattrace
