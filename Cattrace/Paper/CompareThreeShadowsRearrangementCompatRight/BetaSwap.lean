import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory

/-! # `CompareThreeShadowsRearrangementCompatRight.BetaSwap`: the symmetry `β_` of `B(I, I)` against the block swap of the opened words

STATEMENT MODULE (G3, right residue worker, 2026-10-30; one `sorry`, `rcR_betaSwap`; prefix `rcR_`). Piece (2) of RESIDUE_R.md
(WIDENING_REQUEST.md §5.4(a), the right mirror): the `_of_bridges` square `sideA` starts with `pentRA3Open : A3' ≅ C1'^{Z₀'}` on one side and
`(β_ S Q₊).hom ≫ pentRPre` on the other. Opened, `C1'^{Z₀'}` is the word `rcRWA0Text` (the 15 events `C1 M b E6 Ey b' Eb Ca N Cc Ed E8 C7 P C2`:
`S`'s four events followed by `Q₊`'s eleven) and `A4' = Q₊ ⊙ S` opened is `pentRPreWord0` (`Q₊`'s eleven events followed by `S`'s four). The two
openings of `A3'` therefore differ by the block swap `S ⊙ Q' ≅ Q' ⊙ S` of the opened blocks, `rcR_blockSwap`, written here as the symmetry
`β_ S Q'` of `T = B(I, I)` at the opened `Q' = rcR_Qopen` (`unitEndSymmetryIso`, the scoped braiding of `Cattrace.EndMonoidal`) between the
associators of `⊙`. The theorem says that `β_ S Q₊` transported along `pentRQplusOpen : Q₊ ≅ Q'` is that block swap.

What the engine owes against this statement (Route E, Σ-sorting; not part of this module): the necklace block-swap ROUTE carrying `S`'s four
events `C1, M, b, E6` one by one past `Q₊`'s eleven (`srcBottomPast`/`srcEmptyPast` for `C1`, `blockInterchange` for `M`, the crossing
configurations of `b` — `box_across_cross`, `top_past_cross` — and `sinkBottomPast`/`sinkTopEmptyPast` for `E6`; `necklace.bubble`) equals
`rcR_blockSwap`, i.e. `unitEndSymmetry S Q' = unitEndStack ≫ unitEndCompTau ≫ unitEndStackIso⁻¹` (`unitEndSymmetry_eq_stack_tau_unstack`)
against the swap route — by the pseudonaturality `b_{(S, Q')}` of the braiding of `B` and the interchange law, event by event.

## Proof of `rcR_betaSwap` (natural language)
`pentRA3Open = S ◁ pentRQplusOpen ≪⊗≫ refl` and `pentRA4Open = pentRQplusOpen ▷ S ≪⊗≫ refl` (their definitions), `rcR_openA0` is three
associators, `rcR_blockSwap = (assoc) ≪≫ β_ S Q' ≪≫ (assoc)`. The braiding of the monoidal category `T` (`⊗ = ≫`) is natural in its second
argument: `(S ◁ (pentRQplusOpen).hom) ≫ (β_ S Q').hom = (β_ S Q₊).hom ≫ ((pentRQplusOpen).hom ▷ S)` (`BraidedCategory.braiding_naturality_right`
for `unitEndBraidedCategory`, whose whiskerings are those of `B(I, I)`). The rest is the coherence of `⊙` between the two bracketings
(`ext`, unfold `≪⊗≫`, `bicategory`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-- `C1'^{Z₀'}` (`twistC1SlotR d M N P (pentRZ0 d)`, the start word of `g1rA`) with its bare slot `Z₀' = b ≫ E_6 ≫ E*_y ≫ b'` (the third factor)
re-associated into four events: `C1, M, b, E6, Ey, b', Eb, Ca, N, Cc, Ed, E8, C7, P, C2` (`S`'s events, then `Q₊`'s). -/
abbrev rcRWA0Text (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev ≫ d.evDual ≫ braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual

/-- `openF` at the start word of `g1rA`: the bare slot at depth 0 re-associated into its four events (three associators of `⊙`;
WIDENING_REQUEST.md §10). -/
def rcR_openA0 (d : TwoDualizableData A) (M N P : A ⟶ A) : twistC1SlotR d M N P (pentRZ0 d) ≅ rcRWA0Text d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _))))

/-- `Q'`: the block `Q₊` opened into its eleven events (the target of `pentRQplusOpen`). -/
abbrev rcR_Qopen (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual

/-- The block swap of the opened words: `rcRWA0Text = S ⊙ Q'` re-associated, the symmetry `β_ S Q'` of `B(I, I)`, `Q' ⊙ S` re-associated to
`pentRPreWord0`. -/
def rcR_blockSwap (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRWA0Text d M N P ≅ pentRPreWord0 d M N P :=
  (Iso.refl _ ≪⊗≫ Iso.refl _ : rcRWA0Text d M N P ≅ pentRS d M N P ≫ rcR_Qopen d M N P) ≪≫
    β_ (pentRS d M N P) (rcR_Qopen d M N P) ≪≫
    (Iso.refl _ ≪⊗≫ Iso.refl _ : rcR_Qopen d M N P ≫ pentRS d M N P ≅ pentRPreWord0 d M N P)

/-- **`β_` against the block swap of the opened words**: the symmetry `β_ S Q₊` of `B(I, I)` followed by the opening of `A4'` is the opening
of `A3'` into `C1'^{Z₀'}`, its slot re-associated, and the block swap `β_ S Q'` of the opened blocks (the naturality of the braiding of `T` along
`pentRQplusOpen`; the module docstring). -/
theorem rcR_betaSwap (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (β_ (pentRS d M N P) (pentRQplus d M N P)).hom ≫ (pentRA4Open d M N P).hom =
      (pentRA3Open d M N P).hom ≫ (rcR_openA0 d M N P).hom ≫ (rcR_blockSwap d M N P).hom := by
  have nat : pentRS d M N P ◁ (pentRQplusOpen d M N P).hom ≫ unitEndSymmetry (pentRS d M N P) (rcR_Qopen d M N P) =
      unitEndSymmetry (pentRS d M N P) (pentRQplus d M N P) ≫ (pentRQplusOpen d M N P).hom ▷ pentRS d M N P :=
    unitEndSymmetry_naturality_right _ _
  have coh : (pentRA3Open d M N P).hom ≫ (rcR_openA0 d M N P).hom ≫
      (Iso.refl _ ≪⊗≫ Iso.refl _ : rcRWA0Text d M N P ≅ pentRS d M N P ≫ rcR_Qopen d M N P).hom =
      pentRS d M N P ◁ (pentRQplusOpen d M N P).hom := by
    simp only [pentRA3Open, rcR_openA0, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, Iso.refl_hom,
      Category.assoc]
    bicategory
  simp only [rcR_blockSwap, Iso.trans_hom, EndMonoidal.braiding_hom_def]
  rw [reassoc_of% coh, reassoc_of% nat]
  simp only [pentRA4Open, bicategoricalIsoComp, Iso.trans_hom, whiskerRightIso_hom, Iso.refl_hom]
  bicategory

end

end TwoDualizableData

end Cattrace
