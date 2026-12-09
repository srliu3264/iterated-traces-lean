import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory

/-! # `CompareThreeShadowsRearrangementCompat.BetaSwap`: the symmetry `β_` of `B(I, I)` against the block swap of the opened words (left)

STATEMENT MODULE (G3, RESIDUES worker, 2026-10-30; one `sorry`, `rcL_betaSwap`; the mirror of `…CompatRight.BetaSwap`). The two openings
of `A3 = S ⊙ Q`: `pentLA3Open : A3 ≅ C1^{Z₀'}` (`S` opened by `pentLSOpen` into its eleven events `C1 M C5 E6 Eb Ca N Cc Ed b Ex`, `Q = ⟨⟨P⟩⟩`
by `d.dsh_obj P` into `Q' = E8 b' P C2`), whose opened word is `rcLW0AslotText = S' ⊙ Q'` re-associated (`OpenStart`), and
`β_ S Q ≫ pentLA4Open : A3 → pentLPreWord0 = Q' ⊙ S'` re-associated. They differ by the block swap `S' ⊙ Q' ≅ Q' ⊙ S'` of the opened blocks,
`rcL_blockSwap`, written as the symmetry `β_ S' Q'` of `T = B(I, I)` at the opened blocks (`unitEndSymmetryIso`, the scoped braiding of
`Cattrace.EndMonoidal`) between the associators of `⊙`. What the engine owes against it (Route E, Σ-sorting; not this module): the necklace
block-swap route carrying `Q'`'s four events past `S'`'s eleven (`srcBottomPast`/`sinkSrcSwapAbove` for `E8`, the crossing configurations and
`crossTopSinkPast` for `b'`, `blockInterchange` for `P`, `sinkBottomPast`/`sinkTopEmptyPast` for `C2`) equals `β_ S' Q' = unitEndStack ≫
unitEndCompTau ≫ unitEndStackIso⁻¹` (`unitEndSymmetry_eq_stack_tau_unstack`): the pseudonaturality `b_{(S', Q')}` and the interchange law,
event by event.

## Proof of `rcL_betaSwap` (natural language)
`pentLA3Open = pentLSOpen ▷ Q ≪≫ S' ◁ eqToIso (dsh_obj P) ≪⊗≫ refl`, `pentLA4Open = eqToIso (dsh_obj P) ▷ S ≪≫ Q' ◁ pentLSOpen ≪⊗≫ refl`,
`rcL_open0ASlot` is three associators, `rcL_blockSwap = (assoc) ≪≫ β_ S' Q' ≪≫ (assoc)`. The braiding of the monoidal category `T`
(`⊗ = ≫`) is natural in both arguments (`BraidedCategory.braiding_naturality` for `unitEndBraidedCategory`, whose whiskerings are those of
`B(I, I)`): `(pentLSOpen ▷ Q ≫ S' ◁ eqToIso) ≫ β_ S' Q' = β_ S Q ≫ (eqToIso ▷ S ≫ Q' ◁ pentLSOpen)`. The rest is the coherence of `⊙` between
the two bracketings (`bicategoricalIsoComp`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- `S'`: the block `S = ⟨M ⊙ D ⊙ N ⊙ T⟩` opened into its eleven events `C1 M C5 E6 Eb Ca N Cc Ed b Ex` (the target of `pentLSOpen`). -/
abbrev rcL_Sopen (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev

/-- `Q'`: the block `Q = ⟨⟨P⟩⟩ = pentLQplus` opened into its four events `E8 b' P C2` (the right side of `d.dsh_obj P`). -/
abbrev rcL_Qopen (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual

/-- The block swap of the opened words: `rcLW0AslotText = S' ⊙ Q'` re-associated, the symmetry `β_ S' Q'` of `B(I, I)`, `Q' ⊙ S'` re-associated to
`pentLPreWord0`. -/
def rcL_blockSwap (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLW0AslotText d M N P ≅ pentLPreWord0 d M N P :=
  (Iso.refl _ ≪⊗≫ Iso.refl _ : rcLW0AslotText d M N P ≅ rcL_Sopen d M N P ≫ rcL_Qopen d M N P) ≪≫
    β_ (rcL_Sopen d M N P) (rcL_Qopen d M N P) ≪≫
    (Iso.refl _ ≪⊗≫ Iso.refl _ : rcL_Qopen d M N P ≫ rcL_Sopen d M N P ≅ pentLPreWord0 d M N P)

/-- **`β_` against the block swap of the opened words**: the symmetry `β_ S Q` of `B(I, I)` followed by the opening of `A4` is the opening of
`A3` into `C1^{Z₀'}`, its slot re-associated, and the block swap `β_ S' Q'` of the opened blocks (the naturality of the braiding of `T` along
`pentLSOpen` and `d.dsh_obj P`; the module docstring). -/
theorem rcL_betaSwap (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (β_ (pentLS d M N P) (pentLQplus d M N P)).hom ≫ (pentLA4Open d M N P).hom =
      (pentLA3Open d M N P).hom ≫ (rcL_open0ASlot d M N P).hom ≫ (rcL_blockSwap d M N P).hom := by
  have gen : ∀ {Q Q' : unitObj B ⟶ unitObj B} (hQ : Q = Q'),
      (β_ (pentLS d M N P) Q).hom ≫ (eqToHom hQ ▷ pentLS d M N P) ≫ (Q' ◁ (pentLSOpen d M N P).hom) =
        ((pentLSOpen d M N P).hom ▷ Q) ≫ (rcL_Sopen d M N P ◁ eqToHom hQ) ≫ (β_ (rcL_Sopen d M N P) Q').hom := by
    intro Q Q' hQ
    subst hQ
    simp only [eqToHom_refl, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
      EndMonoidal.braiding_hom_def, unitEndSymmetry_naturality_left]
    erw [Category.id_comp]
  simp only [pentLA4Open, pentLA3Open, rcL_blockSwap, rcL_open0ASlot, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, eqToIso.hom, Category.id_comp, Category.comp_id, Category.assoc]
  rw [reassoc_of% gen (d.dsh_obj P)]
  refine congrArg (CategoryStruct.comp _) (congrArg (CategoryStruct.comp _) ?_)
  simp only [EndMonoidal.braiding_hom_def]
  bicategory

end

end TwoDualizableData

end Cattrace
