import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalLetters
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalAbsorbAbstract
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The absorption block of the mirror route of the source pass is natural in the second source

One theorem, proved, no `sorry` (proved by SHEAF G2 hand fc for G4, 2026-12-02):

`sourcePassAbsorbNatural : SourcePassAbsorbNatural c c'`.

The proposition is that of `Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalLetters`, unchanged: the
modification axiom `IsModif` (`Cattrace.Bicategory.ComponentModification`) of the cell `sourcePassAbsorb c –`
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells`) along the second source `c' : I ⟶ Z`. `sourcePassAbsorb c c'` is the
isomorphism from `R•_I ⊙ (c ⊗ c') ⊙ b_{R'⊗A,Z}` to `R•_I ⊙ (c' ⊗ c)` made of the pseudonaturality cell of the braiding at `(c, c')` and
the cell `braidUnitRunitInvIso : R•_I ⊙ b_{I,I} ≅ R•_I`. The statement: this cell at `c'`, followed by the square
`sourcePassNatSqAbsorb c c'` of its target word, equals the square of its source word (`sourcePassNatSqPre c c'`, then the
pseudonaturality cell of the braiding at `(U_{R'} ⊗ U_A, c')`), followed by the cell at `𝟙 I` whiskered by `c' ⊗ (U_{R'} ⊗ U_A)`. It is
one of the four blocks of `sourcePassMirrorNatural`
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNatural`).

**The class.** The theorem binds `SymmetricMonoidalBicategoryWeak`, the class of the statement; the landed facts used are stated
over `BraidedMonoidalBicategoryStructWeak`. The cell `braidUnitRunitInvIso` is the same cell on both sides and passes by the
interchange law: no unit fact about the braiding is used.

**Proof.**

* `braidNat_comp_conj_weak` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a`) at `c ≅ c ⊙ 𝟙` (the right unitor
  of `c`) and `c' ≅ 𝟙 ⊙ c'` (the left unitor of `c'`): the cell of the braiding at `(c, c')` is the paste of the cells at `(c, U_I)` and
  `(U_{R'⊗A}, c')` between two tensorators, which are, by definition, `blockUnitMerge c c'` inverted and `unitBlockMerge c' c` — the
  merges of the two squares.
* `braidNat_natural` (`Cattrace.Bicategory.Monoidal.BraidingNaturality`) along the unit constraint `⊗.mapId (R', A)`: the cell at
  `(U_{R'⊗A}, c')` is the cell at `(U_{R'} ⊗ U_A, c')` between `tensorIdLeft R' A c'` inverted and `tensorIdRight c' R' A`.
* The pasting `SourcePassMirrorNaturalAbstract.absorb_abs` (any bicategory, one letter per 1-cell and per cell;
  `Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalAbsorbAbstract`). The tactic `bicategory` proves the
  re-bracketings between the words of the statement and its right-nested words.

**Source.** No document states it; it is a block of the proof of `sourcePassMirrorNatural`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R' A Z : B}
  (c : unitObj B ⟶ R' ⊗ A) (c' : unitObj B ⟶ Z)

/-- The absorption block: `sourcePassAbsorb c c'` against `sourcePassAbsorb c (𝟙 I)`. -/
theorem sourcePassAbsorbNatural : SourcePassAbsorbNatural c c' := by
  unfold SourcePassAbsorbNatural IsModif
  -- (a) the composition law of the braiding cell at `(c ⊙ 𝟙, 𝟙 ⊙ c')`; its tensorators are the two merges
  have hT₁ : (tensorFun B).map₂Iso (Iso.prod (ρ_ c).symm (λ_ c').symm) ≪≫
      (tensorFun B).mapComp (c ×ₘ 𝟙 (unitObj B)) (𝟙 (R' ⊗ A) ×ₘ c') = (blockUnitMerge c c').symm := rfl
  have hT₂ : ((tensorFun B).map₂Iso (Iso.prod (λ_ c').symm (ρ_ c).symm) ≪≫
      (tensorFun B).mapComp (𝟙 (unitObj B) ×ₘ c) (c' ×ₘ 𝟙 (R' ⊗ A))).symm = unitBlockMerge c' c := rfl
  have hc := braidNat_comp_conj_weak (ρ_ c).symm (λ_ c').symm
  rw [hT₁, hT₂] at hc
  -- (b) the naturality of the braiding cell along the unit constraint of `⊗` at `(R', A)`
  have hn := braidNat_natural ((tensorFun B).mapId (R', A)).hom (𝟙 c')
  have hid : (braidNat (𝟙 (R' ⊗ A)) c').hom =
      (tensorIdLeft R' A c').inv ▷ braid (R' ⊗ A) Z ≫ (braidNat (𝟙 R' ⊗ₘ 𝟙 A) c').hom ≫
        braid (R' ⊗ A) (unitObj B) ◁ (tensorIdRight c' R' A).hom := by
    rw [← cancel_epi ((tensorIdLeft R' A c').hom ▷ braid (R' ⊗ A) Z), hom_inv_whiskerRight_assoc]
    exact hn
  -- (c) the pasting
  have e := SourcePassMirrorNaturalAbstract.absorb_abs (r := runitInv (unitObj B))
    (braidNat c c') (braidUnitRunitInvIso (B := B)) (unitBlockMerge c' c) (tensorIdRight c' R' A) (blockUnitMerge c c')
    (tensorIdLeft R' A c') (braidNat (𝟙 R' ⊗ₘ 𝟙 A) c') (braidNat c (𝟙 (unitObj B))) (braidNat (𝟙 (R' ⊗ A)) c')
    (by
      rw [hc]
      simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, squarePaste_hom]
      bicategory)
    (by
      rw [hid]
      bicategory)
  have e' := congrArg (fun θ =>
    𝟙 (𝟙 (unitObj B) ≫ ((runitInv (unitObj B) ≫ (c ⊗ₘ c')) ≫ braid (R' ⊗ A) Z)) ⊗≫ θ ⊗≫
      𝟙 ((runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ c)) ≫ (c' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 A)))) e
  beta_reduce at e'
  simp only [compNat_hom, sourcePassAbsorb, sourcePassNatSqPre, sourcePassNatSqAbsorb, bicategoricalIsoComp, Iso.trans_hom,
    Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine Eq.trans ?_ (e'.trans ?_) <;> bicategory

end BraidedMonoidalBicategory

end Cattrace
