import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalLetters
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalBackAbstract
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The first block of the mirror route of the source pass is natural in the second source

One theorem, proved, no `sorry` (proved by SHEAF G2 hand fc for G4, 2026-12-02):

`sourcePassBackNatural (R' A : B) (c' : I ⟶ Z) : SourcePassBackNatural R' A c'`.

The proposition is that of `Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalLetters`, unchanged: the
modification axiom `IsModif` (`Cattrace.Bicategory.ComponentModification`) of the cell `sourcePassBack R' –`
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells`) along the second source `c' : I ⟶ Z`. `sourcePassBack R' c'` is the
isomorphism from `b_{R',A} ⊙ (R•_A ⊗ U_{R'}) ⊙ ((U_A ⊗ c') ⊗ U_{R'})` to `(U_{R'} ⊗ R•_A) ⊙ (U_{R'} ⊗ (U_A ⊗ c')) ⊙ b_{R',A⊗Z}`: the
pseudonaturality cell of the braiding at `(U_{R'}, R•_A ⊙ (U_A ⊗ c'))`, inverted, between two tensorators. The statement: this cell at
`c'`, followed by the square of its target word (`sourcePassNatSqMid R' A c'`, then the pseudonaturality cell of the braiding at
`(U_{R'}, U_A ⊗ c')`), equals the square `sourcePassNatSqBack R' A c'` of its source word, followed by the cell at `𝟙 I` whiskered by
`(U_A ⊗ c') ⊗ U_{R'}`. It is one of the four blocks of `sourcePassMirrorNatural`
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNatural`).

**The class.** The theorem binds `SymmetricMonoidalBicategoryWeak`, the class of the statement; the landed facts used are stated
over `BraidedMonoidalBicategoryStructWeak`.

**Proof.**

* `braidNat_id_comp_weak R' (runitInv A) (𝟙 A ⊗ₘ c')` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a`): the
  cell of the braiding at the composite is the paste of the cells at `(U_{R'}, R•_A)` and at `(U_{R'}, U_A ⊗ c')` between the two
  tensorators of `sourcePassBack` — so `sourcePassBack R' c'` is that paste inverted; the same at `𝟙 I`.
* The cell of the braiding at the identity letters, `braidNat (𝟙 R') (𝟙 A ⊗ₘ 𝟙 I)`, is the unit constraint
  `sourcePassIdLetter₂ R' A` followed by the inverse of `sourcePassIdLetter R' A`: the unit axiom `braidNat_id_id_hom R' (A ⊗ I)` and
  the naturality `braidNat_natural` along `⊗.mapId (A, I)` (`Cattrace.Bicategory.Monoidal.BraidingNaturality`).
* The pasting `SourcePassMirrorNaturalAbstract.back_abs` (any bicategory, one letter per 1-cell and per cell;
  `Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalBackAbstract`): both sides are the cell at
  `(U_{R'}, R•_A)` inverted, followed by the identity letter `U_{R'} ⊗ (U_A ⊗ U_I)`. The tactic `bicategory` proves the re-bracketings
  between the words of the statement and its right-nested words.

**Source.** No document states it; it is a block of the proof of `sourcePassMirrorNatural`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The first block: `sourcePassBack R' c'` against `sourcePassBack R' (𝟙 I)`. -/
theorem sourcePassBackNatural (R' A : B) {Z : B} (c' : unitObj B ⟶ Z) : SourcePassBackNatural R' A c' := by
  unfold SourcePassBackNatural IsModif
  -- (b) the cell of the braiding at the identity letters is the two unit constraints
  have hθ₀ : (braidNat (𝟙 R') (𝟙 A ⊗ₘ 𝟙 (unitObj B))).hom =
      (sourcePassIdLetter₂ R' A).hom ▷ braid R' (A ⊗ unitObj B) ≫ (λ_ (braid R' (A ⊗ unitObj B))).hom ≫
        (ρ_ (braid R' (A ⊗ unitObj B))).inv ≫ braid R' (A ⊗ unitObj B) ◁ (sourcePassIdLetter R' A).inv := by
    have hn := braidNat_natural (𝟙 (𝟙 R')) ((tensorFun B).mapId (A, unitObj B)).hom
    rw [braidNat_id_id_hom] at hn
    rw [← cancel_mono (braid R' (A ⊗ unitObj B) ◁ (tensorIdLeft A (unitObj B) (𝟙 R')).hom)]
    refine hn.symm.trans ?_
    simp only [sourcePassIdLetter, sourcePassIdLetter₂, tensorIdRight, Iso.trans_hom, Iso.trans_inv,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
      whiskerLeft_inv_hom, Category.comp_id]
  have hθ₀iso : braidNat (𝟙 R') (𝟙 A ⊗ₘ 𝟙 (unitObj B)) =
      whiskerRightIso (sourcePassIdLetter₂ R' A) (braid R' (A ⊗ unitObj B)) ≪≫ λ_ (braid R' (A ⊗ unitObj B)) ≪≫
        (ρ_ (braid R' (A ⊗ unitObj B))).symm ≪≫
        whiskerLeftIso (braid R' (A ⊗ unitObj B)) (sourcePassIdLetter R' A).symm :=
    Iso.ext hθ₀
  have hθ₀inv := congrArg Iso.inv hθ₀iso
  simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv, Category.assoc] at hθ₀inv
  -- (a) the composition law of the braiding cell, at `c'` and at `𝟙 I`, inverted
  have hc := congrArg Iso.inv (braidNat_id_comp_weak R' (runitInv A) (𝟙 A ⊗ₘ c'))
  have hc₀ := congrArg Iso.inv (braidNat_id_comp_weak R' (runitInv A) (𝟙 A ⊗ₘ 𝟙 (unitObj B)))
  simp only [squarePaste, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv, Category.assoc] at hc hc₀
  -- (c) the pasting
  have e := SourcePassMirrorNaturalAbstract.back_abs (b := braid R' A)
    (tensorRightComp (runitInv A) (𝟙 A ⊗ₘ c') R') (braidNat (𝟙 R') (runitInv A ≫ (𝟙 A ⊗ₘ c')))
    (tensorLeftComp R' (runitInv A) (𝟙 A ⊗ₘ c'))
    (tensorRightComp (runitInv A) (𝟙 A ⊗ₘ 𝟙 (unitObj B)) R') (braidNat (𝟙 R') (runitInv A ≫ (𝟙 A ⊗ₘ 𝟙 (unitObj B))))
    (tensorLeftComp R' (runitInv A) (𝟙 A ⊗ₘ 𝟙 (unitObj B)))
    (braidNat (𝟙 R') (runitInv A)) (braidNat (𝟙 R') (𝟙 A ⊗ₘ c')) (braidNat (𝟙 R') (𝟙 A ⊗ₘ 𝟙 (unitObj B)))
    (sourcePassIdLetter R' A) (sourcePassIdLetter₂ R' A)
    (by
      rw [hc]
      bicategory)
    (by
      rw [hc₀]
      bicategory)
    (by
      rw [hθ₀inv]
      bicategory)
  have e' := congrArg (fun θ =>
    𝟙 (𝟙 (R' ⊗ A) ≫ (braid R' A ≫ (runitInv A ⊗ₘ 𝟙 R') ≫ ((𝟙 A ⊗ₘ c') ⊗ₘ 𝟙 R'))) ⊗≫ θ ⊗≫
      𝟙 ((((𝟙 R' ⊗ₘ runitInv A) ≫ (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (unitObj B)))) ≫ braid R' (A ⊗ unitObj B)) ≫
        ((𝟙 A ⊗ₘ c') ⊗ₘ 𝟙 R'))) e
  beta_reduce at e'
  simp only [compNat_hom, sourcePassBack, sourcePassNatSqBack, sourcePassNatSqMid, bicategoricalIsoComp, Iso.trans_hom,
    Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine Eq.trans ?_ (e'.trans ?_) <;> bicategory

end BraidedMonoidalBicategory

end Cattrace
