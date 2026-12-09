import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The swap of the scalar box is natural in the scalar

One proposition and three theorems, proved, no `sorry` (proved by SHEAF G4 hand RF, 2026-12-02). For a 0-cell `X` and a scalar
`s : I ⟶ I`, the swap `bigSqBoxSwap X s : R•_X ⊙ (U_X ⊗ s) ⊙ R_X ≅ L•_X ⊙ (s ⊗ U_X) ⊙ L_X`
(`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`) carries the right scalar box to the left one; `I` is the unit 0-cell, `U` an
identity 1-cell, `R`, `L` the unitors, `R•`, `L•` their adjoint inverses, `b` the braiding.

* `bigSqBoxSwap_hom_eq X s` — the swap with its three cells in a row: `runitInv_iso_lunitInv_braidUnit X : R•_X ≅ L•_X ⊙ b_{I,X}`, the
  pseudonaturality cell `braidNat s (𝟙 X)` of the braiding, inverted, and `braidUnitUIso X : b_{I,X} ⊙ R_X ≅ L_X`.
* `BigSqBoxSwapNatural X σ` (a proposition), for a 2-cell `σ : s ⟶ s'` of scalars — `σ` in the right box followed by the swap at `s'`
  equals the swap at `s` followed by `σ` in the left box.
* `bigSqBoxSwap_natural X σ : BigSqBoxSwapNatural X σ`.
* `threeCellSwap_natural_middle_abs` — a formal lemma over an arbitrary bicategory (Mathlib only): a paste of three cells `u1`, `n`, `u3` is natural in
  its middle cell when the two outer cells stay the same; two interchanges (`whisker_exchange`).

**The class.** The statements about the swap bind `SymmetricMonoidalBicategoryWeak`.

**Proof.** The first and the third cell of the swap do not involve the scalar and pass `σ` by interchange; the middle cell is natural
in the 2-cell of its first argument by the landed `braidNat_natural_inv` (`Cattrace.Bicategory.Monoidal.BraidingNaturality`) at
`σ`, `𝟙 (𝟙 X)`.

**Source.** No document states it. `bigSqBoxSwap_natural` is used in `Cattrace.Paper.UmbraSquareBWeak.Leaves.OpenLoSourceSlot`,
`bigSqBoxSwap_hom_eq` in a later module of the scalar-tail ladders.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-- The naturality of a three-cell swap in its middle cell (any bicategory): if the middle cells `n`, `n'` are intertwined by `m`, `m2`
(`hn`), the swaps `SW`, `SW'` built from them and the SAME outer cells `u1`, `u3` are intertwined: two interchanges
(`whisker_exchange`) and `hn`. -/
theorem threeCellSwap_natural_middle_abs {B' : Type u} [Bicategory.{w, v} B'] {x xi ia : B'}
    {Ri : x ⟶ xi} {Li : x ⟶ ia} {bb : ia ⟶ xi} {R : xi ⟶ x} {L : ia ⟶ x} {ts ts' : xi ⟶ xi} {us us' : ia ⟶ ia}
    (u1 : Ri ⟶ Li ≫ bb) (n : bb ≫ ts ⟶ us ≫ bb) (n' : bb ≫ ts' ⟶ us' ≫ bb) (u3 : bb ≫ R ⟶ L)
    (m : ts ⟶ ts') (m2 : us ⟶ us') (hn : bb ◁ m ≫ n' = n ≫ m2 ▷ bb)
    (SW : Ri ≫ (ts ≫ R) ⟶ Li ≫ (us ≫ L)) (SW' : Ri ≫ (ts' ≫ R) ⟶ Li ≫ (us' ≫ L))
    (hSW : SW = u1 ▷ (ts ≫ R) ⊗≫ Li ◁ (n ▷ R) ⊗≫ Li ◁ (us ◁ u3) ⊗≫ 𝟙 (Li ≫ (us ≫ L)))
    (hSW' : SW' = u1 ▷ (ts' ≫ R) ⊗≫ Li ◁ (n' ▷ R) ⊗≫ Li ◁ (us' ◁ u3) ⊗≫ 𝟙 (Li ≫ (us' ≫ L))) :
    Ri ◁ (m ▷ R) ≫ SW' = SW ≫ Li ◁ (m2 ▷ L) := by
  subst hSW hSW'
  calc _ = 𝟙 _ ⊗≫ (Ri ◁ (m ▷ R) ≫ u1 ▷ (ts' ≫ R)) ⊗≫ Li ◁ (n' ▷ R) ⊗≫ Li ◁ (us' ◁ u3) ⊗≫ 𝟙 (Li ≫ (us' ≫ L)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (u1 ▷ (ts ≫ R) ≫ (Li ≫ bb) ◁ (m ▷ R)) ⊗≫ Li ◁ (n' ▷ R) ⊗≫ Li ◁ (us' ◁ u3) ⊗≫ 𝟙 (Li ≫ (us' ≫ L)) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ u1 ▷ (ts ≫ R) ⊗≫ Li ◁ ((bb ◁ m ≫ n') ▷ R) ⊗≫ Li ◁ (us' ◁ u3) ⊗≫ 𝟙 (Li ≫ (us' ≫ L)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ u1 ▷ (ts ≫ R) ⊗≫ Li ◁ (n ▷ R) ⊗≫ Li ◁ (m2 ▷ (bb ≫ R) ≫ us' ◁ u3) ⊗≫ 𝟙 (Li ≫ (us' ≫ L)) := by
        rw [hn]
        bicategory
    _ = 𝟙 _ ⊗≫ u1 ▷ (ts ≫ R) ⊗≫ Li ◁ (n ▷ R) ⊗≫ Li ◁ (us ◁ u3 ≫ m2 ▷ L) ⊗≫ 𝟙 (Li ≫ (us' ≫ L)) := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **`bigSqBoxSwap` is natural in the scalar** (a proposition; raw, no datum; `σ : s ⟹ s'` any 2-cell of scalars):
`[σ] ; ℓ_{s'} = ℓ_s ; (L• ◁ (σ ⊗ 1) ▷ L)`, 2-cells `R•(U ⊗ s)R ⟹ L•(s' ⊗ U)L`, `[σ] = R• ◁ (1 ⊗ σ) ▷ R` (the text of
`bigSqBoxMapIso` on a 2-cell). Proof in words: the first and the third cell of `ℓ` (`R• ≅ L• ⊙ b_{I,X}`, `b_{I,X} ⊙ R ≅ L`) do not see the
scalar and commute with `σ` by the interchange law; the middle cell `braidNat s (𝟙 X)⁻¹` is natural in the 2-cell of its first argument
(the landed `braidNat_natural_inv`). -/
def BigSqBoxSwapNatural (X : B) {s s' : unitObj B ⟶ unitObj B} (σ : s ⟶ s') : Prop :=
  runitInv X ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ σ) ▷ runit X) ≫ (bigSqBoxSwap X s').hom =
    (bigSqBoxSwap X s).hom ≫ lunitInv X ◁ ((tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 X)) ▷ lunit X)

/-- `bigSqBoxSwap`, with its three cells in a row (the definition, the coherence isomorphisms of `≪⊗≫` made explicit by `⊗≫`). -/
theorem bigSqBoxSwap_hom_eq (X : B) (s : unitObj B ⟶ unitObj B) :
    (bigSqBoxSwap X s).hom =
      (runitInv_iso_lunitInv_braidUnit X).hom ▷ ((𝟙 X ⊗ₘ s) ≫ runit X) ⊗≫
        lunitInv X ◁ ((braidNat s (𝟙 X)).inv ▷ runit X) ⊗≫
        lunitInv X ◁ ((s ⊗ₘ 𝟙 X) ◁ (braidUnitUIso X).hom) ⊗≫ 𝟙 (lunitInv X ≫ ((s ⊗ₘ 𝟙 X) ≫ lunit X)) := by
  simp only [bigSqBoxSwap, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.refl_hom]
  bicategory

/-- `BigSqBoxSwapNatural X σ` holds for every 0-cell `X` and every 2-cell `σ` of scalars. Steps: `bigSqBoxSwap_hom_eq`, the landed
`braidNat_natural_inv σ (𝟙 (𝟙 X))`, two interchanges (`threeCellSwap_natural_middle_abs`). -/
theorem bigSqBoxSwap_natural (X : B) {s s' : unitObj B ⟶ unitObj B} (σ : s ⟶ s') : BigSqBoxSwapNatural X σ :=
  threeCellSwap_natural_middle_abs (runitInv_iso_lunitInv_braidUnit X).hom (braidNat s (𝟙 X)).inv (braidNat s' (𝟙 X)).inv
    (braidUnitUIso X).hom ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ σ)) ((tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 X)))
    (braidNat_natural_inv σ (𝟙 (𝟙 X))) (bigSqBoxSwap X s).hom (bigSqBoxSwap X s').hom
    (bigSqBoxSwap_hom_eq X s) (bigSqBoxSwap_hom_eq X s')

end TwoDualizableData

end Cattrace
