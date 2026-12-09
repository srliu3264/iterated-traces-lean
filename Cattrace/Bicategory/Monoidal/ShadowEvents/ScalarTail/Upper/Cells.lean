import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# A scalar at the head of a source: the generic cells that take it out to the left

Five definitions of 2-isomorphisms, no theorem (typed by SHEAF G4 hand N3B, 2026-12-02). Generic: 0-cells and 1-cells of a fully
weak monoidal bicategory (the class `MonoidalBicategoryWeak`), no shadow datum.

A SCALAR is a 1-cell `s : I ⟶ I` of the unit 0-cell. `R_X = runit X`, `R•_X = runitInv X` its adjoint inverse
(`Cattrace.Bicategory.Monoidal.Struct`), `U_X` the identity 1-cell, and `[s] = scalarBox s = R•_X ≫ ((U_X ⊗ s) ≫ R_X) : X ⟶ X` the scalar box of `s` at `X`
(`Cattrace.Bicategory.Monoidal.ScalarBox`). When the source `c : I ⟶ X` of a word is headed by a scalar, `s ≫ c`, the cells of this
module carry `s` to the LEFT end of the word.

* `boxOfRunitInv X s : R•_X ≫ (U_X ⊗ s) ≅ [s] ≫ R•_X` — the bare scalar block behind `R•_X` read as a scalar box in front of it:
  the unit `rUnit X : 𝟙 ≅ R_X ≫ R•_X` (`Cattrace.Bicategory.Monoidal.ScalarBox`) is inserted behind the block.
* `scalarRunitInvFst s : R•_I ≫ (s ⊗ U_I) ≅ s ≫ R•_I` — the pseudonaturality 2-cell of `R•` at `s`, inverted
  (`runitInvNaturality`, `Cattrace.Bicategory.Monoidal.NecklaceMoves`).
* `scalarRunitInvSnd s : R•_I ≫ (U_I ⊗ s) ≅ s ≫ R•_I` — `boxOfRunitInv I s`, then `scalarBoxUnit s : [s] ≅ s` on the unit 0-cell
  (`Cattrace.Bicategory.Monoidal.ScalarBox`), whiskered by `R•_I`.
* `sourceHeadFst c g s : R•_I ≫ ((s ≫ c) ⊗ g) ≅ s ≫ (R•_I ≫ (c ⊗ g))` — the scalar head of the FIRST of two sources: the inverse
  of the tensorator `tensorIdCompRight g s c : (s ⊗ U_I) ≫ (c ⊗ g) ≅ (s ≫ c) ⊗ g`, then `scalarRunitInvFst s`.
* `sourceHeadSnd g c s : R•_I ≫ (g ⊗ (s ≫ c)) ≅ s ≫ (R•_I ≫ (g ⊗ c))` — the scalar head of the SECOND of two sources: the inverse
  of the tensorator `tensorIdCompLeft g s c : (U_I ⊗ s) ≫ (g ⊗ c) ≅ g ⊗ (s ≫ c)`, then `scalarRunitInvSnd s`.

`tensorIdCompRight` and `tensorIdCompLeft` are defined in `Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells`.

**The consumers.** The carriers `neckHead` (from `sourceHeadFst`) and `neckHeadSwap` (from `sourceHeadSnd`) of
`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Stage`: the scalar head of a source event taken out of the mirrored necklace. That
module states the scalar-head square of the upper rotation, the ladder that the declaration docstrings of its modules
call N3°.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The bare scalar block behind `R•_X` read as a scalar box in front of it: `R•_X ≫ (U_X ⊗ s) ≅ [s] ≫ R•_X`, by the unit of `R ⊣ R•`
at `X`. -/
def boxOfRunitInv (X : B) (s : unitObj B ⟶ unitObj B) :
    runitInv X ≫ (𝟙 X ⊗ₘ s) ≅ scalarBox s ≫ runitInv X :=
  (ρ_ _).symm ≪≫ whiskerLeftIso (runitInv X ≫ (𝟙 X ⊗ₘ s)) (rUnit X) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (α_ (runitInv X) (𝟙 X ⊗ₘ s) (runit X)) (runitInv X)

/-- A scalar in the first tensor factor behind `R•_I` leaves to the left: `R•_I ≫ (s ⊗ U_I) ≅ s ≫ R•_I`, the pseudonaturality of `R•`
at `s`. -/
def scalarRunitInvFst (s : unitObj B ⟶ unitObj B) :
    runitInv (unitObj B) ≫ (s ⊗ₘ 𝟙 (unitObj B)) ≅ s ≫ runitInv (unitObj B) :=
  (runitInvNaturality s).symm

/-- A scalar in the second tensor factor behind `R•_I` leaves to the left: `R•_I ≫ (U_I ⊗ s) ≅ s ≫ R•_I` — the box in front of `R•_I`
(`boxOfRunitInv`), then `Cattrace.ScalarBox.scalarBoxUnit`. -/
def scalarRunitInvSnd (s : unitObj B ⟶ unitObj B) :
    runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s) ≅ s ≫ runitInv (unitObj B) :=
  boxOfRunitInv (unitObj B) s ≪≫ whiskerRightIso (scalarBoxUnit s) (runitInv (unitObj B))

variable {X Y : B}

/-- The scalar head of the FIRST of two sources under `R•_I`, taken out to the left: the tensorator
`(s ⊗ U_I) ≫ (c ⊗ g) ≅ (s ≫ c) ⊗ g` (`tensorIdCompRight`), then `scalarRunitInvFst s`. -/
def sourceHeadFst (c : unitObj B ⟶ X) (g : unitObj B ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    runitInv (unitObj B) ≫ ((s ≫ c) ⊗ₘ g) ≅ s ≫ (runitInv (unitObj B) ≫ (c ⊗ₘ g)) :=
  whiskerLeftIso (runitInv (unitObj B)) (tensorIdCompRight g s c).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (scalarRunitInvFst s) (c ⊗ₘ g) ≪≫ α_ _ _ _

/-- The scalar head of the SECOND of two sources under `R•_I`, taken out to the left: the tensorator
`(U_I ⊗ s) ≫ (g ⊗ c) ≅ g ⊗ (s ≫ c)` (`tensorIdCompLeft`), then `scalarRunitInvSnd s`. -/
def sourceHeadSnd (g : unitObj B ⟶ Y) (c : unitObj B ⟶ X) (s : unitObj B ⟶ unitObj B) :
    runitInv (unitObj B) ≫ (g ⊗ₘ (s ≫ c)) ≅ s ≫ (runitInv (unitObj B) ≫ (g ⊗ₘ c)) :=
  whiskerLeftIso (runitInv (unitObj B)) (tensorIdCompLeft g s c).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (scalarRunitInvSnd s) (g ⊗ₘ c) ≪≫ α_ _ _ _

end Cattrace.MonoidalBicategory
