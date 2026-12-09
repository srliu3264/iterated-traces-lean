import Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence

/-!
# The left scalar box: a scalar read to the left of a strand, and its structure cells

Twelve definitions, no theorem (typed by SHEAF G4 hand N3C, 2026-12-02). `I` is the unit 0-cell, `U_X` the identity 1-cell, `L_X` the left
unitor (`lunit X`), `L•_X` its adjoint inverse (`lunitInv X`). A scalar `s : I ⟶ I` is read to the LEFT of a strand `X` as the left scalar box

  `scalarBoxL s = L•_X ⊙ (s ⊗ U_X) ⊙ L_X : X ⟶ X`,

the mirror of the right scalar box `Cattrace.ScalarBox.scalarBox s = R•_X ⊙ (U_X ⊗ s) ⊙ R_X` (`Cattrace.Bicategory.Monoidal.ScalarBox`). No shadow
datum, no event and no triangle 2-cell occurs in this module.

The box and its structure cells (2-isomorphisms; the left twins of `Cattrace.ScalarBox.rUnit`, `Cattrace.ScalarBox.rCounit`, `Cattrace.ScalarBox.scalarBoxNat`, `Cattrace.ScalarBox.scalarBoxUnit`,
`Cattrace.ScalarBox.scalarBoxTensorLeft` and `Cattrace.ScalarBox.zigScalar` (`Cattrace.Bicategory.Monoidal.ScalarBox`)):
* `lUnit X : 1 ≅ L_X ⊙ L•_X` and `lCounit X : L•_X ⊙ L_X ≅ 1` — the unit and the counit of the adjoint equivalence `lunitEquiv` at `X`,
  with their types stated on `lunit`, `lunitInv`;
* `scalarBoxLNat g s : scalarBoxL s ⊙ g ≅ g ⊙ scalarBoxL s` for a 1-cell `g : X ⟶ Y` — the left box is central: the inverse of `lunitNat g`,
  the inverse of the interchange `blockInterchange s g` of `s ⊗ U` with `U ⊗ g`, the inverse of `lunitInvNaturality g`;
* `scalarBoxLUnit s : scalarBoxL_I s ≅ s` — on the unit 0-cell the box is the scalar: `scalarLunitFst s : (s ⊗ U_I) ⊙ L_I ≅ L_I ⊙ s`, then
  the counit `lCounit I`;
* `scalarBoxLTensorRight X Y s : scalarBoxL_X s ⊗ U_Y ≅ scalarBoxL_{X ⊗ Y} s` — the scalar stands to the left of both strands: two inverse
  tensorators `tensorRightComp`, `lunitInvTensor X Y`, the inverse of `assocInvNat s U_X U_Y`, `leftTwoUnitorAssocInv X Y`, the unit
  constraint `tensorIdRight s X Y`;
* `zigScalarHead c e s : Z(s ⊙ c, e) ≅ scalarBoxL s ⊙ Z(c, e)` for `c : I ⟶ A ⊗ A'`, `e : A' ⊗ A ⟶ I`, where `Z(c, e)` is the zigzag 1-cell
  `triangleOneCell c e : A ⟶ A` — the lower zigzag at a scalar-headed source: the inverse tensorator `tensorRightComp s c A` and the unit
  `lUnit A`.

The source cells with `L•` (the left twins of `boxOfRunitInv`, `scalarRunitInvSnd`, `scalarRunitInvFst`, `sourceHeadFst` and `sourceHeadSnd`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Cells`), which are stated with `R•`):
* `boxOfLunitInv X s : L•_X ⊙ (s ⊗ U_X) ≅ scalarBoxL s ⊙ L•_X` — by the unit `lUnit X`;
* `scalarLunitInvFst s : L•_I ⊙ (s ⊗ U_I) ≅ s ⊙ L•_I` — `boxOfLunitInv I s`, then `scalarBoxLUnit s`;
* `scalarLunitInvSnd s : L•_I ⊙ (U_I ⊗ s) ≅ s ⊙ L•_I` — the inverse of `lunitInvNaturality s`;
* `sourceHeadLFst c g s : L•_I ⊙ ((s ⊙ c) ⊗ g) ≅ s ⊙ (L•_I ⊙ (c ⊗ g))` — the scalar head of the FIRST of two sources `c : I ⟶ X`,
  `g : I ⟶ Y` taken out to the left: the inverse of `tensorIdCompRight g s c`, then `scalarLunitInvFst s`;
* `sourceHeadLSnd g c s : L•_I ⊙ (g ⊗ (s ⊙ c)) ≅ s ⊙ (L•_I ⊙ (g ⊗ c))` — the same for the SECOND source: the inverse of
  `tensorIdCompLeft g s c`, then `scalarLunitInvSnd s`.

**The class.** All twelve are typed over `MonoidalBicategoryWeak`; no braiding occurs.

**The cells used.** `lunit`, `lunitInv`, `lunitEquiv`, `lunitNat`, `assocInvNat`, `tensorRightComp` and `tensorIdRight`
(`Cattrace.Bicategory.Monoidal.Struct`); `blockInterchange` and `lunitInvTensor` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`);
`lunitInvNaturality` (`Cattrace.Bicategory.Monoidal.NecklaceMoves`); `leftTwoUnitorAssocInv`
(`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`); `tensorIdCompRight` and `tensorIdCompLeft`
(`Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells`); `scalarLunitFst` (`Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The LEFT scalar box `L•_X ⊙ (s ⊗ U_X) ⊙ L_X : X ⟶ X` of a scalar `s : I ⟶ I`: the scalar read to the left of the strand (the mirror
of `Cattrace.ScalarBox.scalarBox s = R•_X ⊙ (U_X ⊗ s) ⊙ R_X`). -/
abbrev scalarBoxL {X : B} (s : unitObj B ⟶ unitObj B) : X ⟶ X :=
  lunitInv X ≫ ((s ⊗ₘ 𝟙 X) ≫ lunit X)

/-- The unit of `L` at `X`, with its type stated on `lunit`, `lunitInv`: `1 ≅ L_X ⊙ L•_X` (the mirror of `Cattrace.ScalarBox.rUnit`). -/
def lUnit (X : B) : 𝟙 (unitObj B ⊗ X) ≅ lunit X ≫ lunitInv X := Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) X

/-- The counit of `L` at `X`, with its type stated on `lunitInv`, `lunit`: `L•_X ⊙ L_X ≅ 1` (the mirror of `Cattrace.ScalarBox.rCounit`). -/
def lCounit (X : B) : lunitInv X ≫ lunit X ≅ 𝟙 X := Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) X

/-- The left scalar box is central: `scalarBoxL s ⊙ g ≅ g ⊙ scalarBoxL s` for every 1-cell `g : X ⟶ Y` — the pseudonaturality of `L`
at `g` (inverted), the interchange of `s ⊗ U` with `U ⊗ g`, the pseudonaturality of `L•` at `g` (inverted). -/
def scalarBoxLNat {X Y : B} (g : X ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    scalarBoxL s ≫ g ≅ g ≫ scalarBoxL s :=
  Iso.refl ((lunitInv X ≫ ((s ⊗ₘ 𝟙 X) ≫ lunit X)) ≫ g) ≪⊗≫
    whiskerLeftIso (lunitInv X) (whiskerLeftIso (s ⊗ₘ 𝟙 X) (lunitNat g).symm) ≪⊗≫
    whiskerLeftIso (lunitInv X) (whiskerRightIso (blockInterchange s g).symm (lunit Y)) ≪⊗≫
    whiskerRightIso (lunitInvNaturality g).symm ((s ⊗ₘ 𝟙 Y) ≫ lunit Y) ≪⊗≫
    Iso.refl (g ≫ (lunitInv Y ≫ ((s ⊗ₘ 𝟙 Y) ≫ lunit Y)))

/-- On the unit 0-cell the left scalar box is the scalar: `L•_I ⊙ (s ⊗ U_I) ⊙ L_I ≅ s` — `scalarLunitFst s : (s ⊗ U_I) ⊙ L_I ≅ L_I ⊙ s`
(`υ_I`, the pseudonaturality of `R` at `s`, `υ_I⁻¹`), then the counit of `L_I`. -/
def scalarBoxLUnit (s : unitObj B ⟶ unitObj B) : scalarBoxL (X := unitObj B) s ≅ s :=
  whiskerLeftIso (lunitInv (unitObj B)) (scalarLunitFst s) ≪⊗≫
    whiskerRightIso (lCounit (unitObj B)) s ≪⊗≫
    Iso.refl s

/-- The left scalar box under `− ⊗ U_Y`: `scalarBoxL_X s ⊗ U_Y ≅ scalarBoxL_{X ⊗ Y} s` (the scalar stands to the left of both
strands) — the two tensorators, Stay's `λ` for `L•` (`lunitInvTensor`), the pseudonaturality of `a•` at `(s, U_X, U_Y)`, Stay's `λ`
for `L` (`leftTwoUnitorAssocInv`), the unit constraint of `⊗`. -/
def scalarBoxLTensorRight (X Y : B) (s : unitObj B ⟶ unitObj B) :
    scalarBoxL (X := X) s ⊗ₘ 𝟙 Y ≅ scalarBoxL (X := X ⊗ Y) s :=
  (tensorRightComp (lunitInv X) ((s ⊗ₘ 𝟙 X) ≫ lunit X) Y).symm ≪≫
    whiskerLeftIso (lunitInv X ⊗ₘ 𝟙 Y) (tensorRightComp (s ⊗ₘ 𝟙 X) (lunit X) Y).symm ≪⊗≫
    whiskerRightIso (lunitInvTensor X Y) (((s ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ (lunit X ⊗ₘ 𝟙 Y)) ≪⊗≫
    whiskerLeftIso (lunitInv (X ⊗ Y))
      (whiskerRightIso (assocInvNat s (𝟙 X) (𝟙 Y)).symm (lunit X ⊗ₘ 𝟙 Y)) ≪⊗≫
    whiskerLeftIso (lunitInv (X ⊗ Y))
      (whiskerLeftIso (s ⊗ₘ (𝟙 X ⊗ₘ 𝟙 Y)) (leftTwoUnitorAssocInv X Y)) ≪⊗≫
    whiskerLeftIso (lunitInv (X ⊗ Y)) (whiskerRightIso (tensorIdRight s X Y) (lunit (X ⊗ Y))) ≪⊗≫
    Iso.refl (lunitInv (X ⊗ Y) ≫ ((s ⊗ₘ 𝟙 (X ⊗ Y)) ≫ lunit (X ⊗ Y)))

/-- The lower zigzag at a scalar-headed source: `Z(s ⊙ c, e) ≅ L•(s ⊗ U)L ⊙ Z(c, e)` — the tensorator `tensorRightComp s c A` and the
unit `1 ≅ L ⊙ L•` (the left mirror of `Cattrace.ScalarBox.zigScalar`). -/
def zigScalarHead {A A' : B} (c : unitObj B ⟶ A ⊗ A') (e : A' ⊗ A ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    triangleOneCell (s ≫ c) e ≅ scalarBoxL (X := A) s ≫ triangleOneCell c e :=
  whiskerLeftIso (lunitInv A)
      (whiskerRightIso (tensorRightComp s c A).symm (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A)) ≪⊗≫
    whiskerLeftIso (lunitInv A) (whiskerLeftIso (s ⊗ₘ 𝟙 A)
      (whiskerRightIso (lUnit A) ((c ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A))) ≪⊗≫
    Iso.refl ((lunitInv A ≫ ((s ⊗ₘ 𝟙 A) ≫ lunit A)) ≫
      (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A))

/-! ### The source cells with `L•` (names parallel to those of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Cells`, which holds the `R•` ones) -/

/-- The bare scalar block behind `L•_X` read as a left scalar box in front of it: `L•_X ≫ (s ⊗ U_X) ≅ scalarBoxL s ≫ L•_X`, by the unit
of `L ⊣ L•` at `X` (the `L`-twin of `boxOfRunitInv`). -/
def boxOfLunitInv (X : B) (s : unitObj B ⟶ unitObj B) :
    lunitInv X ≫ (s ⊗ₘ 𝟙 X) ≅ scalarBoxL s ≫ lunitInv X :=
  (ρ_ _).symm ≪≫ whiskerLeftIso (lunitInv X ≫ (s ⊗ₘ 𝟙 X)) (lUnit X) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (α_ (lunitInv X) (s ⊗ₘ 𝟙 X) (lunit X)) (lunitInv X)

/-- A scalar in the FIRST tensor factor behind `L•_I` leaves to the left: `L•_I ≫ (s ⊗ U_I) ≅ s ≫ L•_I` — the left box in front of
`L•_I` (`boxOfLunitInv`), then `scalarBoxLUnit` (the `L`-twin of `scalarRunitInvSnd`). -/
def scalarLunitInvFst (s : unitObj B ⟶ unitObj B) :
    lunitInv (unitObj B) ≫ (s ⊗ₘ 𝟙 (unitObj B)) ≅ s ≫ lunitInv (unitObj B) :=
  boxOfLunitInv (unitObj B) s ≪≫ whiskerRightIso (scalarBoxLUnit s) (lunitInv (unitObj B))

/-- A scalar in the SECOND tensor factor behind `L•_I` leaves to the left: `L•_I ≫ (U_I ⊗ s) ≅ s ≫ L•_I`, the pseudonaturality of `L•`
at `s` (the `L`-twin of `scalarRunitInvFst`). -/
def scalarLunitInvSnd (s : unitObj B ⟶ unitObj B) :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s) ≅ s ≫ lunitInv (unitObj B) :=
  (lunitInvNaturality s).symm

variable {X Y : B}

/-- The scalar head of the FIRST of two sources under `L•_I`, taken out to the left: the tensorator
`(s ⊗ U_I) ≫ (c ⊗ g) ≅ (s ≫ c) ⊗ g` (`tensorIdCompRight`), then `scalarLunitInvFst s`. -/
def sourceHeadLFst (c : unitObj B ⟶ X) (g : unitObj B ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    lunitInv (unitObj B) ≫ ((s ≫ c) ⊗ₘ g) ≅ s ≫ (lunitInv (unitObj B) ≫ (c ⊗ₘ g)) :=
  whiskerLeftIso (lunitInv (unitObj B)) (tensorIdCompRight g s c).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (scalarLunitInvFst s) (c ⊗ₘ g) ≪≫ α_ _ _ _

/-- The scalar head of the SECOND of two sources under `L•_I`, taken out to the left: the tensorator
`(U_I ⊗ s) ≫ (g ⊗ c) ≅ g ⊗ (s ≫ c)` (`tensorIdCompLeft`), then `scalarLunitInvSnd s`. -/
def sourceHeadLSnd (g : unitObj B ⟶ Y) (c : unitObj B ⟶ X) (s : unitObj B ⟶ unitObj B) :
    lunitInv (unitObj B) ≫ (g ⊗ₘ (s ≫ c)) ≅ s ≫ (lunitInv (unitObj B) ≫ (g ⊗ₘ c)) :=
  whiskerLeftIso (lunitInv (unitObj B)) (tensorIdCompLeft g s c).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (scalarLunitInvSnd s) (g ⊗ₘ c) ≪≫ α_ _ _ _

end Cattrace.MonoidalBicategory
