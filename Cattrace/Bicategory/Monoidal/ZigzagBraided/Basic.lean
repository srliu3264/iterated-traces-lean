import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic

/-!
# The upper zigzag of a pair of events is the lower zigzag of the braided pair

For 1-cells `c : I ⟶ A' ⊗ A` and `e : A ⊗ A' ⟶ I` of a symmetric monoidal bicategory (arbitrary 1-cells of these types: no dual pair,
no triangle 2-cell), this module defines a 2-isomorphism

`ζ_{c,e} = zigzagBraided c e : Z°(c, e) ≅ Z(c ≫ b′, b′ ≫ e)`,  `b′ = b_{A',A}`,

from the upper zigzag `Z°(c, e) = R•_A ≫ (U_A ⊗ c) ≫ a•_{A,A',A} ≫ (e ⊗ U_A) ≫ L_A` (`triangleOneCellDual c e`) to the lower zigzag
`Z(ĉ, ê) = L•_A ≫ (ĉ ⊗ U_A) ≫ a_{A,A',A} ≫ (U_A ⊗ ê) ≫ R_A` (`triangleOneCell ĉ ê`; both 1-cells are landed,
`Cattrace.Bicategory.Monoidal.Dualizable`) of the pair composed with the braiding, and proves that it is natural in each of the two
events. Typed over `[SymmetricMonoidalBicategoryWeak B]`, in the namespace `Cattrace.ZigzagBraided` (typed and proved by SHEAF G4 hand DT, 2026-12-02).

Notation: `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `L`, `L•`, `R`, `R•` the unitors and their adjoint
inverses, `U_A = 𝟙 A`, `ν` the syllepsis.

## The cells of `ζ`, in order along the word

1. `R•_A ≅ L•_A ≫ b_{I,A}` — the landed `runitInv_iso_lunitInv_braidUnit A` (`Cattrace.Bicategory.Monoidal.BraidingUnit`);
2. the strand past the source: `b_{I,A} ≫ (U_A ⊗ c) ≅ (c ⊗ U_A) ≫ b_{A'⊗A,A}` — the pseudonaturality cell `braidNat c (𝟙 A)` of `b`,
   backwards;
3. `Θ_{A',A,A}`, where `zbTheta X Y Z : b_{X⊗Y,Z} ≫ a•_{Z,X,Y} ≅ (b_{X,Y} ⊗ U_Z) ≫ a_{Y,X,Z} ≫ (U_Y ⊗ b_{X,Z}) ≫ b_{Y,Z⊗X}` is a cell
   of the braided structure alone: the hexagon cell `hexSVarFirst X Y Z` (`Cattrace.Bicategory.Monoidal.Weak.Braided`), the syllepsis
   under `− ⊗ U_Z` inserted in front (`zbSyllepsisRight X Y Z`: the tensorator, `ν_{X,Y} ⊗ 1`, the unit constraint), the hexagon
   `hexR Y X Z` solved along its last associator (`zbHexR Y X Z`: `varSrcLast` along `assocUnit X Z Y`), and the pseudonaturality
   cell `braidNat (𝟙 Y) (b_{X,Z})`, backwards;
4. the tensorator `(c ⊗ U_A) ≫ (b′ ⊗ U_A) ≅ (c ≫ b′) ⊗ U_A` (`tensorRightComp`);
5. the strand past the sink: `b_{A,A⊗A'} ≫ (e ⊗ U_A) ≅ (U_A ⊗ e) ≫ b_{A,I}` — `braidNat (𝟙 A) e`, backwards;
6. the tensorator `(U_A ⊗ b′) ≫ (U_A ⊗ e) ≅ U_A ⊗ (b′ ≫ e)` (`tensorLeftComp`);
7. `b_{A,I} ≫ L_A ≅ R_A` — the landed `braidUnitZetaIso A` (`Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`).

In the definition they are grouped into three factors: `zbSrc c` (cells 1, 2: the source half), `zbMid e` (cell 3, then
`zbSnk e` = cells 5, 7, the sink half, then cell 6; it does not see the source), and cell 4.

## Naturality

* `zbUpMapSrc`, `zbUpMapSnk`, `zbLoMapSrc`, `zbLoMapSnk` — the upper and the lower zigzag on a 2-cell of the source event and of
  the sink event (the 2-cell tensored with `U_A` and whiskered into the word).
* `ZigzagBraidedNaturalSrc γ e`, `ZigzagBraidedNaturalSnk c ε` — the two naturality statements, as propositions: for `γ : c ⟶ c'`,
  `Z°(γ, e) ; ζ_{c',e} = ζ_{c,e} ; Z(γ ▷ b′, b′ ≫ e)`; for `ε : e ⟶ e'`, `Z°(c, ε) ; ζ_{c,e'} = ζ_{c,e} ; Z(c ≫ b′, b′ ◁ ε)`.
* `zigzagBraided_natural_src`, `zigzagBraided_natural_snk` — their proofs, from `zbSrc_natural`, `zbSnk_natural` (the landed
  `braidNat_natural_inv`, `Cattrace.Bicategory.Monoidal.BraidingNaturality`, and one interchange each) and `zbMid_natural`, with the
  naturality of the two tensorators (the landed `tensorRightComp_natural_left`,
  `Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`; `DualPair.tensorLeftComp_natural_right`,
  `Cattrace.Bicategory.Monoidal.DualPairHomEquiv`) and the interchange law.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ZigzagBraided

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The syllepsis under `− ⊗ U_Z`: `(b_{X,Y} ⊗ U_Z) ⊙ (b_{Y,X} ⊗ U_Z) ≅ U_{(X⊗Y)⊗Z}` (the tensorator, `ν_{X,Y} ⊗ 1`, the unit constraint). -/
def zbSyllepsisRight (X Y Z : B) :
    (braid X Y ⊗ₘ 𝟙 Z) ≫ (braid Y X ⊗ₘ 𝟙 Z) ≅ 𝟙 ((X ⊗ Y) ⊗ Z) :=
  tensorRightComp (braid X Y) (braid Y X) Z ≪≫
    (tensorFun B).map₂Iso (Iso.prod (syllepsis X Y) (Iso.refl (𝟙 Z))) ≪≫ (tensorFun B).mapId (X ⊗ Y, Z)

/-- The hexagon `R` solved along its last associator: `a_{Y,X,Z} ⊙ b_{Y,X⊗Z} ≅ ((b_{Y,X} ⊗ U_Z) ⊙ a_{X,Y,Z} ⊙ (U_X ⊗ b_{Y,Z})) ⊙ a•_{X,Z,Y}`. -/
def zbHexR (Y X Z : B) :
    assoc Y X Z ≫ braid Y (X ⊗ Z) ≅
      ((braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z)) ≫ assocInv X Z Y :=
  varSrcLast (assocUnit X Z Y) (α_ (assoc Y X Z) (braid Y (X ⊗ Z)) (assoc X Z Y) ≪≫ hexR Y X Z)

/-- `Θ_{X,Y,Z}`: a pair `X ⊗ Y` braided past `Z` as one block, against the pair first swapped and then braided past `Z` strand by strand
from the other side: `b_{X⊗Y,Z} ⊙ a•_{Z,X,Y} ≅ (b_{X,Y} ⊗ U_Z) ⊙ a_{Y,X,Z} ⊙ (U_Y ⊗ b_{X,Z}) ⊙ b_{Y,Z⊗X}`
(the two hexagons, the syllepsis `ν_{X,Y}`, the pseudonaturality of `b` at `b_{X,Z}`). -/
def zbTheta (X Y Z : B) :
    braid (X ⊗ Y) Z ≫ assocInv Z X Y ≅
      (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ braid Y (Z ⊗ X) :=
  hexSVarFirst X Y Z ≪⊗≫
    whiskerRightIso (zbSyllepsisRight X Y Z).symm
      (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ≪⊗≫
    whiskerLeftIso (braid X Y ⊗ₘ 𝟙 Z) (whiskerRightIso (zbHexR Y X Z).symm (braid X Z ⊗ₘ 𝟙 Y)) ≪⊗≫
    whiskerLeftIso ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) (braidNat (𝟙 Y) (braid X Z)).symm ≪⊗≫
    Iso.refl ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ braid Y (Z ⊗ X))

variable {A A' : B}

/-- The source half: the strand past the source `c`: `R•_A ⊙ (U_A ⊗ c) ≅ L•_A ⊙ ((c ⊗ U_A) ⊙ b_{A'⊗A,A})` (`R• ≅ L• ⊙ b_{I,A}`, the
pseudonaturality of `b` at `(c, U_A)`). -/
def zbSrc (c : unitObj B ⟶ A' ⊗ A) :
    runitInv A ≫ (𝟙 A ⊗ₘ c) ≅ lunitInv A ≫ ((c ⊗ₘ 𝟙 A) ≫ braid (A' ⊗ A) A) :=
  whiskerRightIso (runitInv_iso_lunitInv_braidUnit A) (𝟙 A ⊗ₘ c) ≪≫
    α_ (lunitInv A) (braid (unitObj B) A) (𝟙 A ⊗ₘ c) ≪≫ whiskerLeftIso (lunitInv A) (braidNat c (𝟙 A)).symm

/-- The sink half: the strand past the sink `e`: `b_{A,A⊗A'} ⊙ ((e ⊗ U_A) ⊙ L_A) ≅ (U_A ⊗ e) ⊙ R_A` (the pseudonaturality of `b` at
`(U_A, e)`, `b_{A,I} ⊙ L ≅ R`). -/
def zbSnk (e : A ⊗ A' ⟶ unitObj B) :
    braid A (A ⊗ A') ≫ ((e ⊗ₘ 𝟙 A) ≫ lunit A) ≅ (𝟙 A ⊗ₘ e) ≫ runit A :=
  (α_ (braid A (A ⊗ A')) (e ⊗ₘ 𝟙 A) (lunit A)).symm ≪≫ whiskerRightIso (braidNat (𝟙 A) e).symm (lunit A) ≪≫
    α_ (𝟙 A ⊗ₘ e) (braid A (unitObj B)) (lunit A) ≪≫ whiskerLeftIso (𝟙 A ⊗ₘ e) (braidUnitZetaIso A)

/-- The middle and the sink: `b_{A'⊗A,A} ⊙ (a• ⊙ (e ⊗ U_A) ⊙ L_A) ≅ (b′ ⊗ U_A) ⊙ (a ⊙ (U_A ⊗ (b′ ⊙ e)) ⊙ R_A)` — `Θ_{A',A,A}`, the sink half,
the tensorator at `(b′, e)`. It does not see the source. -/
def zbMid (e : A ⊗ A' ⟶ unitObj B) :
    braid (A' ⊗ A) A ≫ (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A) ≅
      (braid A' A ⊗ₘ 𝟙 A) ≫ (assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e)) ≫ runit A) :=
  Iso.refl (braid (A' ⊗ A) A ≫ (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A)) ≪⊗≫
    whiskerRightIso (zbTheta A' A A) ((e ⊗ₘ 𝟙 A) ≫ lunit A) ≪⊗≫
    whiskerLeftIso ((braid A' A ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ braid A' A)) (zbSnk e) ≪⊗≫
    whiskerLeftIso ((braid A' A ⊗ₘ 𝟙 A) ≫ assoc A A' A) (whiskerRightIso (tensorLeftComp A (braid A' A) e) (runit A)) ≪⊗≫
    Iso.refl ((braid A' A ⊗ₘ 𝟙 A) ≫ (assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e)) ≫ runit A))

/-- **ζ**: the upper zigzag of the pair `(c, e)` is the lower zigzag of the braided pair `(c ⊙ b′, b′ ⊙ e)`: the source half, the middle
with the sink half, the tensorator at `(c, b′)`. Raw events; structural (no triangle 2-cell exists in its signature). -/
def zigzagBraided (c : unitObj B ⟶ A' ⊗ A) (e : A ⊗ A' ⟶ unitObj B) :
    MonoidalBicategory.triangleOneCellDual (A := A') (A' := A) c e ≅
      MonoidalBicategory.triangleOneCell (c ≫ braid A' A) (braid A' A ≫ e) :=
  Iso.refl (runitInv A ≫ (𝟙 A ⊗ₘ c) ≫ assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A) ≪⊗≫
    whiskerRightIso (zbSrc c) (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A) ≪⊗≫
    whiskerLeftIso (lunitInv A ≫ (c ⊗ₘ 𝟙 A)) (zbMid e) ≪⊗≫
    whiskerLeftIso (lunitInv A)
      (whiskerRightIso (tensorRightComp c (braid A' A) A) (assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e)) ≫ runit A)) ≪⊗≫
    Iso.refl (lunitInv A ≫ ((c ≫ braid A' A) ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e)) ≫ runit A)

/-! ### The zigzags on 2-cells of the events, and the naturality of ζ (statements) -/

/-- The upper zigzag on a 2-cell of its source: `R• ◁ ((U_A ⊗ γ) ▷ (a• ⊙ (e ⊗ U_A) ⊙ L))`. -/
def zbUpMapSrc {c c' : unitObj B ⟶ A' ⊗ A} (γ : c ⟶ c') (e : A ⊗ A' ⟶ unitObj B) :
    MonoidalBicategory.triangleOneCellDual (A := A') (A' := A) c e ⟶
      MonoidalBicategory.triangleOneCellDual (A := A') (A' := A) c' e :=
  runitInv A ◁ ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ γ) ▷ (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A))

/-- The upper zigzag on a 2-cell of its sink: `R• ◁ ((U_A ⊗ c) ◁ (a• ◁ ((ε ⊗ U_A) ▷ L)))`. -/
def zbUpMapSnk (c : unitObj B ⟶ A' ⊗ A) {e e' : A ⊗ A' ⟶ unitObj B} (ε : e ⟶ e') :
    MonoidalBicategory.triangleOneCellDual (A := A') (A' := A) c e ⟶
      MonoidalBicategory.triangleOneCellDual (A := A') (A' := A) c e' :=
  runitInv A ◁ ((𝟙 A ⊗ₘ c) ◁ (assocInv A A' A ◁ ((tensorFun B).map₂ (ε ×ₘ 𝟙 (𝟙 A)) ▷ lunit A)))

/-- The lower zigzag on a 2-cell of its source: `L• ◁ ((δ ⊗ U_A) ▷ (a ⊙ (U_A ⊗ ê) ⊙ R))`. -/
def zbLoMapSrc {ĉ ĉ' : unitObj B ⟶ A ⊗ A'} (δ : ĉ ⟶ ĉ') (ê : A' ⊗ A ⟶ unitObj B) :
    MonoidalBicategory.triangleOneCell ĉ ê ⟶ MonoidalBicategory.triangleOneCell ĉ' ê :=
  lunitInv A ◁ ((tensorFun B).map₂ (δ ×ₘ 𝟙 (𝟙 A)) ▷ (assoc A A' A ≫ (𝟙 A ⊗ₘ ê) ≫ runit A))

/-- The lower zigzag on a 2-cell of its sink: `L• ◁ ((ĉ ⊗ U_A) ◁ (a ◁ ((U_A ⊗ φ) ▷ R)))` (`ShadowEvents.zigSinkMap`, the same
text). -/
def zbLoMapSnk (ĉ : unitObj B ⟶ A ⊗ A') {ê ê' : A' ⊗ A ⟶ unitObj B} (φ : ê ⟶ ê') :
    MonoidalBicategory.triangleOneCell ĉ ê ⟶ MonoidalBicategory.triangleOneCell ĉ ê' :=
  lunitInv A ◁ ((ĉ ⊗ₘ 𝟙 A) ◁ (assoc A A' A ◁ ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ φ) ▷ runit A)))

/-- **ζ is natural in the source event** (statement): for `γ : c ⟶ c'`,
`Z°(γ, e) ; ζ_{c',e} = ζ_{c,e} ; Z(γ ▷ b′, b′ ⊙ e)`. -/
def ZigzagBraidedNaturalSrc {c c' : unitObj B ⟶ A' ⊗ A} (γ : c ⟶ c') (e : A ⊗ A' ⟶ unitObj B) : Prop :=
  zbUpMapSrc γ e ≫ (zigzagBraided c' e).hom =
    (zigzagBraided c e).hom ≫ zbLoMapSrc (γ ▷ braid A' A) (braid A' A ≫ e)

/-- **ζ is natural in the sink event** (statement): for `ε : e ⟶ e'`,
`Z°(c, ε) ; ζ_{c,e'} = ζ_{c,e} ; Z(c ⊙ b′, b′ ◁ ε)`. -/
def ZigzagBraidedNaturalSnk (c : unitObj B ⟶ A' ⊗ A) {e e' : A ⊗ A' ⟶ unitObj B} (ε : e ⟶ e') : Prop :=
  zbUpMapSnk c ε ≫ (zigzagBraided c e').hom =
    (zigzagBraided c e).hom ≫ zbLoMapSnk (c ≫ braid A' A) (braid A' A ◁ ε)

/-! ### The naturality of ζ, proved -/

/-- The source half is natural in the source event (`braidNat_natural_inv`, one exchange). -/
theorem zbSrc_natural {c c' : unitObj B ⟶ A' ⊗ A} (γ : c ⟶ c') :
    runitInv A ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ γ) ≫ (zbSrc c').hom =
      (zbSrc c).hom ≫ lunitInv A ◁ ((tensorFun B).map₂ (γ ×ₘ 𝟙 (𝟙 A)) ▷ braid (A' ⊗ A) A) := by
  have hb := braidNat_natural_inv γ (𝟙 (𝟙 A))
  unfold zbSrc
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [whisker_exchange_assoc, associator_naturality_right_assoc, ← Bicategory.whiskerLeft_comp, hb,
    Bicategory.whiskerLeft_comp]

/-- The sink half is natural in the sink event (`braidNat_natural_inv`, one exchange). -/
theorem zbSnk_natural {e e' : A ⊗ A' ⟶ unitObj B} (ε : e ⟶ e') :
    braid A (A ⊗ A') ◁ ((tensorFun B).map₂ (ε ×ₘ 𝟙 (𝟙 A)) ▷ lunit A) ≫ (zbSnk e').hom =
      (zbSnk e).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ ε) ▷ runit A := by
  have hb := braidNat_natural_inv (𝟙 (𝟙 A)) ε
  unfold zbSnk
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← Bicategory.comp_whiskerRight_assoc, hb, Bicategory.comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← whisker_exchange]

/-- The middle is natural in the sink event. -/
theorem zbMid_natural {e e' : A ⊗ A' ⟶ unitObj B} (ε : e ⟶ e') :
    braid (A' ⊗ A) A ◁ (assocInv A A' A ◁ ((tensorFun B).map₂ (ε ×ₘ 𝟙 (𝟙 A)) ▷ lunit A)) ≫ (zbMid e').hom =
      (zbMid e).hom ≫
        (braid A' A ⊗ₘ 𝟙 A) ◁ (assoc A A' A ◁ ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (braid A' A ◁ ε)) ▷ runit A)) := by
  have hs := zbSnk_natural ε
  have ht := MonoidalBicategory.DualPair.tensorLeftComp_natural_right A (braid A' A) ε
  calc braid (A' ⊗ A) A ◁ (assocInv A A' A ◁ ((tensorFun B).map₂ (ε ×ₘ 𝟙 (𝟙 A)) ▷ lunit A)) ≫ (zbMid e').hom
      = 𝟙 _ ⊗≫ ((braid (A' ⊗ A) A ≫ assocInv A A' A) ◁ ((tensorFun B).map₂ (ε ×ₘ 𝟙 (𝟙 A)) ▷ lunit A) ≫
            (zbTheta A' A A).hom ▷ ((e' ⊗ₘ 𝟙 A) ≫ lunit A)) ⊗≫
          ((braid A' A ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ braid A' A)) ◁ (zbSnk e').hom ⊗≫
          ((braid A' A ⊗ₘ 𝟙 A) ≫ assoc A A' A) ◁ ((tensorLeftComp A (braid A' A) e').hom ▷ runit A) ⊗≫
          𝟙 ((braid A' A ⊗ₘ 𝟙 A) ≫ (assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e')) ≫ runit A)) := by
        unfold zbMid
        simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory
    _ = 𝟙 _ ⊗≫ ((zbTheta A' A A).hom ▷ ((e ⊗ₘ 𝟙 A) ≫ lunit A) ≫
            ((braid A' A ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ braid A' A) ≫ braid A (A ⊗ A')) ◁
              ((tensorFun B).map₂ (ε ×ₘ 𝟙 (𝟙 A)) ▷ lunit A)) ⊗≫
          ((braid A' A ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ braid A' A)) ◁ (zbSnk e').hom ⊗≫
          ((braid A' A ⊗ₘ 𝟙 A) ≫ assoc A A' A) ◁ ((tensorLeftComp A (braid A' A) e').hom ▷ runit A) ⊗≫
          𝟙 ((braid A' A ⊗ₘ 𝟙 A) ≫ (assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e')) ≫ runit A)) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (zbTheta A' A A).hom ▷ ((e ⊗ₘ 𝟙 A) ≫ lunit A) ⊗≫
          ((braid A' A ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ braid A' A)) ◁
            (braid A (A ⊗ A') ◁ ((tensorFun B).map₂ (ε ×ₘ 𝟙 (𝟙 A)) ▷ lunit A) ≫ (zbSnk e').hom) ⊗≫
          ((braid A' A ⊗ₘ 𝟙 A) ≫ assoc A A' A) ◁ ((tensorLeftComp A (braid A' A) e').hom ▷ runit A) ⊗≫
          𝟙 ((braid A' A ⊗ₘ 𝟙 A) ≫ (assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e')) ≫ runit A)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (zbTheta A' A A).hom ▷ ((e ⊗ₘ 𝟙 A) ≫ lunit A) ⊗≫
          ((braid A' A ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ braid A' A)) ◁ (zbSnk e).hom ⊗≫
          ((braid A' A ⊗ₘ 𝟙 A) ≫ assoc A A' A) ◁
            (((𝟙 A ⊗ₘ braid A' A) ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ ε) ≫ (tensorLeftComp A (braid A' A) e').hom) ▷ runit A) ⊗≫
          𝟙 ((braid A' A ⊗ₘ 𝟙 A) ≫ (assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e')) ≫ runit A)) := by
        rw [hs]
        bicategory
    _ = _ := by
        rw [ht]
        unfold zbMid
        simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory

/-- **ζ is natural in the source event**: for `γ : c ⟶ c'`, `Z°(γ, e) ; ζ_{c',e} = ζ_{c,e} ; Z(γ ▷ b′, b′ ⊙ e)`. -/
theorem zigzagBraided_natural_src {c c' : unitObj B ⟶ A' ⊗ A} (γ : c ⟶ c') (e : A ⊗ A' ⟶ unitObj B) :
    ZigzagBraidedNaturalSrc γ e := by
  have hs := zbSrc_natural γ
  have ht := tensorRightComp_natural_left γ (braid A' A) A
  unfold ZigzagBraidedNaturalSrc
  calc zbUpMapSrc γ e ≫ (zigzagBraided c' e).hom
      = 𝟙 _ ⊗≫ (runitInv A ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ γ) ≫ (zbSrc c').hom) ▷
            (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A) ⊗≫
          (lunitInv A ≫ (c' ⊗ₘ 𝟙 A)) ◁ (zbMid e).hom ⊗≫
          lunitInv A ◁ ((tensorRightComp c' (braid A' A) A).hom ▷ (assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e)) ≫ runit A)) ⊗≫
          𝟙 (lunitInv A ≫ ((c' ≫ braid A' A) ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e)) ≫ runit A) := by
        unfold zbUpMapSrc zigzagBraided
        simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory
    _ = 𝟙 _ ⊗≫ (zbSrc c).hom ▷ (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A) ⊗≫
          ((lunitInv A ◁ (tensorFun B).map₂ (γ ×ₘ 𝟙 (𝟙 A))) ▷
              (braid (A' ⊗ A) A ≫ (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A)) ≫
            (lunitInv A ≫ (c' ⊗ₘ 𝟙 A)) ◁ (zbMid e).hom) ⊗≫
          lunitInv A ◁ ((tensorRightComp c' (braid A' A) A).hom ▷ (assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e)) ≫ runit A)) ⊗≫
          𝟙 (lunitInv A ≫ ((c' ≫ braid A' A) ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e)) ≫ runit A) := by
        rw [hs]
        bicategory
    _ = 𝟙 _ ⊗≫ (zbSrc c).hom ▷ (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A) ⊗≫
          ((lunitInv A ≫ (c ⊗ₘ 𝟙 A)) ◁ (zbMid e).hom ≫
            (lunitInv A ◁ (tensorFun B).map₂ (γ ×ₘ 𝟙 (𝟙 A))) ▷
              ((braid A' A ⊗ₘ 𝟙 A) ≫ (assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e)) ≫ runit A))) ⊗≫
          lunitInv A ◁ ((tensorRightComp c' (braid A' A) A).hom ▷ (assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e)) ≫ runit A)) ⊗≫
          𝟙 (lunitInv A ≫ ((c' ≫ braid A' A) ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e)) ≫ runit A) := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (zbSrc c).hom ▷ (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A) ⊗≫
          (lunitInv A ≫ (c ⊗ₘ 𝟙 A)) ◁ (zbMid e).hom ⊗≫
          lunitInv A ◁ (((tensorFun B).map₂ (γ ×ₘ 𝟙 (𝟙 A)) ▷ (braid A' A ⊗ₘ 𝟙 A) ≫ (tensorRightComp c' (braid A' A) A).hom) ▷
            (assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e)) ≫ runit A)) ⊗≫
          𝟙 (lunitInv A ≫ ((c' ≫ braid A' A) ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e)) ≫ runit A) := by
        bicategory
    _ = _ := by
        rw [ht]
        unfold zbLoMapSrc zigzagBraided
        simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory

/-- **ζ is natural in the sink event**: for `ε : e ⟶ e'`, `Z°(c, ε) ; ζ_{c,e'} = ζ_{c,e} ; Z(c ⊙ b′, b′ ◁ ε)`. -/
theorem zigzagBraided_natural_snk (c : unitObj B ⟶ A' ⊗ A) {e e' : A ⊗ A' ⟶ unitObj B} (ε : e ⟶ e') :
    ZigzagBraidedNaturalSnk c ε := by
  have hm := zbMid_natural ε
  unfold ZigzagBraidedNaturalSnk
  calc zbUpMapSnk c ε ≫ (zigzagBraided c e').hom
      = 𝟙 _ ⊗≫ ((runitInv A ≫ (𝟙 A ⊗ₘ c)) ◁ (assocInv A A' A ◁ ((tensorFun B).map₂ (ε ×ₘ 𝟙 (𝟙 A)) ▷ lunit A)) ≫
            (zbSrc c).hom ▷ (assocInv A A' A ≫ (e' ⊗ₘ 𝟙 A) ≫ lunit A)) ⊗≫
          (lunitInv A ≫ (c ⊗ₘ 𝟙 A)) ◁ (zbMid e').hom ⊗≫
          lunitInv A ◁ ((tensorRightComp c (braid A' A) A).hom ▷ (assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e')) ≫ runit A)) ⊗≫
          𝟙 (lunitInv A ≫ ((c ≫ braid A' A) ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e')) ≫ runit A) := by
        unfold zbUpMapSnk zigzagBraided
        simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory
    _ = 𝟙 _ ⊗≫ ((zbSrc c).hom ▷ (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A) ≫
            (lunitInv A ≫ ((c ⊗ₘ 𝟙 A) ≫ braid (A' ⊗ A) A)) ◁
              (assocInv A A' A ◁ ((tensorFun B).map₂ (ε ×ₘ 𝟙 (𝟙 A)) ▷ lunit A))) ⊗≫
          (lunitInv A ≫ (c ⊗ₘ 𝟙 A)) ◁ (zbMid e').hom ⊗≫
          lunitInv A ◁ ((tensorRightComp c (braid A' A) A).hom ▷ (assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e')) ≫ runit A)) ⊗≫
          𝟙 (lunitInv A ≫ ((c ≫ braid A' A) ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e')) ≫ runit A) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (zbSrc c).hom ▷ (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A) ⊗≫
          (lunitInv A ≫ (c ⊗ₘ 𝟙 A)) ◁
            (braid (A' ⊗ A) A ◁ (assocInv A A' A ◁ ((tensorFun B).map₂ (ε ×ₘ 𝟙 (𝟙 A)) ▷ lunit A)) ≫ (zbMid e').hom) ⊗≫
          lunitInv A ◁ ((tensorRightComp c (braid A' A) A).hom ▷ (assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e')) ≫ runit A)) ⊗≫
          𝟙 (lunitInv A ≫ ((c ≫ braid A' A) ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e')) ≫ runit A) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (zbSrc c).hom ▷ (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A) ⊗≫
          (lunitInv A ≫ (c ⊗ₘ 𝟙 A)) ◁ (zbMid e).hom ⊗≫
          lunitInv A ◁ (((c ⊗ₘ 𝟙 A) ≫ (braid A' A ⊗ₘ 𝟙 A)) ◁
              (assoc A A' A ◁ ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (braid A' A ◁ ε)) ▷ runit A)) ≫
            (tensorRightComp c (braid A' A) A).hom ▷ (assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e')) ≫ runit A)) ⊗≫
          𝟙 (lunitInv A ≫ ((c ≫ braid A' A) ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e')) ≫ runit A) := by
        rw [hm]
        bicategory
    _ = 𝟙 _ ⊗≫ (zbSrc c).hom ▷ (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A) ⊗≫
          (lunitInv A ≫ (c ⊗ₘ 𝟙 A)) ◁ (zbMid e).hom ⊗≫
          lunitInv A ◁ ((tensorRightComp c (braid A' A) A).hom ▷ (assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e)) ≫ runit A) ≫
            ((c ≫ braid A' A) ⊗ₘ 𝟙 A) ◁
              (assoc A A' A ◁ ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (braid A' A ◁ ε)) ▷ runit A))) ⊗≫
          𝟙 (lunitInv A ≫ ((c ≫ braid A' A) ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ (braid A' A ≫ e')) ≫ runit A) := by
        rw [whisker_exchange]
    _ = _ := by
        unfold zbLoMapSnk zigzagBraided
        simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory

end Cattrace.ZigzagBraided
