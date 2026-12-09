import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage
import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The local carriers of a scalar-headed inner source: the left box in front of `L•` under `− ⊗ U`

Six definitions, no theorem (typed by SHEAF G4 hand N3C, 2026-12-02). A scalar `s : I ⟶ I` at the head of a source `s ⊙ x` that stands
behind an inverse left unitor `L•` is read as a left scalar box `scalarBoxL s` in front of `L•` and carried out to the left. The first
four cells are generic (no events); the last two are the carriers on two words of the lower shadow of raw events `dR : ShadowEvents R`,
`dS : ShadowEvents S` (sources `C_R`, `C_S`; `R' = dR.dual`), used by `innerHeadCarrier₄` and `innerHeadCarrier₂`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.KappaInner`). They are the lower twins of `toBoxHead`, `toBoxHeadL`, `boxNatHeadL`,
`sourceHeadSndSplit`, `innerHead₄` and `innerHead₂` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.InnerCells`): `L•`, the left box and
the slot `− ⊗ U_W` here.

The generic cells (2-isomorphisms; `x : I ⟶ Y`):
* `toBoxLHead A x s : L•_A ⊙ ((s ⊙ x) ⊗ U_A) ≅ scalarBoxL s ⊙ (L•_A ⊙ (x ⊗ U_A))` — the inverse tensorator `tensorRightComp s x A`, then
  `boxOfLunitInv A s`;
* `toBoxLHeadR W A x s` — `toBoxLHead A x s` under `− ⊗ U_W`, between the tensorators `tensorRightComp` of its two sides:
  `(L•_A ⊗ U_W) ⊙ (((s ⊙ x) ⊗ U_A) ⊗ U_W) ≅ (scalarBoxL s ⊗ U_W) ⊙ ((L•_A ⊗ U_W) ⊙ ((x ⊗ U_A) ⊗ U_W))`;
* `boxLNatHeadR W f s : (f ⊗ U_W) ⊙ (scalarBoxL s ⊗ U_W) ≅ (scalarBoxL s ⊗ U_W) ⊙ (f ⊗ U_W)` for `f : A ⟶ A'` — the inverse of
  `scalarBoxLNat f s` under `− ⊗ U_W`, between two tensorators;
* `sourceHeadLFstSplit c g s : L•_I ⊙ ((U_I ⊗ g) ⊙ ((s ⊙ c) ⊗ U_Y)) ≅ s ⊙ (L•_I ⊙ ((U_I ⊗ g) ⊙ (c ⊗ U_Y)))` for `c : I ⟶ X`, `g : I ⟶ Y` — the
  scalar head of the first of two sources that are not yet merged into one block: the inverse tensorator `tensorRightComp s c Y`, the
  interchange `blockInterchange s g`, then `scalarLunitInvFst s`.

The carriers on the words (2-isomorphisms):
* `ShadowEvents.innerHeadLo₄ dR dS s :
  C_R ⊙ (L•_R ⊗ U_{R'}) ⊙ (((s ⊙ C_S) ⊗ U_R) ⊗ U_{R'}) ≅ s ⊙ (C_R ⊙ (L•_R ⊗ U_{R'}) ⊙ ((C_S ⊗ U_R) ⊗ U_{R'}))` — `toBoxLHeadR R' R C_S s`,
  then `boxExitHeadLo dR s`;
* `ShadowEvents.innerHeadLo₂ dR dS s M :
  C_R ⊙ (M ⊗ U_{R'}) ⊙ (L•_S ⊗ U_{R'}) ⊙ (((s ⊙ C_S) ⊗ U_S) ⊗ U_{R'}) ≅ s ⊙ (C_R ⊙ (M ⊗ U_{R'}) ⊙ (L•_S ⊗ U_{R'}) ⊙ ((C_S ⊗ U_S) ⊗ U_{R'}))` —
  `toBoxLHeadR R' S C_S s`, the box passing `M ⊗ U_{R'}` by `boxLNatHeadR R' M s`, then `boxExitHeadLo dR s`.

**The class.** The four generic cells are typed over `MonoidalBicategoryWeak`; the two carriers over
`SymmetricMonoidalBicategoryWeak`, the class of `boxExitHeadLo`. No braiding occurs in the six cells.

**The cells used.** `scalarBoxL`, `scalarBoxLNat`, `boxOfLunitInv` and `scalarLunitInvFst`
(`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`); `boxExitHeadLo` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage`);
`tensorRightComp` (`Cattrace.Bicategory.Monoidal.Struct`); `blockInterchange` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {X Y : B}

/-- The scalar head of a source behind `L•_A ≫ (− ⊗ U_A)`, read as a left scalar box in front of `L•_A`:
`L•_A ≫ ((s ≫ x) ⊗ U_A) ≅ scalarBoxL s ≫ (L•_A ≫ (x ⊗ U_A))` — the tensorator `tensorRightComp s x A`, then `boxOfLunitInv A s`.
(`zigScalarHead` is this cell whiskered by the tail of the lower zigzag; the `L`-twin of `toBoxHead`.) -/
def toBoxLHead (A : B) (x : unitObj B ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    lunitInv A ≫ ((s ≫ x) ⊗ₘ 𝟙 A) ≅ scalarBoxL s ≫ (lunitInv A ≫ (x ⊗ₘ 𝟙 A)) :=
  whiskerLeftIso (lunitInv A) (tensorRightComp s x A).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (boxOfLunitInv A s) (x ⊗ₘ 𝟙 A) ≪≫ α_ _ _ _

/-- `toBoxLHead` under `− ⊗ U_W` (the twin of `toBoxHeadL`). -/
def toBoxLHeadR (W A : B) (x : unitObj B ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    (lunitInv A ⊗ₘ 𝟙 W) ≫ (((s ≫ x) ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≅
      (scalarBoxL (X := A) s ⊗ₘ 𝟙 W) ≫ ((lunitInv A ⊗ₘ 𝟙 W) ≫ ((x ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) :=
  tensorRightComp (lunitInv A) ((s ≫ x) ⊗ₘ 𝟙 A) W ≪≫
    (tensorFun B).map₂Iso (Iso.prod (toBoxLHead A x s) (Iso.refl (𝟙 W))) ≪≫
    (tensorRightComp (scalarBoxL s) (lunitInv A ≫ (x ⊗ₘ 𝟙 A)) W).symm ≪≫
    whiskerLeftIso (scalarBoxL s ⊗ₘ 𝟙 W) (tensorRightComp (lunitInv A) (x ⊗ₘ 𝟙 A) W).symm

/-- `scalarBoxLNat f s`, inverted, under `− ⊗ U_W`: the box `[s]_L ⊗ U_W` passes `f ⊗ U_W` to the left (the twin of `boxNatHeadL`). -/
def boxLNatHeadR (W : B) {A A' : B} (f : A ⟶ A') (s : unitObj B ⟶ unitObj B) :
    (f ⊗ₘ 𝟙 W) ≫ (scalarBoxL (X := A') s ⊗ₘ 𝟙 W) ≅ (scalarBoxL (X := A) s ⊗ₘ 𝟙 W) ≫ (f ⊗ₘ 𝟙 W) :=
  tensorRightComp f (scalarBoxL s) W ≪≫
    (tensorFun B).map₂Iso (Iso.prod (scalarBoxLNat f s).symm (Iso.refl (𝟙 W))) ≪≫
    (tensorRightComp (scalarBoxL s) f W).symm

/-- The scalar head of the FIRST source before the unit-block merge, taken out to the left: the split `tensorRightComp s c Y`, the
interchange of the blocks `g` and `s`, then `scalarLunitInvFst s` (the twin of `sourceHeadSndSplit`). -/
def sourceHeadLFstSplit (c : unitObj B ⟶ X) (g : unitObj B ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ g) ≫ ((s ≫ c) ⊗ₘ 𝟙 Y)) ≅
      s ≫ (lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ g) ≫ (c ⊗ₘ 𝟙 Y))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ g) (tensorRightComp s c Y).symm) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (blockInterchange s g) (c ⊗ₘ 𝟙 Y)) ≪⊗≫
    whiskerRightIso (scalarLunitInvFst s) ((𝟙 (unitObj B) ⊗ₘ g) ≫ (c ⊗ₘ 𝟙 Y)) ≪⊗≫
    Iso.refl _

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S)

/-- The local carrier at the fourth source word of `κ`: the left box in front of `L•_R ⊗ U`, then `boxExitHeadLo`. -/
def innerHeadLo₄ :
    dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((s ≫ dS.coev) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≅
      s ≫ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso dR.coev (toBoxLHeadR dR.dual R dS.coev s) ≪⊗≫
    whiskerRightIso (boxExitHeadLo dR s) ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≪⊗≫
    Iso.refl _

/-- The local carrier at the second source word of `κ`: the left box in front of `L•_S ⊗ U`, it passes `M ⊗ U`, then
`boxExitHeadLo`. -/
def innerHeadLo₂ :
    dR.coev ≫ (M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ (((s ≫ dS.coev) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≅
      s ≫ (dR.coev ≫ (M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso dR.coev (whiskerLeftIso (M ⊗ₘ 𝟙 dR.dual) (toBoxLHeadR dR.dual S dS.coev s)) ≪⊗≫
    whiskerLeftIso dR.coev (whiskerRightIso (boxLNatHeadR dR.dual M s)
      ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))) ≪⊗≫
    whiskerRightIso (boxExitHeadLo dR s)
      ((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≪⊗≫
    Iso.refl _

end Cattrace.ShadowEvents
