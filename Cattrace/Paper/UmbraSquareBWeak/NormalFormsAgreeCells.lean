import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree
import Cattrace.Paper.UmbraSquareBWeak.RightMergerFirst
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.FrameDerivation
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.DualTriangleCompare
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TensorInterchange
import Cattrace.Bicategory.Monoidal.TriangleStar
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.RightNormalForm

/-!
# The cells of the chase that proves the two normal forms equal

A definitions module (typed by SHEAF G4 hand IN2, 2026-12-02): thirty-five definitions and one theorem (`lambdaEsh_eq_G1_seam`, proved),
no `sorry`, no hypothesis. The module is typed over `[SymmetricMonoidalBicategoryWeak B]`; the first ten definitions need no datum, the
others take `d : TwoDualizableData A` and 1-cells of `A ⟶ A`. The cells are the letters of the five propositions of
`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements`, from which the proposition `NormalFormsAgree`
(`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree`: the two normal forms of the two sides of `big_square_weak` agree) is derived.

Notation: `C = d.coev`, `E = d.ev`, `C* = d.coevDual`, `E* = d.evDual`, `b = braid A A*`, `b′ = braid A* A`, `X_f = f ⊗ U_{A*}`;
`F_P = b′ ⊙ X_P ⊙ C*` (`genSink d P`), `G_M = C ⊙ X_M ⊙ b` (`genSource d M`); `Z(c, e)` the lower zigzag (`MonoidalBicategory.triangleOneCell`),
`Z°(c, e)` the upper zigzag (`MonoidalBicategory.triangleOneCellDual`); `[s]` the scalar box `R• ⊙ (U ⊗ s) ⊙ R` (`Cattrace.ScalarBox.scalarBox`,
`Cattrace.Bicategory.Monoidal.ScalarBox`); `𝖯 = d.splitP`, `𝖯* = d.splitPStar`, `𝖰 = d.splitQ`, `𝖰* = d.splitQStar`
(`Cattrace.Bicategory.Monoidal.DualTriangleCompare`); `ζ(c, e)` is `ShadowEventsUpper.zigzagIso`, from the upper zigzag of raw upper
events to the lower zigzag of their braided events `(c ⊙ b′, b′ ⊙ e)`, and `nuOpen` the same on closed words
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement`).

## The left scalar box (no datum)

* `bigSqBoxLeft s = L•_X ⊙ (s ⊗ U_X) ⊙ L_X` — the scalar read to the left of the strand.
* `bigSqBoxSwap X s : [s] ≅ bigSqBoxLeft s` — through `u_X`: `runitInv_iso_lunitInv_braidUnit X`, `braidNat s (𝟙 X)` inverted,
  `braidUnitUIso X` (`Cattrace.Bicategory.Monoidal.BraidingUnit`); only `b_{I,X}` occurs.
* `bigSqBoxSwapZeta X s : [s] ≅ bigSqBoxLeft s` — through `ζ_X`: `braidUnitZetaIso X` inverted
  (`Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`), `braidNat (𝟙 X) s`, `bigSqRunitInvBraid X : R•_X ⊙ b_{X,I} ≅ L•_X` (built from
  `bigSqLUnit X : 1 ≅ L_X ⊙ L•_X`, `ζ_X` and `Cattrace.ScalarBox.rCounit X`); only `b_{X,I}` occurs.
* `bigSqZigHeadScalar c e s : Z(s ⊙ c, e) ≅ bigSqBoxLeft s ⊙ Z(c, e)` — the tensorator `tensorRightComp s c A` and `bigSqLUnit`.
* `bigSqBoxMapIso φ` — a 2-isomorphism of scalars under the scalar box.
* `bigSqZigHead g = L•_A ⊙ (g ⊗ U_A) ⊙ a`, `bigSqZigTailUp h = a• ⊙ (h ⊗ U_A) ⊙ L_A`, and
  `bigSqBoxLeftSplit g h : bigSqBoxLeft (g ⊙ h) ≅ bigSqZigHead g ⊙ bigSqZigTailUp h` — the tensorator `tensorRightComp g h A` and the unit
  `assocUnit` of the associator.

## Events and the two opening cells

* `bigSqSrcLo d g = E* ⊙ b′ ⊙ X_g`, `bigSqEvLo d g = (A*, bigSqSrcLo d g, E) : ShadowEvents A`, `upperEventsSnk d e = (A*, E*, e) :
  ShadowEventsUpper A` for a sink `e : A ⊗ A* ⟶ I`.
* `bigSqOpenLo d g : [E* ⊙ F_g] ⟶ Z(bigSqSrcLo d g, E)` — `bigSqBoxMapIso` at the re-bracketing `bigSqScalarLoIso d g`, `bigSqBoxSwap`,
  `bigSqBoxLeftSplit (bigSqSrcLo d g) C*`, then `SaddleFrame.deltaO d : 𝖯* ⟶ 𝖰` ("`△` then `ε_P`") behind the head, then `bigSqZigHeadQ`.
* `bigSqOpenUp d f : [shWord d f] ⟶ Z°(E*, lambdaEshRest d f)` (`lambdaEshRest d f = X_f ⊙ b ⊙ E`) — `bigSqBoxSwapZeta`, `bigSqBoxLeftSplit C (lambdaEshRest d f)`,
  `bigSqZigHeadP`, then `SaddleFrame.delta d : 𝖯 ⟶ 𝖰*` ("`△*` then `ε_P`") in front of the tail, then `bigSqQStarTail`.
  `SaddleFrame.delta`, `SaddleFrame.deltaO` are the cells of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.FrameDerivation`.

## The two sides of the saddle exchange, and the curls

* `bigSqXiAB d P M : Z(C, F_P) ⊙ M ⟶ M ⊙ Z(bigSqSrcLo d P, E)` — `bigSqMerge d F_P ▷ M`
  (`Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm`), `Cattrace.ScalarBox.scalarBoxNat M (E* ⊙ F_P)`, `M ◁ bigSqOpenLo d P`.
* `bigSqXiBA d P M : P ⊙ Z°(G_M, C*) ⟶ Z°(E*, lambdaEshRest d M) ⊙ P` — `P ◁ bigSqMergeUp d M`
  (`Cattrace.Paper.UmbraSquareBWeak.RightMergerFirst`), `Cattrace.ScalarBox.scalarBoxNat P (shWord d M)` inverted, `bigSqOpenUp d M ▷ P`.
* `bigSqSinkPass d P`, `bigSqSrcNu d M`, `bigSqSnkNu d M` — `F_P ≅ (U ⊗ P) ⊙ (b′ ⊙ C*)` by `braidNat (𝟙 A*) P`; `C ⊙ X_M ≅ G_M ⊙ b′` by
  `ν_{A,A*}⁻¹`; `(U ⊗ M) ⊙ E ≅ b′ ⊙ lambdaEshRest d M` by `ν_{A*,A}⁻¹` and `braidNat (𝟙 A*) M`.
* `bigSqCurl d P M : Z(C, F_P) ⊙ M ≅ P ⊙ Z°(G_M, C*)`, `bigSqCurlBr d P M : M ⊙ Z(bigSqSrcLo d P, E) ≅ Z(E* ⊙ b′, b′ ⊙ lambdaEshRest d M) ⊙ P`,
  `bigSqCurl' d P M = bigSqCurlBr d P M ≪≫ ζ(E*, lambdaEshRest d M)⁻¹ ▷ P` — a passenger out of a sink or a source and one into the other slot
  (`Cattrace.ZigzagBraided.passLoSnk`, `Cattrace.ZigzagBraided.passLoSrc`, `Cattrace.ZigzagBraided.zbLoMapSnkIso`, `Cattrace.ZigzagBraided.zbLoMapSrcIso` of
  `Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`), with `bigSqSinkPass`, `bigSqSrcNu` (and `ζ(G_M, C*)⁻¹`) in `bigSqCurl`, with
  `bigSqSnkNu` in `bigSqCurlBr`.

## The seam of `λ_esh`, and the cells of the closed words

* `bigSqSeam d f g : (upperEventsSnk d (lambdaEshRest d g)).sh f ⟶ ⟨f ⊙ g⟩⟩` — `tensorRightMerge f g A*`, `braidNat (𝟙 A*) (f ⊙ g)` inverted, the
  syllepsis `ν_{A*,A}`; `lambdaEsh_eq_G1_seam` (proved by unfolding and `bicategory`): `d.lambdaEsh f g` is `d.coevCounit` on `C* ⊙ C`,
  whiskered, followed by `bigSqSeam d f g`. `bigSqSeamAssoc d f g : (bigSqEvLo d f).sh g ≅ (upperEventsSnk d (lambdaEshRest d g)).sh f`, two associators.
* `bigSqOmegaL d M N P : ⟨N ⊙ (M ⊙ Z(bigSqSrcLo d P, E))⟩ ⟶ ⟨P ⊙ (N ⊙ M)⟩⟩` — a re-bracketing, the raw lower rotation
  `ShadowEvents.gammaLower (lowerEvents d) (bigSqEvLo d P) (N ⊙ M) U_A`, the removal of the triangle by `△⁻¹`, `bigSqSeamAssoc`, `bigSqSeam`.
* `bigSqTransfer d N e X = ShadowEvents.gammaLower (lowerEvents d) (upperEventsSnk d e).braided N X` — the raw lower rotation from the pair
  `(C, E)` to the braided pair of the upper events `(E*, e)`.
* `bigSqNuTgt d M N P : ⟨⟨P ⊙ (Z°(G_M, C*) ⊙ (T ⊙ N))⟩⟩ ≅ (upperEvents d).braided.sh ((P ⊙ Z°(G_M, C*)) ⊙ (T ⊙ N))` — a re-bracketing and `nuOpen`.
* `bigSqRemTail d M N P : (upperEventsSnk d (lambdaEshRest d M)).braided.sh (P ⊙ T ⊙ N) ⟶ ⟨(P ⊙ N) ⊙ M⟩⟩` — the removal of the triangle by `△⁻¹`,
  `nuOpen` inverted, `bigSqSeam d (P ⊙ N) M`.
* `bigSqDropBr d : (upperEvents d).braided.T ⟶ U_A` — `ζ(E*, C*)⁻¹`, `bigSqTStarIso d` inverted, `d.triangleStarInv`; and
  `bigSqRho d M P : (upperEvents d).braided.T ⊙ (P ⊙ Z°(G_M, C*)) ⟶ Z(E* ⊙ b′, b′ ⊙ lambdaEshRest d M) ⊙ P` — `bigSqDropBr`, a left unitor, `bigSqXiBA d P M`,
  `ζ(E*, lambdaEshRest d M) ▷ P`.

**Source.** No document states it. The cells are the letters of the chase of the direct route for the weak big square that proves the
two normal forms equal. `SaddleFrame.delta` is the side "`△*` then `P_C`" of Figure 6.25 of Campbell–Ponto (`fig:dual_triangle_compare`): its
text is the left side of `dualTriangleCompare` (`Cattrace.Bicategory.Monoidal.DualTriangleCompare`); `SaddleFrame.deltaO` is the mirror
cell, "`△` then `ε_P`".
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

noncomputable section

/-! ### The left scalar box, `ℓ`, the split -/

section LeftBox

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The LEFT scalar box `L•_X ⊙ (s ⊗ U_X) ⊙ L_X : X ⟶ X` of a scalar `s : I ⟶ I`: the scalar read to the left of the strand (the mirror
of `Cattrace.ScalarBox.scalarBox s = R•_X ⊙ (U_X ⊗ s) ⊙ R_X`). -/
abbrev bigSqBoxLeft {X : B} (s : unitObj B ⟶ unitObj B) : X ⟶ X :=
  lunitInv X ≫ ((s ⊗ₘ 𝟙 X) ≫ lunit X)

/-- **`ℓ_s`**: the scalar box read to the other side of the strand, `R•(U ⊗ s)R ≅ L•(s ⊗ U)L`: `R• ≅ L• ⊙ b_{I,X}`
(`runitInv_iso_lunitInv_braidUnit`), the pseudonaturality of the braiding at `(s, U_X)` (`braidNat s (𝟙 X)`), `b_{I,X} ⊙ R ≅ L`
(`braidUnitUIso`). Triangle-free (no datum). -/
def bigSqBoxSwap (X : B) (s : unitObj B ⟶ unitObj B) : Cattrace.ScalarBox.scalarBox (X := X) s ≅ bigSqBoxLeft (X := X) s :=
  whiskerRightIso (runitInv_iso_lunitInv_braidUnit X) ((𝟙 X ⊗ₘ s) ≫ runit X) ≪⊗≫
    whiskerLeftIso (lunitInv X) (whiskerRightIso (braidNat s (𝟙 X)).symm (runit X)) ≪⊗≫
    whiskerLeftIso (lunitInv X) (whiskerLeftIso (s ⊗ₘ 𝟙 X) (braidUnitUIso X)) ≪⊗≫
    Iso.refl (lunitInv X ≫ ((s ⊗ₘ 𝟙 X) ≫ lunit X))

/-- The unit of `L` at `X`, with its type stated on `lunit`, `lunitInv`: `1 ≅ L_X ⊙ L•_X` (the mirror of `Cattrace.ScalarBox.rUnit`). -/
def bigSqLUnit (X : B) : 𝟙 (unitObj B ⊗ X) ≅ lunit X ≫ lunitInv X := Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) X

/-- `R•_X ⊙ b_{X,I} ≅ L•_X`: the mate of `ζ_X : b_{X,I} ⊙ L_X ≅ R_X` (`braidUnitZetaIso`) under `L ⊣ L•` and `R ⊣ R•`. -/
def bigSqRunitInvBraid (X : B) : runitInv X ≫ braid X (unitObj B) ≅ lunitInv X :=
  Iso.refl (runitInv X ≫ braid X (unitObj B)) ≪⊗≫
    whiskerLeftIso (runitInv X ≫ braid X (unitObj B)) (bigSqLUnit X) ≪⊗≫
    whiskerLeftIso (runitInv X) (whiskerRightIso (braidUnitZetaIso X) (lunitInv X)) ≪⊗≫
    whiskerRightIso (Cattrace.ScalarBox.rCounit X) (lunitInv X) ≪⊗≫ Iso.refl (lunitInv X)

/-- **`ℓ_s` through `ζ_X`**: the scalar box read to the other side of the strand by the OTHER unit-braiding cell,
`R•(U ⊗ s)R ≅ L•(s ⊗ U)L`: `R ≅ b_{X,I} ⊙ L` (`braidUnitZetaIso`, inverted), the pseudonaturality of the braiding at `(U_X, s)`
(`braidNat (𝟙 X) s`), `R• ⊙ b_{X,I} ≅ L•` (`bigSqRunitInvBraid`). Only `b_{X,I}` occurs. This is the swap of `bigSqOpenUp`;
`bigSqBoxSwap` (through `u_X`, only `b_{I,X}`) is the swap of `bigSqOpenLo`. The two swaps are not identified in this module. -/
def bigSqBoxSwapZeta (X : B) (s : unitObj B ⟶ unitObj B) : Cattrace.ScalarBox.scalarBox (X := X) s ≅ bigSqBoxLeft (X := X) s :=
  whiskerLeftIso (runitInv X) (whiskerLeftIso (𝟙 X ⊗ₘ s) (braidUnitZetaIso X).symm) ≪⊗≫
    whiskerLeftIso (runitInv X) (whiskerRightIso (braidNat (𝟙 X) s) (lunit X)) ≪⊗≫
    whiskerRightIso (bigSqRunitInvBraid X) ((s ⊗ₘ 𝟙 X) ≫ lunit X) ≪⊗≫
    Iso.refl (lunitInv X ≫ ((s ⊗ₘ 𝟙 X) ≫ lunit X))

/-- The lower zigzag at a scalar-headed source: `Z(s ⊙ c, e) ≅ L•(s ⊗ U)L ⊙ Z(c, e)` — the tensorator `tensorRightComp s c A` and the
unit `1 ≅ L ⊙ L•` (the left mirror of `Cattrace.ScalarBox.zigScalar`). -/
def bigSqZigHeadScalar {A A' : B} (c : unitObj B ⟶ A ⊗ A') (e : A' ⊗ A ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    MonoidalBicategory.triangleOneCell (s ≫ c) e ≅ bigSqBoxLeft (X := A) s ≫ MonoidalBicategory.triangleOneCell c e :=
  whiskerLeftIso (lunitInv A)
      (whiskerRightIso (tensorRightComp s c A).symm (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A)) ≪⊗≫
    whiskerLeftIso (lunitInv A) (whiskerLeftIso (s ⊗ₘ 𝟙 A)
      (whiskerRightIso (bigSqLUnit A) ((c ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A))) ≪⊗≫
    Iso.refl ((lunitInv A ≫ ((s ⊗ₘ 𝟙 A) ≫ lunit A)) ≫
      (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A))

/-- A 2-isomorphism of scalars under the scalar box. -/
def bigSqBoxMapIso {X : B} {s s' : unitObj B ⟶ unitObj B} (φ : s ≅ s') :
    Cattrace.ScalarBox.scalarBox (X := X) s ≅ Cattrace.ScalarBox.scalarBox (X := X) s' :=
  whiskerLeftIso (runitInv X) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) φ)) (runit X))

/-- The head `L•_A ⊙ (g ⊗ U_A) ⊙ a` of a lower zigzag with source `g : I ⟶ A ⊗ A'`. -/
abbrev bigSqZigHead {A A' : B} (g : unitObj B ⟶ A ⊗ A') : A ⟶ A ⊗ (A' ⊗ A) :=
  lunitInv A ≫ ((g ⊗ₘ 𝟙 A) ≫ assoc A A' A)

/-- The tail `a• ⊙ (h ⊗ U_A) ⊙ L_A` of an upper zigzag with sink `h : A ⊗ A' ⟶ I`. -/
abbrev bigSqZigTailUp {A A' : B} (h : A ⊗ A' ⟶ unitObj B) : A ⊗ (A' ⊗ A) ⟶ A :=
  assocInv A A' A ≫ ((h ⊗ₘ 𝟙 A) ≫ lunit A)

/-- **The split of a left scalar box**: `L•((g ⊙ h) ⊗ U)L ≅ (L•(g ⊗ U)a) ⊙ (a•(h ⊗ U)L)` — the tensorator `tensorRightComp g h A`
and the unit `1 ≅ a ⊙ a•` of the associator. -/
def bigSqBoxLeftSplit {A A' : B} (g : unitObj B ⟶ A ⊗ A') (h : A ⊗ A' ⟶ unitObj B) :
    bigSqBoxLeft (X := A) (g ≫ h) ≅ bigSqZigHead g ≫ bigSqZigTailUp h :=
  whiskerLeftIso (lunitInv A) (whiskerRightIso (tensorRightComp g h A).symm (lunit A)) ≪⊗≫
    whiskerLeftIso (lunitInv A ≫ (g ⊗ₘ 𝟙 A)) (whiskerRightIso (assocUnit A A' A) ((h ⊗ₘ 𝟙 A) ≫ lunit A)) ≪⊗≫
    Iso.refl ((lunitInv A ≫ ((g ⊗ₘ 𝟙 A) ≫ assoc A A' A)) ≫ (assocInv A A' A ≫ ((h ⊗ₘ 𝟙 A) ≫ lunit A)))

end LeftBox

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A)

/-! ### Events -/

/-- The generalized lower source `E* ⊙ b′ ⊙ X_g : I ⟶ A ⊗ A*`. -/
abbrev bigSqSrcLo (g : A ⟶ A) : unitObj B ⟶ A ⊗ d.dual := d.evDual ≫ (braid d.dual A ≫ (g ⊗ₘ 𝟙 d.dual))

/-- The raw lower events `(E* b′ X_g, E)`: the pair that closes the loop after both mergers. -/
abbrev bigSqEvLo (g : A ⟶ A) : ShadowEvents A := ⟨d.dual, bigSqSrcLo d g, d.ev⟩

/-- The raw upper events `(E*, e)` with the genuine source `E*` and a generalized sink `e : A ⊗ A* ⟶ I`
(`upperEvents d` is the case `e = C*`; the case `e = X_f b E = lambdaEshRest d f` is the sink of the loop after both mergers). -/
abbrev upperEventsSnk (e : A ⊗ d.dual ⟶ unitObj B) : ShadowEventsUpper A := ⟨d.dual, d.evDual, e⟩

/-! ### `openLo`, `openUp` -/

/-- The scalar `⟨⟨g⟩⟩ = E* ⊙ F_g` re-bracketed as (generalized lower source) ⊙ `C*`. -/
def bigSqScalarLoIso (g : A ⟶ A) : d.evDual ≫ genSink d g ≅ bigSqSrcLo d g ≫ d.coevDual :=
  whiskerLeftIso d.evDual (α_ (braid d.dual A) (g ⊗ₘ 𝟙 d.dual) d.coevDual).symm ≪≫
    (α_ d.evDual (braid d.dual A ≫ (g ⊗ₘ 𝟙 d.dual)) d.coevDual).symm

/-- The frame `(L•(G ⊗ U)a) ⊙ 𝖰` is the lower zigzag `Z(G, E)` (associators of `B`). -/
def bigSqZigHeadQ (G : unitObj B ⟶ A ⊗ d.dual) :
    bigSqZigHead G ≫ d.splitQ ≅ MonoidalBicategory.triangleOneCell G d.ev :=
  α_ (lunitInv A) ((G ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ((𝟙 A ⊗ₘ d.ev) ≫ runit A) ≪≫
    whiskerLeftIso (lunitInv A) (α_ (G ⊗ₘ 𝟙 A) (assoc A d.dual A) ((𝟙 A ⊗ₘ d.ev) ≫ runit A))

/-- **`openLo`**: the second merger of the left column as a 2-cell of boxes,
`[E* ⊙ F_g] ⟹ Z(E* b′ X_g, E)` — the scalar box of `⟨⟨g⟩⟩` read to the left of the strand (`ℓ`), split by the tensorator as
`(L•((E* b′ X_g) ⊗ U)a) ⊙ 𝖯*`, then `δ° : 𝖯* ⟹ 𝖰` ("`△_A` then `ε_P`", the mirror square of Figure 6.25). -/
def bigSqOpenLo (g : A ⟶ A) :
    Cattrace.ScalarBox.scalarBox (X := A) (d.evDual ≫ genSink d g) ⟶ MonoidalBicategory.triangleOneCell (bigSqSrcLo d g) d.ev :=
  (bigSqBoxMapIso (bigSqScalarLoIso d g)).hom ≫ (bigSqBoxSwap A (bigSqSrcLo d g ≫ d.coevDual)).hom ≫
    (bigSqBoxLeftSplit (bigSqSrcLo d g) d.coevDual).hom ≫ bigSqZigHead (bigSqSrcLo d g) ◁ SaddleFrame.deltaO d ≫
    (bigSqZigHeadQ d (bigSqSrcLo d g)).hom

/-- The head `L•(C ⊗ U)a` is `𝖯 = d.splitP` (one associator of `B`). -/
def bigSqZigHeadP : bigSqZigHead d.coev ≅ d.splitP :=
  (α_ (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A)).symm

/-- The frame `𝖰* ⊙ (a•(F′ ⊗ U)L)` is the upper zigzag `Z°(E*, F′)` (associators of `B`). -/
def bigSqQStarTail (F' : A ⊗ d.dual ⟶ unitObj B) :
    d.splitQStar ≫ bigSqZigTailUp F' ≅ MonoidalBicategory.triangleOneCellDual (A := d.dual) (A' := A) d.evDual F' :=
  α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A ≫ ((F' ⊗ₘ 𝟙 A) ≫ lunit A))

/-- **`openUp`**: the second merger of the right column as a 2-cell of boxes,
`[C ⊙ X_f b E] ⟹ Z°(E*, X_f b E)` — the scalar box of `⟨f⟩` read to the left of the strand (`ℓ` THROUGH `ζ_A`: `bigSqBoxSwapZeta`),
split by the tensorator as `𝖯 ⊙ (a•((X_f b E) ⊗ U)L)`, then `δ : 𝖯 ⟹ 𝖰*` ("`△*_A` then `ε_P`", Figure 6.25). -/
def bigSqOpenUp (f : A ⟶ A) :
    Cattrace.ScalarBox.scalarBox (X := A) (shWord d f) ⟶ (upperEventsSnk d (lambdaEshRest d f)).T :=
  (bigSqBoxSwapZeta A (d.coev ≫ lambdaEshRest d f)).hom ≫ (bigSqBoxLeftSplit d.coev (lambdaEshRest d f)).hom ≫
    (bigSqZigHeadP d).hom ▷ bigSqZigTailUp (lambdaEshRest d f) ≫ SaddleFrame.delta d ▷ bigSqZigTailUp (lambdaEshRest d f) ≫
    (bigSqQStarTail d (lambdaEshRest d f)).hom

/-! ### The two sides of the saddle exchange -/

/-- **`xiAB`**: `Z(C, F_P) ⊙ M ⟹ M ⊙ Z(E* b′ X_P, E)` — close the loop of `P` (merger A, `bigSqMerge`), carry the scalar box of
`⟨⟨P⟩⟩` past `M` (`Cattrace.ScalarBox.scalarBoxNat`), re-open it behind `M` (`bigSqOpenLo`). -/
def bigSqXiAB (P M : A ⟶ A) :
    (genSinkEvents d P).T ≫ M ⟶ M ≫ MonoidalBicategory.triangleOneCell (bigSqSrcLo d P) d.ev :=
  bigSqMerge d (genSink d P) ▷ M ≫ (Cattrace.ScalarBox.scalarBoxNat M (d.evDual ≫ genSink d P)).hom ≫ M ◁ bigSqOpenLo d P

/-- **`xiBA`**: `P ⊙ Z°(G_M, C*) ⟹ Z°(E*, X_M b E) ⊙ P` — close the loop of `M` (merger B, `bigSqMergeUp`), carry the scalar
box of `⟨M⟩` back past `P`, re-open it in front of `P` (`bigSqOpenUp`). -/
def bigSqXiBA (P M : A ⟶ A) :
    P ≫ (genSourceEvents d M).T ⟶ (upperEventsSnk d (lambdaEshRest d M)).T ≫ P :=
  P ◁ bigSqMergeUp d M ≫ (Cattrace.ScalarBox.scalarBoxNat P (shWord d M)).inv ≫ bigSqOpenUp d M ▷ P

/-! ### The seam of `λ_esh`, and `λ_esh` split at its first cell -/

/-- **The seam** of `λ_esh(f, g)`, the cells after its first one: on the upper word of the events `(E*, X_g b E)`,
`E* ⊙ b′ ⊙ X_f ⊙ X_g ⊙ b ⊙ E ⟶ E* ⊙ (U ⊗ (f ⊙ g)) ⊙ E = ⟨f ⊙ g⟩⟩`: the tensorator, `b_{(U, f ⊙ g)}⁻¹`, the syllepsis `ν_{A*,A}`.
Triangle-free. -/
def bigSqSeam (f g : A ⟶ A) : (upperEventsSnk d (lambdaEshRest d g)).sh f ⟶ d.esh.obj (f ≫ g) :=
  𝟙 (d.evDual ≫ (braid d.dual A ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ ((g ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⊗≫
    d.evDual ◁ (braid d.dual A ◁ (tensorRightMerge f g d.dual ▷ (braid A d.dual ≫ d.ev))) ⊗≫
    d.evDual ◁ ((braidNat (𝟙 d.dual) (f ≫ g)).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
    d.evDual ◁ ((𝟙 d.dual ⊗ₘ (f ≫ g)) ◁ ((syllepsis d.dual A).hom ▷ d.ev)) ⊗≫
    𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (f ≫ g)) ≫ d.ev))

/-- **`λ_esh` split at its first cell**: `λ_esh(f, g)` is the bare `P_C = d.coevCounit` on `C* ⊙ C`, whiskered
by the upper word, followed by the seam. -/
theorem lambdaEsh_eq_G1_seam (f g : A ⟶ A) :
    d.lambdaEsh f g =
      𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (d.coev ≫ lambdaEshRest d g)) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((f ⊗ₘ 𝟙 d.dual) ◁ (d.coevCounit ▷ lambdaEshRest d g))) ⊗≫ bigSqSeam d f g := by
  simp only [lambdaEsh, bigSqSeam]
  bicategory

/-- The lower word of the events `(E* b′ X_f, E)` at the box `g` is the upper word of the events `(E*, X_g b E)` at the box `f`
(two associators of `B`). -/
def bigSqSeamAssoc (f g : A ⟶ A) : (bigSqEvLo d f).sh g ≅ (upperEventsSnk d (lambdaEshRest d g)).sh f :=
  α_ d.evDual (braid d.dual A ≫ (f ⊗ₘ 𝟙 d.dual)) ((g ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ≪≫
    whiskerLeftIso d.evDual (α_ (braid d.dual A) (f ⊗ₘ 𝟙 d.dual) ((g ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))

/-! ### The curls -/

/-- The sink `F_P` with `P` read behind the braiding: `b′ ⊙ X_P ⊙ C* ≅ (U ⊗ P) ⊙ (b′ ⊙ C*)` (`braidNat (𝟙 A*) P`, two associators). -/
def bigSqSinkPass (P : A ⟶ A) : genSink d P ≅ (𝟙 d.dual ⊗ₘ P) ≫ (braid d.dual A ≫ d.coevDual) :=
  (α_ (braid d.dual A) (P ⊗ₘ 𝟙 d.dual) d.coevDual).symm ≪≫
    whiskerRightIso (braidNat (𝟙 d.dual) P).symm d.coevDual ≪≫ α_ (𝟙 d.dual ⊗ₘ P) (braid d.dual A) d.coevDual

/-- The source `C ⊙ X_M` opened by the syllepsis `ν_{A,A*}⁻¹`: `C ⊙ X_M ≅ (C ⊙ X_M ⊙ b) ⊙ b′ = G_M ⊙ b′`. -/
def bigSqSrcNu (M : A ⟶ A) : d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≅ genSource d M ≫ braid d.dual A :=
  whiskerLeftIso d.coev ((ρ_ (M ⊗ₘ 𝟙 d.dual)).symm ≪≫ whiskerLeftIso (M ⊗ₘ 𝟙 d.dual) (syllepsis A d.dual).symm ≪≫
      (α_ (M ⊗ₘ 𝟙 d.dual) (braid A d.dual) (braid d.dual A)).symm) ≪≫
    (α_ d.coev ((M ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual) (braid d.dual A)).symm

/-- The sink `(U ⊗ M) ⊙ E` opened by the syllepsis `ν_{A*,A}⁻¹` and `braidNat (𝟙 A*) M`: `(U ⊗ M) ⊙ E ≅ b′ ⊙ (X_M ⊙ b ⊙ E)`. -/
def bigSqSnkNu (M : A ⟶ A) : (𝟙 d.dual ⊗ₘ M) ≫ d.ev ≅ braid d.dual A ≫ lambdaEshRest d M :=
  whiskerLeftIso (𝟙 d.dual ⊗ₘ M) ((λ_ d.ev).symm ≪≫ whiskerRightIso (syllepsis d.dual A).symm d.ev ≪≫
      α_ (braid d.dual A) (braid A d.dual) d.ev) ≪≫
    (α_ (𝟙 d.dual ⊗ₘ M) (braid d.dual A) (braid A d.dual ≫ d.ev)).symm ≪≫
    whiskerRightIso (braidNat (𝟙 d.dual) M) (braid A d.dual ≫ d.ev) ≪≫
    α_ (braid d.dual A) (M ⊗ₘ 𝟙 d.dual) (braid A d.dual ≫ d.ev)

/-- **`curl`**: `Z(C, b′ X_P C*) ⊙ M ≅ P ⊙ Z°(C X_M b, C*)` — `P` out of the sink (`braidNat` of
`b′` at `P`, `Cattrace.ZigzagBraided.passLoSnk` inverted), `M` into the source (`Cattrace.ZigzagBraided.passLoSrc`), `ν_{A,A*}⁻¹` in the source slot,
`ζ(G_M, C*)` (`zigzagIso`) inverted. Triangle-free. -/
def bigSqCurl (P M : A ⟶ A) : (genSinkEvents d P).T ≫ M ≅ P ≫ (genSourceEvents d M).T :=
  whiskerRightIso (Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev (bigSqSinkPass d P) ≪≫
      (Cattrace.ZigzagBraided.passLoSnk P d.coev (braid d.dual A ≫ d.coevDual)).symm) M ≪≫
    α_ P (MonoidalBicategory.triangleOneCell d.coev (braid d.dual A ≫ d.coevDual)) M ≪≫
    whiskerLeftIso P (Cattrace.ZigzagBraided.passLoSrc d.coev (braid d.dual A ≫ d.coevDual) M ≪≫
      Cattrace.ZigzagBraided.zbLoMapSrcIso (bigSqSrcNu d M) (braid d.dual A ≫ d.coevDual) ≪≫ (genSourceEvents d M).zigzagIso.symm)

/-- **`curl′_br`** (`curl′` before its `ζ`): `M ⊙ Z(E* b′ X_P, E) ≅ Z(E* b′, b′ X_M b E) ⊙ P` —
`P` out of the source (`Cattrace.ZigzagBraided.passLoSrc` inverted), `M` into the sink (`Cattrace.ZigzagBraided.passLoSnk`), `braidNat` of `b′` at `M` and
`ν_{A*,A}⁻¹` in the sink slot. Triangle-free. -/
def bigSqCurlBr (P M : A ⟶ A) :
    M ≫ MonoidalBicategory.triangleOneCell (bigSqSrcLo d P) d.ev ≅ (upperEventsSnk d (lambdaEshRest d M)).braided.T ≫ P :=
  whiskerLeftIso M (Cattrace.ZigzagBraided.zbLoMapSrcIso (α_ d.evDual (braid d.dual A) (P ⊗ₘ 𝟙 d.dual)).symm d.ev ≪≫
      (Cattrace.ZigzagBraided.passLoSrc (d.evDual ≫ braid d.dual A) d.ev P).symm) ≪≫
    (α_ M (MonoidalBicategory.triangleOneCell (d.evDual ≫ braid d.dual A) d.ev) P).symm ≪≫
    whiskerRightIso (Cattrace.ZigzagBraided.passLoSnk M (d.evDual ≫ braid d.dual A) d.ev ≪≫
      Cattrace.ZigzagBraided.zbLoMapSnkIso (d.evDual ≫ braid d.dual A) (bigSqSnkNu d M)) P

/-- **`curl′`**: `M ⊙ Z(E* b′ X_P, E) ≅ Z°(E*, X_M b E) ⊙ P` — `curl′_br`, then
`ζ(E*, X_M b E)` (`zigzagIso`) inverted. Triangle-free. -/
def bigSqCurl' (P M : A ⟶ A) :
    M ≫ MonoidalBicategory.triangleOneCell (bigSqSrcLo d P) d.ev ≅ (upperEventsSnk d (lambdaEshRest d M)).T ≫ P :=
  bigSqCurlBr d P M ≪≫ whiskerRightIso (upperEventsSnk d (lambdaEshRest d M)).zigzagIso.symm P

/-! ### `Ω_L`, the transfer, the target cells -/

variable (M N P : A ⟶ A)

/-- **`Ω_L`**: `⟨N ⊙ (M ⊙ Z(E* b′ X_P, E))⟩ ⟶ ⟨P ⊙ (N ⊙ M)⟩⟩` — the re-bracketing, the raw
lower rotation `Γ(C, E; E* b′ X_P, E; N ⊙ M, U)`, the removal of the triangle `△_A⁻¹`, the seam of `λ_esh(P, N ⊙ M)`. -/
def bigSqOmegaL :
    d.sh.obj (N ≫ (M ≫ MonoidalBicategory.triangleOneCell (bigSqSrcLo d P) d.ev)) ⟶ d.esh.obj (P ≫ (N ≫ M)) :=
  d.sh.map ((α_ N M (MonoidalBicategory.triangleOneCell (bigSqSrcLo d P) d.ev)).inv ≫
      (N ≫ M) ◁ (ρ_ (MonoidalBicategory.triangleOneCell (bigSqSrcLo d P) d.ev)).inv) ≫
    (ShadowEvents.gammaLower (lowerEvents d) (bigSqEvLo d P) (N ≫ M) (𝟙 A)).hom ≫
    (bigSqEvLo d P).shMap ((λ_ ((lowerEvents d).T ≫ (N ≫ M))).hom ≫ d.triangle.inv ▷ (N ≫ M) ≫ (λ_ (N ≫ M)).hom) ≫
    (bigSqSeamAssoc d P (N ≫ M)).hom ≫ bigSqSeam d P (N ≫ M)

/-- **The transfer** `𝒳(e; X) = Γ(C, E; E* b′, b′ e; N, X)` for an UPPER sink `e : A ⊗ A* ⟶ I` and a
box `X`: the raw lower rotation from the genuine pair `(C, E)` to the braided pair of the upper events `(E*, e)`,
`Sh_{(C,E)}(N ⊙ Z(E* b′, b′ e) ⊙ X) ≅ Sh_{(E* b′, b′ e)}(X ⊙ T ⊙ N)`. -/
def bigSqTransfer (e : A ⊗ d.dual ⟶ unitObj B) (X : A ⟶ A) :
    (lowerEvents d).sh (N ≫ ((upperEventsSnk d e).braided.T ≫ X)) ≅ (upperEventsSnk d e).braided.sh (X ≫ ((lowerEvents d).T ≫ N)) :=
  ShadowEvents.gammaLower (lowerEvents d) (upperEventsSnk d e).braided N X

/-- **The target conversion of the propositions `FramesAgreeSrc` and `RightPullback`**:
from the target of the upper rotation of the right normal form,
`⟨⟨P ⊙ (Z°(G_M, C*) ⊙ (T ⊙ N))⟩⟩`, to the lower word at the braided pair `(E* b′, b′ C*)` at the box `(P ⊙ Z°(G_M, C*)) ⊙ (T ⊙ N)`:
the re-bracketing and `nuOpen` ALONE (no ζ: the `curl` of the left side already ends with `ζ(G_M, C*)⁻¹`). -/
def bigSqNuTgt :
    d.dsh.obj (P ≫ ((genSourceEvents d M).T ≫ (d.T ≫ N))) ≅ (upperEvents d).braided.sh ((P ≫ (genSourceEvents d M).T) ≫ ((lowerEvents d).T ≫ N)) :=
  (upperEvents d).shMapIso (α_ P (genSourceEvents d M).T (d.T ≫ N)).symm ≪≫
    (upperEvents d).nuOpen ((P ≫ (genSourceEvents d M).T) ≫ (d.T ≫ N))

/-- **`rem △ ; nuClose ; seam`**: from the target of the transfer at the sink
`X_M b E` and the box `P`, `Sh_{(E* b′, b′ X_M b E)}(P ⊙ T ⊙ N)`, to `⟨(P ⊙ N) ⊙ M⟩⟩` — remove the triangle (`△_A⁻¹`), close the two
braidings by the syllepsis (`nuOpen⁻¹`), the seam of `λ_esh(P ⊙ N, M)`. -/
def bigSqRemTail :
    (upperEventsSnk d (lambdaEshRest d M)).braided.sh (P ≫ ((lowerEvents d).T ≫ N)) ⟶ d.esh.obj ((P ≫ N) ≫ M) :=
  (upperEventsSnk d (lambdaEshRest d M)).braided.shMap (P ◁ (d.triangle.inv ▷ N ≫ (λ_ N).hom)) ≫
    ((upperEventsSnk d (lambdaEshRest d M)).nuOpen (P ≫ N)).inv ≫ bigSqSeam d (P ≫ N) M

/-- The removal of the braided zigzag `Z(E* b′, b′ C*)`: `ζ(E*, C*)⁻¹`, the re-bracketing `Z°(E*, C*) ≅ T*`, `(△*_A)⁻¹`. -/
def bigSqDropBr : (upperEvents d).braided.T ⟶ 𝟙 A :=
  (upperEvents d).zigzagIso.inv ≫ (bigSqTStarIso d).inv ≫ d.triangleStarInv

/-- **`ρ`**:
`Z(E* b′, b′ C*) ⊙ (P ⊙ Z°(G_M, C*)) ⟹ Z(E* b′, b′ X_M b E) ⊙ P` — drop the braided zigzag, `xiBA`, then `ζ(E*, X_M b E)`. -/
def bigSqRho :
    (upperEvents d).braided.T ≫ (P ≫ (genSourceEvents d M).T) ⟶ (upperEventsSnk d (lambdaEshRest d M)).braided.T ≫ P :=
  bigSqDropBr d ▷ (P ≫ (genSourceEvents d M).T) ≫ (λ_ (P ≫ (genSourceEvents d M).T)).hom ≫ bigSqXiBA d P M ≫
    (upperEventsSnk d (lambdaEshRest d M)).zigzagIso.hom ▷ P

end

end TwoDualizableData

end Cattrace
