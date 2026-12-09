import Cattrace.Paper.UmbraSquareBWeak.LeftHalfScalar
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSource
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.LeftHalf

/-!
# Scalar squares of the raw rearrangement at its SECOND pair — statements only

Four named propositions and one pair of events; this module holds no theorem and no `sorry`. The raw
rearrangement is `Γ = gammaLower dR dS M N : sh_R(M ≫ dS.T ≫ N) ≅ sh_S(N ≫ dR.T ≫ M)`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`) for events `dR : ShadowEvents R`, `dS : ShadowEvents S` and
1-cells `M : R ⟶ S`, `N : S ⟶ R`; `s : I ⟶ I` is a scalar and `[s] = scalarBox s` its scalar box. The cells `sc`, `scBox`, `scBoxEnd`,
`shLoMapIso` are those of `Cattrace.Bicategory.Monoidal.ScalarBox`, the re-bracketing `shTailIso` is
that of `Cattrace.Paper.UmbraSquareBWeak.LeftHalf`. Typed over `[SymmetricMonoidalBicategoryWeak B]`, in the namespaces
`Cattrace.ShadowEvents` and `Cattrace.TwoDualizableData` (typed by SHEAF G4 hand N3, 2026-12-02).

The sink `dS.ev` of the second pair is the inner sink of the source word of `Γ` and the closing sink of its target word. (The
proposition `ScalarTailSquare` of `Cattrace.Paper.UmbraSquareBWeak.LeftHalfScalar`, which the docstrings of this family of
modules call N3, is the same statement at the sink of the FIRST pair; the docstrings here write (N3″) for the second pair.)

* `ScalarTailSquareSnd dR dS s M N` (called the TAIL form in the docstrings) — `Γ` at the sink `dS.ev ≫ s`, followed by the re-bracketing
  `dS.shTailIso s (N ≫ dR.T ≫ M)` of the target word, equals the extraction `sc dR.coev dR.ev dS.coev dS.ev s M N` of the scalar from
  the zigzag box of the source word, followed by `Γ` at `dS.ev`, whiskered by `s`. (Proved in
  a later module of this family.)
* `ScalarBoxSndSquare dR dS s M N` — `Γ` with the second box `N ≫ [s]`, followed by the extraction `scBox` of the box from the
  target word (after an associator under the shadow word), equals the extraction `scBoxEnd dR.coev dR.ev s (M ≫ dS.T ≫ N)` of the box from the end of the source word (after
  two associators under the shadow word), followed by `Γ`, whiskered by `s`.
* `TwoDualizableData.lowerEventsBraidedUpper d : ShadowEvents A` — for a 2-dualizable datum `d` at `A`: the events with the 0-cell
  `d.dual`, the source `d.evDual ≫ b_{A*,A}` and the sink `b_{A*,A} ≫ d.coevDual` (`b` the braiding).
* `ScalarTailSquareSnd_braidedUpper d M N P` — the proposition `ScalarTailSquareSnd` at the first pair `lowerEvents d`
  (`Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink`), the second pair `lowerEventsBraidedUpper d`, the scalar
  `(lowerEvents d).sh M` (the shadow word of `M`) and the boxes `N`, `P`.
* `ScalarHeadUnitSquare d s X op` (the docstring's (S1): a scalar HEAD `s ≫ d.coev` at the source of the second pair, second box
  `𝟙 A`) — for a 2-isomorphism `op : [s] ≅ ((lowerEvents d).withSource (s ≫ d.coev)).T`, an explicit parameter: `X ◁ op ▷ 𝟙` under the
  shadow word, then `Γ` at the pairs `lowerEvents d`, `(lowerEvents d).withSource (s ≫ d.coev)` and the boxes `X`, `𝟙 A`, then an associator
  and, behind `s`, the removal of the triangle `d.triangle` under the shadow word, equal the extraction `scBox d.coev d.ev s X (𝟙 A)`
  followed by a right unitor under the shadow word, whiskered by `s`, and the braiding `β_` of the scalars `(lowerEvents d).sh X` and `s`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- **(N3″), TAIL form** (a proposition; no proof in this module): the raw rotation at the sink `E'_S ≫ s` of its SECOND pair, followed by the
re-bracketing `sh_{(C'_S, E'_S ≫ s)}(X) ≅ sh_S(X) ≫ s` of the target word, is the extraction `Cattrace.ScalarBox.sc` of the scalar from the zigzag
`Z(C'_S, E'_S ≫ s)` of the source word `sh_R(M ⊙ Z ⊙ N)`, followed by the rotation at `E'_S`, whiskered by `s`. -/
def ScalarTailSquareSnd : Prop :=
  (gammaLower dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (dS.shTailIso s (N ≫ (dR.T ≫ M))).hom =
    (Cattrace.ScalarBox.sc dR.coev dR.ev dS.coev dS.ev s M N).hom ≫ (gammaLower dR dS M N).hom ▷ s

/-- **The box square of the second box** (a proposition; no proof in this module): the raw rotation commutes with the extraction of a scalar box
standing at the end of its second box — in the target word `sh_S(N ⊙ [s] ⊙ Z_R ⊙ M)` the box is between `N` and `Z_R ⊙ M`
(`Cattrace.ScalarBox.scBox`), in the source word `sh_R((M ⊙ Z_S ⊙ N) ⊙ [s])` it is at the end (`Cattrace.ScalarBox.scBoxEnd`). -/
def ScalarBoxSndSquare : Prop :=
  (gammaLower dR dS M (N ≫ Cattrace.ScalarBox.scalarBox s)).hom ≫
      (Cattrace.ScalarBox.shLoMapIso dS.coev dS.ev (α_ N (Cattrace.ScalarBox.scalarBox s) (dR.T ≫ M))).hom ≫
      (Cattrace.ScalarBox.scBox dS.coev dS.ev s N (dR.T ≫ M)).hom =
    (Cattrace.ScalarBox.shLoMapIso dR.coev dR.ev
        (whiskerLeftIso M (α_ dS.T N (Cattrace.ScalarBox.scalarBox s)).symm ≪≫ (α_ M (dS.T ≫ N) (Cattrace.ScalarBox.scalarBox s)).symm)).hom ≫
      (Cattrace.ScalarBox.scBoxEnd dR.coev dR.ev s (M ≫ (dS.T ≫ N))).hom ≫ (gammaLower dR dS M N).hom ▷ s

end ShadowEvents

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B} (d : TwoDualizableData A)

/-- The braided upper pair of `d` read as LOWER events: source `E* ⊙ b′ : I ⟶ A ⊗ A*`, sink `b′ ⊙ C* : A* ⊗ A ⟶ I`
(`b′ = b_{A*,A}`). -/
abbrev lowerEventsBraidedUpper : ShadowEvents A :=
  ⟨d.dual, d.evDual ≫ braid d.dual A, braid d.dual A ≫ d.coevDual⟩

/-- **(N3″) at the braided upper pair of a 2-dualizable datum**, TAIL form: first pair `(C, E)`, second pair `(E* ⊙ b′, b′ ⊙ C*)`, the scalar `⟨M⟩`
(the lower shadow word of `M`), boxes `N`, `P`. -/
def ScalarTailSquareSnd_braidedUpper (M N P : A ⟶ A) : Prop :=
  ShadowEvents.ScalarTailSquareSnd (lowerEvents d) (lowerEventsBraidedUpper d) ((lowerEvents d).sh M) N P

/-- **(S1), the scalar HEAD at the source of the second pair, second box `U`** (a proposition; no proof in this module),
for a 2-cell `op : [s] ≅ Z(s ⊙ C, E)` opening the scalar box `Cattrace.ScalarBox.scalarBox s` into the lower zigzag with the scalar-headed source (an EXPLICIT
PARAMETER): `⟨X ◁ op⟩`, the raw rotation
`Γ(C, E; s ⊙ C, E; X, U) : ⟨X ⊙ Z(s ⊙ C, E) ⊙ U⟩ ≅ sh_{(s ⊙ C, E)}(U ⊙ T ⊙ X)`, the re-bracketing of the scalar-headed source and the removal
of the triangle `T ≅ U` — together — are the extraction `Cattrace.ScalarBox.scBox` of the box from `⟨X ⊙ [s] ⊙ U⟩` followed by the symmetry
`γ_T : ⟨X⟩ ⊙ s ≅ s ⊙ ⟨X⟩` of `B(I, I)`. -/
def ScalarHeadUnitSquare (s : unitObj B ⟶ unitObj B) (X : A ⟶ A)
    (op : Cattrace.ScalarBox.scalarBox (X := A) s ≅ ((lowerEvents d).withSource (s ≫ d.coev)).T) : Prop :=
  (Cattrace.ScalarBox.shLoMapIso d.coev d.ev (whiskerLeftIso X (whiskerRightIso op (𝟙 A)))).hom ≫
      (ShadowEvents.gammaLower (lowerEvents d) ((lowerEvents d).withSource (s ≫ d.coev)) X (𝟙 A)).hom ≫
      (α_ s d.coev _).hom ≫
      s ◁ (Cattrace.ScalarBox.shLoMapIso d.coev d.ev (λ_ _ ≪≫ whiskerRightIso d.triangle.symm X ≪≫ λ_ X)).hom =
    (Cattrace.ScalarBox.scBox d.coev d.ev s X (𝟙 A)).hom ≫ (Cattrace.ScalarBox.shLoMapIso d.coev d.ev (ρ_ X)).hom ▷ s ≫
      (β_ ((lowerEvents d).sh X) s).hom

end TwoDualizableData

end Cattrace
