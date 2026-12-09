import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSource
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The scalar-head square of the raw lower rotation at its second pair: the carriers, the three squares and their pasting

Five definitions, four propositions and one theorem (typed and proved by SHEAF G4 hand N3C, 2026-12-02). Everything is stated over raw
events `dR : ShadowEvents R`, `dS : ShadowEvents S` (a 0-cell `A'`, a source `C : I ⟶ A ⊗ A'`, a sink `E : A' ⊗ A ⟶ I`, no zigzag relation),
1-cells `M : R ⟶ S`, `N : S ⟶ R` and a scalar `s : I ⟶ I`: no shadow datum, no triangle 2-cell. `sh_A(g) = C ⊙ (g ⊗ U_{A'}) ⊙ b_{A,A'} ⊙ E` is
the lower word `d.sh g`, `Z_A = d.T` the zigzag 1-cell, `Φ_{R,S}(M, N)` the lower necklace `necklaceLower dR dS M N`, and

  `γ = κ_{R,S}(M, N) ≪≫ σ_{R,S}(M, N) ≪≫ κ_{S,R}(N, M)⁻¹ : sh_R(M ⊙ Z_S ⊙ N) ≅ sh_S(N ⊙ Z_R ⊙ M)`

is the raw lower rotation `gammaLower`, with `kappaLower`, `sigmaLower` and `necklaceLower`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`). The source of the SECOND events is replaced by a scalar-headed
one, `s ⊙ C_S` (`dS.withSource (s ≫ dS.coev)`, with `withSource` (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource`)):
it is the source inside the zigzag `Z_S` of the source word and the closing source of the target word. The scalar is carried to the LEFT
end of each of the four words of the rotation:

| word | carrier |
|---|---|
| `sh_R(M ⊙ Z(s ⊙ C_S, E_S) ⊙ N)` | `scHd` |
| `Φ_{R,S}(M, N)` with the sources `(s ⊙ C_S) ⊗ C_R` | `neckHeadLo` |
| `Φ_{S,R}(N, M)` with the sources `C_R ⊗ (s ⊙ C_S)` | `neckHeadSwapLo` |
| `sh_S(N ⊙ Z_R ⊙ M)` with the source `s ⊙ C_S` | one associator `α_ s C_S (…)` |

The definitions (2-isomorphisms):
* `boxExitHeadLo d s : C ⊙ (scalarBoxL s ⊗ U_{A'}) ≅ s ⊙ C` — `scalarBoxLTensorRight A A' s`, the inverse of `scalarBoxLNat C s`,
  `scalarBoxLUnit s`;
* `scBoxHeadLo d s g : sh_A(scalarBoxL s ⊙ g) ≅ s ⊙ sh_A(g)` — the inverse tensorator `tensorRightComp (scalarBoxL s) g A'`, then
  `boxExitHeadLo d s`; no braiding is crossed;
* `scHd dR dS s M N : sh_R(M ⊙ Z(s ⊙ C_S, E_S) ⊙ N) ≅ s ⊙ sh_R(M ⊙ Z_S ⊙ N)` — `zigScalarHead C_S E_S s` in the box slot of the word, the
  left box passing `M` by the inverse of `scalarBoxLNat M s` (both under `Cattrace.ScalarBox.shLoMapIso`), then `scBoxHeadLo dR s`;
* `neckHeadLo dR dS s M N : Φ_{R,S}(M, N) at the source s ⊙ C_S ≅ s ⊙ Φ_{R,S}(M, N)` — `sourceHeadLFst C_S C_R s` whiskered by the rest of
  the necklace;
* `neckHeadSwapLo dR dS s M N : Φ_{S,R}(N, M) at the source s ⊙ C_S ≅ s ⊙ Φ_{S,R}(N, M)` — `sourceHeadLSnd C_R C_S s` whiskered by the rest
  of the necklace.

The propositions (equations of 2-cells; no proof of them in this module). The declaration docstrings mark them (C_h), (B_h), (A_h) and
(S1-raw):
* (C_h) `KappaInnerHeadSquareSnd dR dS s M N` — `κ_{R,S}(M, N)` at the source `s ⊙ C_S` (its INNER source, the one inside `Z_S`) followed
  by `neckHeadLo` equals `scHd` followed by `s ◁ κ_{R,S}(M, N)`;
* (B_h) `SigmaHeadSquareSnd dR dS s M N` — `σ_{R,S}(M, N)` at the source `s ⊙ C_S` followed by `neckHeadSwapLo` equals `neckHeadLo`
  followed by `s ◁ σ_{R,S}(M, N)`;
* (A_h) `KappaOuterHeadSquareSnd dR dS s M N` — `κ_{S,R}(N, M)` at the source `s ⊙ C_S` (its OUTER source) followed by `neckHeadSwapLo`
  equals the associator followed by `s ◁ κ_{S,R}(N, M)`;
* (S1-raw) `ScalarHeadSquareSnd dR dS s M N` — the scalar-head square: `γ` at the source `s ⊙ C_S` followed by the associator equals
  `scHd` followed by `s ◁ γ`.

**The theorem.** `scalarHeadSquareSnd_of`: the three squares (C_h), (B_h), (A_h) give (S1-raw). Proof: (A_h) is turned into the
equation for `κ_{S,R}(N, M)⁻¹`; `gammaLower` is unfolded into its three factors, and the three squares are used one after the other.

**The class.** Typed over and binding `SymmetricMonoidalBicategoryWeak`.

**The cells used.** `scalarBoxL`, `scalarBoxLNat`, `scalarBoxLUnit`, `scalarBoxLTensorRight`, `zigScalarHead`, `sourceHeadLFst` and
`sourceHeadLSnd` (`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`); `Cattrace.ScalarBox.shLoMapIso`
(`Cattrace.Bicategory.Monoidal.ScalarBox`); `tensorRightComp` (`Cattrace.Bicategory.Monoidal.Struct`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

section Lower

variable {A : B} (d : ShadowEvents A)

/-- The box `[s]_L ⊗ U_{A'}` behind the source leaves to the left: `C ≫ ([s]_L ⊗ U_{A'}) ≅ s ≫ C` — `scalarBoxLTensorRight`, the left
box passes the source (`scalarBoxLNat C s`, inverted), `scalarBoxLUnit` (the lower twin of `ShadowEventsUpper.boxExitHead`). -/
def boxExitHeadLo (s : unitObj B ⟶ unitObj B) :
    d.coev ≫ (scalarBoxL (X := A) s ⊗ₘ 𝟙 d.dual) ≅ s ≫ d.coev :=
  whiskerLeftIso d.coev (scalarBoxLTensorRight A d.dual s) ≪≫ (scalarBoxLNat d.coev s).symm ≪≫
    whiskerRightIso (scalarBoxLUnit s) d.coev

/-- A left scalar box at the HEAD of the box of a lower word leaves the word to the left: the split `tensorRightComp`, then
`boxExitHeadLo` (no braid is crossed; the lower twin of `ShadowEventsUpper.scBoxHeadMirror`). -/
def scBoxHeadLo (s : unitObj B ⟶ unitObj B) (g : A ⟶ A) :
    d.sh (scalarBoxL s ≫ g) ≅ s ≫ d.sh g :=
  whiskerLeftIso d.coev (whiskerRightIso (tensorRightComp (scalarBoxL s) g d.dual).symm (braid A d.dual ≫ d.ev)) ≪⊗≫
    whiskerRightIso (boxExitHeadLo d s) ((g ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ≪⊗≫
    Iso.refl (s ≫ d.sh g)

end Lower

variable {R S : B} (dR : ShadowEvents R) (dS : ShadowEvents S) (s : unitObj B ⟶ unitObj B)
  (M : R ⟶ S) (N : S ⟶ R)

/-- **The head extraction `scHd`** (the data of (S1-raw), over raw events): the scalar head of the source `s ≫ C_S` inside the zigzag
`Z(s ≫ C_S, E_S)` of the lower word of `dR`, carried out to the LEFT end of the word — `zigScalarHead` in the box slot, the left box
passes `M` (`scalarBoxLNat M s`, inverted), then `scBoxHeadLo`. An isomorphism. The lower twin of
`ShadowEventsUpper.scUpMirror`; the left twin of `Cattrace.ScalarBox.sc`. -/
def scHd :
    dR.sh (M ≫ ((dS.withSource (s ≫ dS.coev)).T ≫ N)) ≅ s ≫ dR.sh (M ≫ (dS.T ≫ N)) :=
  Cattrace.ScalarBox.shLoMapIso dR.coev dR.ev (whiskerLeftIso M (whiskerRightIso (zigScalarHead dS.coev dS.ev s) N ≪≫ α_ _ _ _)) ≪≫
    Cattrace.ScalarBox.shLoMapIso dR.coev dR.ev ((α_ M (scalarBoxL s) (dS.T ≫ N)).symm ≪≫
      whiskerRightIso (scalarBoxLNat M s).symm (dS.T ≫ N) ≪≫ α_ (scalarBoxL s) M (dS.T ≫ N)) ≪≫
    scBoxHeadLo dR s (M ≫ (dS.T ≫ N))

/-- **The carrier on `Φ_{R,S}(M, N)`**: the scalar head of the source `s ≫ C_S`, the FIRST source of the necklace, taken out to its left
end (`MonoidalBicategory.sourceHeadLFst` whiskered by the word behind the sources). -/
def neckHeadLo : necklaceLower dR (dS.withSource (s ≫ dS.coev)) M N ≅ s ≫ necklaceLower dR dS M N :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (sourceHeadLFst dS.coev dR.coev s)
      (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫
        lunit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- **The carrier on `Φ_{S,R}(N, M)`**: the scalar head of the source `s ≫ C_S`, the SECOND source of the swapped necklace
(`MonoidalBicategory.sourceHeadLSnd` whiskered by the word behind the sources). -/
def neckHeadSwapLo : necklaceLower (dS.withSource (s ≫ dS.coev)) dR N M ≅ s ≫ necklaceLower dS dR N M :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (sourceHeadLSnd dR.coev dS.coev s)
      (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ cyclicShift S dS.dual R dR.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫
        lunit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- **(C_h)** (a proposition, no proof here): `κ_{R,S}(M, N)` at its INNER source `s ≫ C_S` (the source inside the zigzag `Z_S`). -/
def KappaInnerHeadSquareSnd : Prop :=
  (kappaLower dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadLo dR dS s M N).hom =
    (scHd dR dS s M N).hom ≫ s ◁ (kappaLower dR dS M N).hom

/-- **(B_h)** (a proposition, no proof here): the swap `σ_{R,S}(M, N)` at the source `s ≫ C_S`. -/
def SigmaHeadSquareSnd : Prop :=
  (sigmaLower dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫ (neckHeadSwapLo dR dS s M N).hom =
    (neckHeadLo dR dS s M N).hom ≫ s ◁ (sigmaLower dR dS M N).hom

/-- **(A_h)** (a proposition, no proof here): `κ_{S,R}(N, M)` at its OUTER source `s ≫ C_S`, followed by the extraction
`neckHeadSwapLo`. -/
def KappaOuterHeadSquareSnd : Prop :=
  (kappaLower (dS.withSource (s ≫ dS.coev)) dR N M).hom ≫ (neckHeadSwapLo dR dS s M N).hom =
    (α_ s dS.coev (((N ≫ (dR.T ≫ M)) ⊗ₘ 𝟙 dS.dual) ≫ (braid S dS.dual ≫ dS.ev))).hom ≫
      s ◁ (kappaLower dS dR N M).hom

/-- **(S1-raw), the scalar-head square of the raw lower rotation at its second pair** (a proposition, no proof here): the rotation at
the source `s ≫ C_S` of the second pair, followed by the re-bracketing of the scalar-headed source of the target word, is the head
extraction `scHd` followed by the scalar whiskered on the rotation at `C_S`. -/
def ScalarHeadSquareSnd : Prop :=
  (gammaLower dR (dS.withSource (s ≫ dS.coev)) M N).hom ≫
      (α_ s dS.coev (((N ≫ (dR.T ≫ M)) ⊗ₘ 𝟙 dS.dual) ≫ (braid S dS.dual ≫ dS.ev))).hom =
    (scHd dR dS s M N).hom ≫ s ◁ (gammaLower dR dS M N).hom

/-- **(S1-raw) from the three named squares** (C_h), (B_h), (A_h). -/
theorem scalarHeadSquareSnd_of (hC : KappaInnerHeadSquareSnd dR dS s M N) (hB : SigmaHeadSquareSnd dR dS s M N)
    (hA : KappaOuterHeadSquareSnd dR dS s M N) : ScalarHeadSquareSnd dR dS s M N := by
  unfold KappaInnerHeadSquareSnd at hC
  unfold SigmaHeadSquareSnd at hB
  unfold KappaOuterHeadSquareSnd at hA
  have hA' : (kappaLower (dS.withSource (s ≫ dS.coev)) dR N M).inv ≫
        (α_ s dS.coev (((N ≫ (dR.T ≫ M)) ⊗ₘ 𝟙 dS.dual) ≫ (braid S dS.dual ≫ dS.ev))).hom =
      (neckHeadSwapLo dR dS s M N).hom ≫ s ◁ (kappaLower dS dR N M).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hA, Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id,
      Category.comp_id]
  unfold ScalarHeadSquareSnd
  simp only [gammaLower, Iso.trans_hom, Iso.symm_hom, Category.assoc, whiskerLeft_comp]
  rw [hA', reassoc_of% hB, reassoc_of% hC]

end Cattrace.ShadowEvents
