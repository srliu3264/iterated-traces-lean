import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Cells
import Cattrace.Bicategory.Monoidal.ShadowEvents.UpperInnerSource
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The scalar-head square of the upper rotation, from four named squares

Definitions, four named propositions and two theorems (typed and proved by SHEAF G4 hand N3B, 2026-12-02). Everything is typed over
and binds `SymmetricMonoidalBicategoryWeak`; the data are raw events `ShadowEventsUpper` (a 0-cell `A'`, a source `C' : I ⟶ A' ⊗ A`,
a sink `E' : A ⊗ A' ⟶ I`; no triangle 2-cell), from `Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`.

**The setting.** For events `dR`, `dS` on `R`, `S` and 1-cells `M : R ⟶ S`, `N : S ⟶ R`, the upper rotation `gammaUpper dR dS M N`
is `β_R⁻¹ ≪≫ κ°_{R,S}(M, N) ≪≫ σ° ≪≫ κ°_{S,R}(N, M)⁻¹ ≪≫ β_S`: the transports `transport` (`β`, between the mirror word
`shMirror X = C' ≫ ((U_{A'} ⊗ X) ≫ (b_{A',A} ≫ E'))` and the upper word `sh X`), the cells `kappaMirror` (`κ°`, from the mirror word
of `M ≫ T°_S ≫ N` to the mirrored necklace `necklaceMirror`, `Φ°`) and `sigmaMirror` (`σ°`) — all of
`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`; `T°` is the upper zigzag 1-cell `T` of the events. A SCALAR is `s : I ⟶ I`.
When the source of the first datum is headed by a scalar (`dR.withSource (s ≫ C'_R)`), the scalar is carried to the LEFT end of each
word of the rotation; the ladder of the resulting squares is what the declaration docstrings call N3°, and its squares
(T), (A°), (B°), (C°), (D°) are those below.

**The carriers** (definitions; the declaration docstrings call `neckHead`, `neckHeadSwap`, `scUpMirror` the carriers `c₁`, `c₂`,
`c₃′`).
* `shMirrorMapIso d φ` — a 2-isomorphism `φ` in the box slot of the mirror word.
* `boxExitHead d s : C' ≫ (U_{A'} ⊗ [s]) ≅ s ≫ C'` — the scalar box behind the source leaves to the left: `scalarBoxTensorLeft`,
  the inverse of `scalarBoxNat C' s`, `scalarBoxUnit s` (`Cattrace.Bicategory.Monoidal.ScalarBox`; `[s] = scalarBox s`).
* `scBoxHeadMirror d s g : shMirror ([s] ≫ g) ≅ s ≫ shMirror g` — a scalar box at the head of the box of a mirror word leaves the
  word: the split by the inverse of the tensorator `tensorLeftComp` (`Cattrace.Bicategory.Monoidal.Struct`), then `boxExitHead`.
* `neckHead dR dS s M N` — the scalar head of the FIRST source of the mirrored necklace `Φ°_{R,S}(M, N)` taken out to the left
  (`sourceHeadFst` of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Cells`, whiskered by the rest of the word).
* `neckHeadSwap dR dS s M N` — the same for the swapped necklace `Φ°_{S,R}(N, M)`, where `s ≫ C'_R` is the SECOND source
  (`sourceHeadSnd` of the same module).
* `scUpMirror dR dS s M N : sh°_S(N ≫ T°_{R,s} ≫ M) ≅ s ≫ sh°_S(N ≫ T°_R ≫ M)` (`T°_{R,s}` the zigzag with the source `s ≫ C'_R`) —
  two 2-cells in the box slot (`zigScalarUp` in the box; the box passes `N` by the inverse of `scalarBoxNat N s`; both of
  `Cattrace.Bicategory.Monoidal.ScalarBox`), then `scBoxHeadMirror`.

**The four named squares** (propositions; no proof in this module).
* (A°) `KappaMirrorOuterHeadSquare` — `κ°_{R,S}(M, N)` at its OUTER source `s ≫ C'_R`, followed by `neckHead`, is the associator
  followed by `s ◁ κ°_{R,S}(M, N)`.
* (B°) `SigmaMirrorHeadSquare` — `σ°` at the source `s ≫ C'_R`, followed by `neckHeadSwap`, is `neckHead` followed by `s ◁ σ°`.
* (C°) `KappaMirrorInnerHeadSquare` — `κ°_{S,R}(N, M)` at its INNER source `s ≫ C'_R` (the source inside the zigzag `T°_R`),
  followed by `neckHeadSwap`, is `scUpMirror` followed by `s ◁ κ°_{S,R}(N, M)`.
* (D°) `TransportScUpSquare` — the transport `β_S` of the target word, followed by the extraction `scUp`
  (`Cattrace.Bicategory.Monoidal.ScalarBox`), is `scUpMirror` followed by `s ◁ β_S`.

**The theorems.**
* (T) `transport_inv_head dR s X` — the inverse transport `β_R⁻¹` at the source `s ≫ C'_R`, followed by the associator, is the
  associator followed by `s ◁ β_R⁻¹`: the source left-whiskers the transport (Mathlib's `associator_naturality_right`).
* `scalarHead_of hA hB hC hD` — from the four squares: `gammaUpper` at the source `s ≫ C'_R`, followed by `scUp`, is the associator
  followed by `s ◁ gammaUpper dR dS M N`. Proof: `gammaUpper` and `gammaMirror` unfolded, (C°) inverted, then (D°), (C°), (B°),
  (A°), (T) rewritten in turn.

The four propositions are proved in `…ScalarTail.Upper.KappaOuter` (A°), a later module of this family (B°),
`…ScalarTail.Upper.KappaInner` with its four squares (C°) and `…ScalarTail.Upper.Transport` (D°), and assembled in a later module.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

section Mirror

variable {A : B} (d : ShadowEventsUpper A)

/-- A 2-isomorphism in the box slot of the mirror word `C' ⊙ ((U_{A'} ⊗ X) ⊙ (b_{A',A} ⊙ E'))`. -/
def shMirrorMapIso {X X' : A ⟶ A} (φ : X ≅ X') : d.shMirror X ≅ d.shMirror X' :=
  whiskerLeftIso d.coev
    (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) φ)) (braid d.dual A ≫ d.ev))

/-- The box `U_{A'} ⊗ [s]` behind the source leaves to the left: `C' ≫ (U_{A'} ⊗ [s]) ≅ s ≫ C'` — `Cattrace.ScalarBox.scalarBoxTensorLeft`, the box
passes the source (`Cattrace.ScalarBox.scalarBoxNat C' s`, inverted), `Cattrace.ScalarBox.scalarBoxUnit` (the last three factors of `scBoxHeadUp`). -/
def boxExitHead (s : unitObj B ⟶ unitObj B) :
    d.coev ≫ (𝟙 d.dual ⊗ₘ scalarBox (X := A) s) ≅ s ≫ d.coev :=
  whiskerLeftIso d.coev (scalarBoxTensorLeft d.dual A s) ≪≫ (scalarBoxNat d.coev s).symm ≪≫
    whiskerRightIso (scalarBoxUnit s) d.coev

/-- A scalar box at the HEAD of the box of a mirror word leaves the word to the left: the split `tensorLeftComp`, then `boxExitHead`
(the mirror-word twin of `scBoxHeadUp`: no braid is crossed). -/
def scBoxHeadMirror (s : unitObj B ⟶ unitObj B) (g : A ⟶ A) :
    d.shMirror (scalarBox s ≫ g) ≅ s ≫ d.shMirror g :=
  whiskerLeftIso d.coev (whiskerRightIso (tensorLeftComp d.dual (scalarBox s) g).symm (braid d.dual A ≫ d.ev)) ≪⊗≫
    whiskerRightIso (boxExitHead d s) ((𝟙 d.dual ⊗ₘ g) ≫ (braid d.dual A ≫ d.ev)) ≪⊗≫
    Iso.refl (s ≫ d.shMirror g)

end Mirror

variable {R S : B} (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (s : unitObj B ⟶ unitObj B)
  (M : R ⟶ S) (N : S ⟶ R)

/-- **The carrier `c₁`**: the scalar head of the source `s ≫ C'_R`, taken out of the mirrored necklace `Φ°_{R,S}(M, N)` to its left end
(`MonoidalBicategory.sourceHeadFst` whiskered by the word behind the sources). -/
def neckHead : necklaceMirror (dR.withSource (s ≫ dR.coev)) dS M N ≅ s ≫ necklaceMirror dR dS M N :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (sourceHeadFst dR.coev dS.coev s)
      (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫
        runit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- **The carrier `c₂`**: the scalar head of the source `s ≫ C'_R`, taken out of the swapped mirrored necklace `Φ°_{S,R}(N, M)`, where it
is the SECOND source (`MonoidalBicategory.sourceHeadSnd` whiskered by the word behind the sources). -/
def neckHeadSwap : necklaceMirror dS (dR.withSource (s ≫ dR.coev)) N M ≅ s ≫ necklaceMirror dS dR N M :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (sourceHeadSnd dS.coev dR.coev s)
      (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ cyclicShiftMirror S dS.dual R dR.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫
        runit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- **The carrier `c₃′`**: the extraction `Cattrace.ScalarBox.scUp` read on the MIRROR word `sh°_S(N ⊙ T°_R ⊙ M)` — the same two box-slot
2-cells (`Cattrace.ScalarBox.zigScalarUp` in the box; the box passes `N`), now under `U_{S'} ⊗ −`, then `scBoxHeadMirror`. -/
def scUpMirror :
    dS.shMirror (N ≫ ((dR.withSource (s ≫ dR.coev)).T ≫ M)) ≅ s ≫ dS.shMirror (N ≫ (dR.T ≫ M)) :=
  shMirrorMapIso dS (whiskerLeftIso N (whiskerRightIso (zigScalarUp dR.coev dR.ev s) M ≪≫ α_ _ _ _)) ≪≫
    shMirrorMapIso dS ((α_ N (scalarBox s) (dR.T ≫ M)).symm ≪≫
      whiskerRightIso (scalarBoxNat N s).symm (dR.T ≫ M) ≪≫ α_ (scalarBox s) N (dR.T ≫ M)) ≪≫
    scBoxHeadMirror dS s (N ≫ (dR.T ≫ M))

/-- **(A°)** (a proposition; no proof here): `κ°_{R,S}(M, N)` at the OUTER source `s ≫ C'_R`, followed by the extraction `neckHead`. -/
def KappaMirrorOuterHeadSquare : Prop :=
  (kappaMirror (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHead dR dS s M N).hom =
    (α_ s dR.coev ((𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ≫ (braid dR.dual R ≫ dR.ev))).hom ≫
      s ◁ (kappaMirror dR dS M N).hom

/-- **(B°)** (a proposition; no proof here): the swap `σ°_{R,S}(M, N)` at the source `s ≫ C'_R`. -/
def SigmaMirrorHeadSquare : Prop :=
  (sigmaMirror (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (neckHeadSwap dR dS s M N).hom =
    (neckHead dR dS s M N).hom ≫ s ◁ (sigmaMirror dR dS M N).hom

/-- **(C°)** (a proposition; no proof here): `κ°_{S,R}(N, M)` at its INNER source `s ≫ C'_R` (the source inside the zigzag `T°_R`). -/
def KappaMirrorInnerHeadSquare : Prop :=
  (kappaMirror dS (dR.withSource (s ≫ dR.coev)) N M).hom ≫ (neckHeadSwap dR dS s M N).hom =
    (scUpMirror dR dS s M N).hom ≫ s ◁ (kappaMirror dS dR N M).hom

/-- **(D°)** (a proposition; no proof here): the transport `β_S` of the target word against the extraction `Cattrace.ScalarBox.scUp` — the one
place where the scalar crosses the braid. -/
def TransportScUpSquare : Prop :=
  (dS.transport (N ≫ ((dR.withSource (s ≫ dR.coev)).T ≫ M))).hom ≫
      (Cattrace.ScalarBox.scUp dS.coev dS.ev dR.coev dR.ev s N M).hom =
    (scUpMirror dR dS s M N).hom ≫ s ◁ (dS.transport (N ≫ (dR.T ≫ M))).hom

/-- **(T)**: the inverse transport `β_R⁻¹` at the source `s ≫ C'_R` — the source left-whiskers it (naturality of the associator). -/
theorem transport_inv_head (X : R ⟶ R) :
    ((dR.withSource (s ≫ dR.coev)).transport X).inv ≫
        (α_ s dR.coev ((𝟙 dR.dual ⊗ₘ X) ≫ (braid dR.dual R ≫ dR.ev))).hom =
      (α_ s dR.coev (braid dR.dual R ≫ ((X ⊗ₘ 𝟙 dR.dual) ≫ dR.ev))).hom ≫ s ◁ (dR.transport X).inv := by
  unfold transport
  simp only [whiskerLeftIso_inv]
  exact associator_naturality_right _ _ _

/-- **The scalar-head square of the raw upper rotation, from the four named squares** (A°), (B°), (C°), (D°): the rotation at the
source `s ≫ C'_R` followed by `Cattrace.ScalarBox.scUp` is the re-bracketing followed by the scalar whiskered on the rotation at `C'_R`. -/
theorem scalarHead_of (hA : KappaMirrorOuterHeadSquare dR dS s M N) (hB : SigmaMirrorHeadSquare dR dS s M N)
    (hC : KappaMirrorInnerHeadSquare dR dS s M N) (hD : TransportScUpSquare dR dS s M N) :
    (gammaUpper (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (Cattrace.ScalarBox.scUp dS.coev dS.ev dR.coev dR.ev s N M).hom =
      (α_ s dR.coev (braid dR.dual R ≫ (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ dR.ev))).hom ≫
        s ◁ (gammaUpper dR dS M N).hom := by
  have hT := transport_inv_head dR s (M ≫ (dS.T ≫ N))
  unfold KappaMirrorOuterHeadSquare at hA
  unfold SigmaMirrorHeadSquare at hB
  unfold KappaMirrorInnerHeadSquare at hC
  unfold TransportScUpSquare at hD
  have hC' : (kappaMirror dS (dR.withSource (s ≫ dR.coev)) N M).inv ≫ (scUpMirror dR dS s M N).hom =
      (neckHeadSwap dR dS s M N).hom ≫ s ◁ (kappaMirror dS dR N M).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hC, Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id,
      Category.comp_id]
  simp only [gammaUpper, gammaMirror, Iso.trans_hom, Iso.symm_hom, Category.assoc, whiskerLeft_comp]
  rw [hD, reassoc_of% hC', reassoc_of% hB, reassoc_of% hA, reassoc_of% hT]

end Cattrace.ShadowEventsUpper
