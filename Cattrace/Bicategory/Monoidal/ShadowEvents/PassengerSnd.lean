import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSource
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic

/-!
# A passenger in an event of the second datum of the raw lower rotation: the two statements

Definitions, three `rfl` theorems and two propositions (typed by SHEAF G4 hand CCL, 2026-12-02), binding
`SymmetricMonoidalBicategoryWeak`. The data are raw events `dR`, `dS` on `R`, `S` (`ShadowEvents`,
`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`: a 0-cell `R'`, a source `C'`, a sink `E'`, no triangle 2-cell) and 1-cells
`M : R ⟶ S`, `N : S ⟶ R`; `gammaLower dR dS M N` is the raw lower rotation, `sh` the closed word, `T` the zigzag 1-cell.

A PASSENGER is a box `z` read inside an event: in a sink, the event `(U_{R'} ⊗ z) ≫ E'` (`withSink`,
`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`); in a source, the event `C' ≫ (z ⊗ U_{R'})` (`withSource`,
`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource`).

**The closure-level cells** (definitions).
* `shMapIso θ : sh X ≅ sh Y` — the closed word on an isomorphism of boxes; `shMapIso_hom`: it is `shMap`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural`) on the two directions (`rfl`).
* `shPassSnk z X : (dR.withSink ((U_{R'} ⊗ z) ≫ E')).sh X ≅ dR.sh (X ≫ z)` — the passenger at the closure sink: the box through the
  crossing (`braidNat z U_{R'}`, `Cattrace.Bicategory.Monoidal.Weak.Braided`), then a tensorator.
* `shPassSrc z X : (dR.withSource (C' ≫ (z ⊗ U_{R'}))).sh X ≅ dR.sh (z ≫ X)` — the passenger at the closure source: a tensorator.
* `zbLoMapSnk_eq_zigSinkMap`, `zbLoMapSrc_eq_zigSourceMap` (`rfl`) — the maps `Cattrace.ZigzagBraided.zbLoMapSnk`, `Cattrace.ZigzagBraided.zbLoMapSrc` of the lower zigzag
  on a 2-cell of its sink and of its source (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`) are `zigSinkMap`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare`) and `zigSourceMap`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource`).

**The two statements** (propositions; no proof here), for a passenger `z : S ⟶ S` in an event of the SECOND datum; the declaration
docstrings call them (P″), and write (LS), (LC) for the zigzag-level passenger isomorphisms `Cattrace.ZigzagBraided.passLoSnk`, `Cattrace.ZigzagBraided.passLoSrc` of
`Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`.
* `GammaPassSnkSnd dR dS z M N` — the rotation at the sink `(U_{S'} ⊗ z) ≫ E'_S` of the second datum equals: `shMapIso` of the inverse
  of `Cattrace.ZigzagBraided.passLoSnk` in the box (with re-bracketings), the rotation `gammaLower dR dS (M ≫ z) N` with the passenger after `M`, a
  re-bracketing under `sh`, and the inverse of `shPassSnk`.
* `GammaPassSrcSnd dR dS z M N` — the rotation at the source `C'_S ≫ (z ⊗ U_{S'})` of the second datum equals: `shMapIso` of the
  inverse of `Cattrace.ZigzagBraided.passLoSrc` in the box, the rotation `gammaLower dR dS M (z ≫ N)` with the passenger before `N`, a re-bracketing
  under `sh`, and the inverse of `shPassSrc`.

No triangle 2-cell occurs in either statement.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S)

/-- The closed word on an isomorphism of boxes (`shMap` on isomorphisms). -/
def shMapIso {X Y : R ⟶ R} (θ : X ≅ Y) : dR.sh X ≅ dR.sh Y :=
  whiskerLeftIso dR.coev
    (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod θ (Iso.refl (𝟙 dR.dual)))) (braid R dR.dual ≫ dR.ev))

/-- `shMapIso` is `shMap` on the two directions. -/
theorem shMapIso_hom {X Y : R ⟶ R} (θ : X ≅ Y) : (dR.shMapIso θ).hom = dR.shMap θ.hom := rfl

/-- **The passenger at the closure SINK**: `sh_{(C', (U_{R'} ⊗ z) ⊙ E')}(X) ≅ sh_{(C', E')}(X ⊙ z)` — the box through the crossing
(`braidNat z U_{R'}`), then the tensorator of `− ⊗ U_{R'}`. -/
def shPassSnk (z X : R ⟶ R) : (dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)).sh X ≅ dR.sh (X ≫ z) :=
  whiskerLeftIso dR.coev (whiskerLeftIso (X ⊗ₘ 𝟙 dR.dual)
      ((α_ (braid R dR.dual) (𝟙 dR.dual ⊗ₘ z) dR.ev).symm ≪≫
        whiskerRightIso (braidNat z (𝟙 dR.dual)).symm dR.ev ≪≫ α_ (z ⊗ₘ 𝟙 dR.dual) (braid R dR.dual) dR.ev) ≪≫
    (α_ (X ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dR.dual) (braid R dR.dual ≫ dR.ev)).symm ≪≫
    whiskerRightIso (tensorRightComp X z dR.dual) (braid R dR.dual ≫ dR.ev))

/-- **The passenger at the closure SOURCE**: `sh_{(C' ⊙ (z ⊗ U_{R'}), E')}(X) ≅ sh_{(C', E')}(z ⊙ X)` — the tensorator of `− ⊗ U_{R'}`. -/
def shPassSrc (z X : R ⟶ R) : (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))).sh X ≅ dR.sh (z ≫ X) :=
  α_ dR.coev (z ⊗ₘ 𝟙 dR.dual) ((X ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ≪≫
    whiskerLeftIso dR.coev
      ((α_ (z ⊗ₘ 𝟙 dR.dual) (X ⊗ₘ 𝟙 dR.dual) (braid R dR.dual ≫ dR.ev)).symm ≪≫
        whiskerRightIso (tensorRightComp z X dR.dual) (braid R dR.dual ≫ dR.ev))

/-- The map `Cattrace.ZigzagBraided.zbLoMapSnk` of the lower zigzag on a 2-cell of its sink is `zigSinkMap` (the same 2-cell under two names; by `rfl`). -/
theorem zbLoMapSnk_eq_zigSinkMap {e' : dR.dual ⊗ R ⟶ unitObj B} (φ : dR.ev ⟶ e') :
    Cattrace.ZigzagBraided.zbLoMapSnk dR.coev φ = zigSinkMap dR φ := rfl

/-- The map `Cattrace.ZigzagBraided.zbLoMapSrc` of the lower zigzag on a 2-cell of its source is `zigSourceMap` (by `rfl`). -/
theorem zbLoMapSrc_eq_zigSourceMap {c' : unitObj B ⟶ R ⊗ dR.dual} (χ : dR.coev ⟶ c') :
    Cattrace.ZigzagBraided.zbLoMapSrc χ dR.ev = zigSourceMap dR χ := rfl

section Statements

variable (z : S ⟶ S) (M : R ⟶ S) (N : S ⟶ R)

/-- **(P″), sink** (a proposition; no proof in this module): the raw rotation with the passenger `z` in the SINK of its
second datum is the rotation with `z` after `M`:
`Γ(dR; (C'_S, (U ⊗ z) ⊙ E'_S); M, N) = sh_R(M ◁ ((LS)⁻¹ ▷ N)) ; Γ(dR; dS; M ⊙ z, N) ; sh_S(a) ; (shPassSnk)⁻¹`. -/
def GammaPassSnkSnd : Prop :=
  gammaLower dR (dS.withSink ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)) M N =
    dR.shMapIso
        (whiskerLeftIso M (whiskerRightIso (Cattrace.ZigzagBraided.passLoSnk z dS.coev dS.ev).symm N ≪≫ α_ z dS.T N) ≪≫
          (α_ M z (dS.T ≫ N)).symm) ≪≫
      gammaLower dR dS (M ≫ z) N ≪≫
      dS.shMapIso (whiskerLeftIso N (α_ dR.T M z).symm ≪≫ (α_ N (dR.T ≫ M) z).symm) ≪≫
      (dS.shPassSnk z (N ≫ (dR.T ≫ M))).symm

/-- **(P″), source** (a proposition; no proof in this module): the raw rotation with the passenger `z` in the SOURCE of its
second datum is the rotation with `z` before `N`:
`Γ(dR; (C'_S ⊙ (z ⊗ U), E'_S); M, N) = sh_R(M ◁ ((LC)⁻¹ ▷ N)) ; Γ(dR; dS; M, z ⊙ N) ; sh_S(a) ; (shPassSrc)⁻¹`. -/
def GammaPassSrcSnd : Prop :=
  gammaLower dR (dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))) M N =
    dR.shMapIso (whiskerLeftIso M (whiskerRightIso (Cattrace.ZigzagBraided.passLoSrc dS.coev dS.ev z).symm N ≪≫ α_ dS.T z N)) ≪≫
      gammaLower dR dS M (z ≫ N) ≪≫
      dS.shMapIso (α_ z N (dR.T ≫ M)) ≪≫
      (dS.shPassSrc z (N ≫ (dR.T ≫ M))).symm

end Statements

end Cattrace.ShadowEvents
