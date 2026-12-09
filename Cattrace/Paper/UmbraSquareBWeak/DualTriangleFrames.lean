import Cattrace.Bicategory.Monoidal.DualTriangleCompare
import Cattrace.Bicategory.Monoidal.DualTriangleCompareMirror
import Cattrace.Bicategory.AdjunctionTransport
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.UmbraSquareBWeak.Theta
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TensorInterchange
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TriangleStar
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.ShadowEitherSide

/-!
# The dual-triangle squares in the frames of the two columns of `big_square_weak`

Fourteen definitions and fifteen theorems, proved, no `sorry`, with two `example`s (typed and proved by SHEAF G4 hand DT, 2026-12-02).
The landed square `dualTriangleCompare` (Figure 6.25 of Campbell–Ponto, `fig:dual_triangle_compare`) and its mirror are whiskered by
the frame of a zigzag box with a generalized sink, respectively a generalized source, and each side that the columns of
`big_square_weak` hold is rewritten from the unit and counit of the composite adjunctions into the columns' own cells.

## Notation

`B` is a weak symmetric monoidal bicategory, `I` its unit 0-cell, `U_X` an identity 1-cell, `L`, `R`, `a` the unitors and the
associator, `L•`, `R•`, `a•` their adjoint inverses; `d : TwoDualizableData A` (`Cattrace.Bicategory.Monoidal.TwoDualizable`) with the
events `C = d.coev`, `E = d.ev`, `E* = d.evDual`, `C* = d.coevDual`, the unit `C_E = d.evUnit : U ⟹ E ⊙ E*` and the counit
`P_C = d.coevCounit : C* ⊙ C ⟹ U`; `△_A = d.triangle : U_A ≅ T` with `T = d.T` (`Cattrace.Bicategory.Monoidal.Dualizable`),
`△*_A = d.triangleStar : U_A ⟹ T*` with its inverse `d.triangleStarInv` (`Cattrace.Bicategory.Monoidal.TriangleStar`) and `T* = d.TStar`.
`𝖯 = d.splitP`, `𝖯* = d.splitPStar`, `𝖰 = d.splitQ = (U_A ⊗ E) ⊙ R_A`, `𝖰* = d.splitQStar = R•_A ⊙ (U_A ⊗ E*)`
(`Cattrace.Bicategory.Monoidal.DualTriangleCompare`); `d.adjP : 𝖯 ⊣ 𝖯*` with counit `ε_P`, `d.adjQ : 𝖰 ⊣ 𝖰*` with unit `η_Q`,
`d.splitLeftIso : 𝖯 ⊙ 𝖰 ≅ T`, `d.splitRightIso : 𝖰* ⊙ 𝖯* ≅ T*` (`Cattrace.Bicategory.Monoidal.TriangleAdjunction`). `F : A* ⊗ A ⟶ I` is a
generalized sink and `G : I ⟶ A* ⊗ A` a generalized source. The inner docstrings call the application to the left column USE 1 and
the one to the right column USE 2, and write `ε[C*₇ C₁]`, `ε[C*₂ C₅]` for `ε_P` at the two places of the loop
`C₁ M [C₅ E₆] N [E*₈ C*₇] P C*₂` where a `C*` meets a `C`.

## The cells of the columns, located

* `kappaCshSink d g = b_{A*,A} ⊙ ((g ⊗ U_{A*}) ⊙ C*)` — a generalized sink; `kappaCsh_eq_evUnit_at_sink` — `d.kappaCsh f g` (`Cattrace.Paper.PenumbraMapsB`) is,
  by `rfl`, an inverse tensorator, an inverse syllepsis and `C_E` whiskered on the right by `kappaCshSink d g`: the step that the docstring of
  `kappaCsh` numbers [H5].
* `lambdaEshRest d g = (g ⊗ U_{A*}) ⊙ (b_{A,A*} ⊙ E)`; `lambdaEsh_eq_coevCounit_at_rest` — `d.lambdaEsh f g` is, by `rfl`, `P_C` whiskered on the right by `lambdaEshRest d g`
  (the step [G1] of the docstring of `lambdaEsh`), then `tensorRightMerge f g A*`, an inverse `braidNat` cell and a syllepsis.
* `thetaInsert_hom_eq_shadow_triangle` — the first cell `ShadowDatum.thetaInsert` (`Cattrace.Bicategory.Monoidal.ShadowIsomorphism`) of the shadow isomorphism of
  the lower datum is the shadow functor at `M ◁ (l⁻¹ ; △_A ▷ N)` (`rfl`).

## The frames and the two squares

* `sinkFrame d F = (U_A ⊗ F) ⊙ R_A` (at `F = E` it is `𝖰`: an `example`, `rfl`); `zigSinkFrame d F = 𝖯 ⊙ sinkFrame d F`, the zigzag box with a
  generalized sink. `sourceFrame d G = R•_A ⊙ (U_A ⊗ G)` (at `G = E*` it is `𝖰*`: an `example`); `zigUpSourceFrame d G = sourceFrame d G ⊙ 𝖯*`, the upper
  zigzag box with a generalized source.
* `sinkFrameSquareCE d F`, `sinkFrameSquarePC d F : zigSinkFrame d F ⟹ 𝖰* ⊙ sinkFrame d F` — the two sides of `dualTriangleCompare` whiskered on the right by the
  sink frame: `η_Q` behind `𝖯`, then `△_A⁻¹` on `𝖯 ⊙ 𝖰 ≅ T`; respectively `△*_A` in front of `𝖯`, read as `𝖰* ⊙ 𝖯*`, then `ε_P` on `𝖯* ⊙ 𝖯`.
  **`dualTriangleCompare_sinkFrame : sinkFrameSquarePC d F = sinkFrameSquareCE d F`**, by `congrArg` from `TwoDualizableData.dualTriangleCompare`.
* `sourceFrameSquareCE d G`, `sourceFrameSquarePC d G : zigUpSourceFrame d G ⟹ sourceFrame d G ⊙ 𝖰` — the two sides of the mirror square whiskered on the left by the
  source frame: `η_Q` in front of `𝖯*`, then `(△*_A)⁻¹` on `𝖰* ⊙ 𝖯* ≅ T*`; respectively `△_A` behind `𝖯*`, read as `𝖯 ⊙ 𝖰`, then `ε_P`.
  **`dualTriangleCompareMirror_sourceFrame : sourceFrameSquareCE d G = sourceFrameSquarePC d G`**, by `congrArg` from `TwoDualizableData.dualTriangleCompareMirror`
  (`Cattrace.Bicategory.Monoidal.DualTriangleCompareMirror`).

## The transport into the columns' own cells

* `adjQ_unit_eq_own` — `η_Q` is the inverse unit constraint of `U_A ⊗ −`, `U_A ⊗ C_E`, the inverse tensorator `(tensorLeftComp A E E*)⁻¹` and
  the unit of `R_A ⊣ R•_A` (`runitAdj A`) between `U_A ⊗ E` and `U_A ⊗ E*`. `adjP_counit_eq_own` — `ε_P` is the counit of `lunitInvAdj A` between
  `C* ⊗ U_A` and `C ⊗ U_A`, the tensorator `tensorRightComp C* C A`, `P_C ⊗ U_A`, the unit constraint and the counit of `assocAdj A A* A`
  (by `tensorRight_mapAdjunction_counit`, `Cattrace.Bicategory.AdjunctionTransport`).
* `sinkUnitCell d F : F ⟹ E ⊙ (E* ⊙ F)` and `sourceUnitCell d G : G ⟹ (G ⊙ E) ⊙ E*` — `C_E` whiskered by a sink, by a source, re-bracketed.
* `sinkFrameOwn d F : zigSinkFrame d F ⟹ 𝖰* ⊙ sinkFrame d F` — the left column's composite: `U_A ⊗ sinkUnitCell` behind `𝖯`, two inverse tensorators, the
  unit of `R_A ⊣ R•_A`, then `△_A⁻¹` on `𝖯 ⊙ 𝖰 ≅ T`. `sourceFrameOwn d G : zigUpSourceFrame d G ⟹ sourceFrame d G ⊙ 𝖰` — the right column's composite:
  `U_A ⊗ sourceUnitCell`, two inverse tensorators, the unit of `R_A ⊣ R•_A`, then `(△*_A)⁻¹` on `𝖰* ⊙ 𝖯* ≅ T*`.
* `sinkUnitCell_tensorLeft'`, `sinkUnitCell_tensorLeft`, `sourceUnitCell_tensorLeft'`, `sourceUnitCell_tensorLeft` — the pseudofunctor axioms of `U_A ⊗ −` at `sinkUnitCell`, `sourceUnitCell` (the unit axiom, the naturality
  of the composition constraint, its associativity): the primed forms in the letters of the pseudofunctor `tensorLeft A`, the others on
  the tensor 1-cells by `tensorLeft_mapComp_eq`, `tensorLeft_mapId` (`Cattrace.Bicategory.Monoidal.TensorWith`).
* **`sinkFrameOwn_eq_squareCE : sinkFrameOwn d F = sinkFrameSquareCE d F`** and **`sourceFrameOwn_eq_squareCE : sourceFrameOwn d G = sourceFrameSquareCE d G`** — from `sinkUnitCell_tensorLeft`, respectively
  `sourceUnitCell_tensorLeft`, `adjQ_unit_eq_own` and bicategorical coherence (the tactic `bicategory`).
* `sinkFrameOwn_eq_squarePC`, `sourceFrameOwn_eq_squarePC` — the conclusions: `sinkFrameOwn d F` is `△*_A` then `ε_P` whiskered by the sink frame (the text of
  `sinkFrameSquarePC`), and `sourceFrameOwn d G` is `△_A` then `ε_P` behind the source frame (the text of `sourceFrameSquarePC`).

## The class, the source, the consumers

Every statement binds `SymmetricMonoidalBicategoryWeak`. The two squares are Figure 6.25 of the paper and its mirror, landed; the
frames and the transport are not in the paper. Consumers: `Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm` and
a later module (the left column: `zigSinkFrame`, `sinkFrameSquarePC`, `sinkFrameOwn_eq_squarePC`),
`Cattrace.Paper.UmbraSquareBWeak.RightNormalForm`, `Cattrace.Paper.UmbraSquareBWeak.RightMergerFirst` and
a later module (the right column: `zigUpSourceFrame`, `sourceFrameSquarePC`, `sourceFrameOwn_eq_squarePC`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B} (d : TwoDualizableData A)

/-! ### 0. The columns' own cells, located -/

/-- The generalized sink of `κ_csh(f, g)` after [H3]: `F = b′ ⊙ X_g ⊙ C*`. -/
abbrev kappaCshSink (g : A ⟶ A) : d.dual ⊗ A ⟶ unitObj B := braid d.dual A ≫ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)

/-- [H5] of `κ_csh(f, g)` is the bare `C_E = d.evUnit`, whiskered on the right by the generalized sink `F` (`rfl`). -/
theorem kappaCsh_eq_evUnit_at_sink (f g : A ⟶ A) :
    d.kappaCsh f g =
      d.coev ◁ ((tensorRightComp f g d.dual).inv ▷ d.coevDual) ⊗≫
        d.coev ◁ ((f ⊗ₘ 𝟙 d.dual) ◁ ((syllepsis A d.dual).inv ▷ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
        d.coev ◁ ((f ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ (d.evUnit ▷ kappaCshSink d g))) ⊗≫
        𝟙 ((d.coev ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ (d.evDual ≫ kappaCshSink d g)) := rfl

/-- The generalized source of `λ_esh(f, g)` before [G1]... the block after `C* ⊙ C`: `X_g ⊙ b ⊙ E`. -/
abbrev lambdaEshRest (g : A ⟶ A) : A ⊗ d.dual ⟶ unitObj B := (g ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)

/-- [G1] of `λ_esh(f, g)` is the bare `P_C = d.coevCounit`, whiskered on the right by `X_g ⊙ b ⊙ E` (`rfl`). -/
theorem lambdaEsh_eq_coevCounit_at_rest (f g : A ⟶ A) :
    d.lambdaEsh f g =
      𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (d.coev ≫ lambdaEshRest d g)) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((f ⊗ₘ 𝟙 d.dual) ◁ (d.coevCounit ▷ lambdaEshRest d g))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ (tensorRightMerge f g d.dual ▷ (braid A d.dual ≫ d.ev))) ⊗≫
        d.evDual ◁ ((braidNat (𝟙 d.dual) (f ≫ g)).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ (f ≫ g)) ◁ ((syllepsis d.dual A).hom ▷ d.ev)) ⊗≫
        𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (f ≫ g)) ≫ d.ev)) := rfl

/-- (θ1) of the weak umbra's `θ` inserts the box-level 2-cell `△_A = d.triangle.hom : U_A ⇒ T_A` (after `M`, before `N`), through `⟨−⟩`. -/
theorem thetaInsert_hom_eq_shadow_triangle (data : ∀ X : B, TwoDualizableData X) (M N : A ⟶ A) :
    (ShadowDatum.thetaInsert (data A).toOneDualizableData.toShadowDatum (data A).toOneDualizableData.toShadowDatum M N).hom =
      (ShadowDatum.shadowFunctor (data A).toOneDualizableData.toShadowDatum).map
        (M ◁ ((λ_ N).inv ≫ (data A).triangle.hom ▷ N)) := rfl

/-! ### 1. The frames -/

/-- The sink frame `(U_A ⊗ F) ⊙ R_A` of a generalized sink `F : A* ⊗ A ⟶ I` (at `F = E` it is `Q = d.splitQ`). -/
abbrev sinkFrame (F : d.dual ⊗ A ⟶ unitObj B) : A ⊗ (d.dual ⊗ A) ⟶ A := (𝟙 A ⊗ₘ F) ≫ runit A

example : sinkFrame d d.ev = d.splitQ := rfl

/-- The zigzag box with a generalized sink, `Z(C₁, F) = P ⊙ ((U_A ⊗ F) ⊙ R)` (at `F = E` it is `P ⊙ Q ≅ T_A`, `d.splitLeftIso`). -/
abbrev zigSinkFrame (F : d.dual ⊗ A ⟶ unitObj B) : A ⟶ A := d.splitP ≫ sinkFrame d F

/-- The source frame `R•_A ⊙ (U_A ⊗ G)` of a generalized source `G : I ⟶ A* ⊗ A` (at `G = E*` it is `Q* = d.splitQStar`). -/
abbrev sourceFrame (G : unitObj B ⟶ d.dual ⊗ A) : A ⟶ A ⊗ (d.dual ⊗ A) := runitInv A ≫ (𝟙 A ⊗ₘ G)

example : sourceFrame d d.evDual = d.splitQStar := rfl

/-- The upper zigzag box with a generalized source, `Z°(G, C*₂) = (R• ⊙ (U_A ⊗ G)) ⊙ P*` (at `G = E*` it is `Q* ⊙ P* ≅ T*_A`). -/
abbrev zigUpSourceFrame (G : unitObj B ⟶ d.dual ⊗ A) : A ⟶ A := sourceFrame d G ≫ d.splitPStar

/-! ### 2. USE 1 — `dualTriangleCompare`, whiskered by the sink frame (left column, source end) -/

/-- The square's side (ii) "`C_E` then `△⁻¹`" in the sink frame: a 2-cell `Z(C₁, F) ⟶ Q* ⊙ ((U_A ⊗ F) ⊙ R)`. -/
def sinkFrameSquareCE (F : d.dual ⊗ A ⟶ unitObj B) : zigSinkFrame d F ⟶ d.splitQStar ≫ sinkFrame d F :=
  ((ρ_ d.splitP).inv ≫ d.splitP ◁ d.adjQ.unit ≫ (α_ d.splitP d.splitQ d.splitQStar).inv ≫
    (d.splitLeftIso.hom ≫ d.triangle.inv) ▷ d.splitQStar ≫ (λ_ d.splitQStar).hom) ▷ sinkFrame d F

/-- The square's side (i) "`△*` then `P_C`" in the sink frame: `△*` inserts `T*_A = Q* ⊙ P*` before the zigzag box, `ε_P`
(`ε[C*₇ C₁]`: `P_C` with its through-strand) cancels `P* ⊙ P` inside it. -/
def sinkFrameSquarePC (F : d.dual ⊗ A ⟶ unitObj B) : zigSinkFrame d F ⟶ d.splitQStar ≫ sinkFrame d F :=
  ((λ_ d.splitP).inv ≫ (d.triangleStar ≫ d.splitRightIso.inv) ▷ d.splitP ≫
    (α_ d.splitQStar d.splitPStar d.splitP).hom ≫ d.splitQStar ◁ d.adjP.counit ≫ (ρ_ d.splitQStar).hom) ▷ sinkFrame d F

/-- **USE 1**: Figure 6.25 in the sink frame — `dualTriangleCompare` applies as stated. -/
theorem dualTriangleCompare_sinkFrame (F : d.dual ⊗ A ⟶ unitObj B) : sinkFrameSquarePC d F = sinkFrameSquareCE d F :=
  congrArg (fun x => x ▷ sinkFrame d F) d.dualTriangleCompare

/-! ### 3. USE 2 — `dualTriangleCompareMirror`, whiskered by the source frame (right column, sink end) -/

/-- The mirror square's side (i) "`C_E` then `(△*)⁻¹`" in the source frame: a 2-cell `Z°(G, C*₂) ⟶ (R• ⊙ (U_A ⊗ G)) ⊙ Q`. -/
def sourceFrameSquareCE (G : unitObj B ⟶ d.dual ⊗ A) : zigUpSourceFrame d G ⟶ sourceFrame d G ≫ d.splitQ :=
  sourceFrame d G ◁ ((λ_ d.splitPStar).inv ≫ d.adjQ.unit ▷ d.splitPStar ≫ (α_ d.splitQ d.splitQStar d.splitPStar).hom ≫
    d.splitQ ◁ (d.splitRightIso.hom ≫ d.triangleStarInv) ≫ (ρ_ d.splitQ).hom)

/-- The mirror square's side (ii) "`△` then `P_C`" in the source frame (`ε[C*₂ C₅]`). -/
def sourceFrameSquarePC (G : unitObj B ⟶ d.dual ⊗ A) : zigUpSourceFrame d G ⟶ sourceFrame d G ≫ d.splitQ :=
  sourceFrame d G ◁ ((ρ_ d.splitPStar).inv ≫ d.splitPStar ◁ (d.triangle.hom ≫ d.splitLeftIso.inv) ≫
    (α_ d.splitPStar d.splitP d.splitQ).inv ≫ d.adjP.counit ▷ d.splitQ ≫ (λ_ d.splitQ).hom)

/-- **USE 2**: the mirror of Figure 6.25 in the source frame — `dualTriangleCompareMirror` applies as stated. -/
theorem dualTriangleCompareMirror_sourceFrame (G : unitObj B ⟶ d.dual ⊗ A) : sourceFrameSquareCE d G = sourceFrameSquarePC d G :=
  congrArg (fun x => sourceFrame d G ◁ x) d.dualTriangleCompareMirror

/-! ### 4. The transport: the squares' own cells in the columns' own cells -/

/-- `η_Q = d.adjQ.unit` in own cells: the unit constraint `ι⁻¹` of `U_A ⊗ −`, the bare `C_E = d.evUnit` under `U_A ⊗ −`, the tensorator,
then the unit `u_R` of `R ⊣ R•` between `(U_A ⊗ E)` and `(U_A ⊗ E*)`. -/
theorem adjQ_unit_eq_own :
    d.adjQ.unit =
      ((tensorFun B).mapId (A, d.dual ⊗ A)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ d.evUnit) ≫
        (tensorLeftComp A d.ev d.evDual).inv ⊗≫
        (𝟙 A ⊗ₘ d.ev) ◁ (runitAdj A).unit ▷ (𝟙 A ⊗ₘ d.evDual) ⊗≫ 𝟙 (d.splitQ ≫ d.splitQStar) := by
  have hE : d.adjEvLeft.unit =
      ((tensorFun B).mapId (A, d.dual ⊗ A)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ d.evUnit) ≫
        (tensorLeftComp A d.ev d.evDual).inv := by
    rw [adjEvLeft, Pseudofunctor.mapAdjunction_unit, tensorLeft_mapId, tensorLeft_mapComp_eq]
    rfl
  rw [adjQ, Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit, hE]
  bicategory

/-- `ε_P = d.adjP.counit` in own cells: the counit `u_L⁻¹` of `L• ⊣ L` between `(C* ⊗ U_A)` and `(C ⊗ U_A)`, the tensorator, the bare
`P_C = d.coevCounit` under `− ⊗ U_A`, the unit constraint `ι`, then the counit `c_a` of `a ⊣ a•`. -/
theorem adjP_counit_eq_own :
    d.adjP.counit =
      𝟙 (d.splitPStar ≫ d.splitP) ⊗≫
        assocInv A d.dual A ◁ ((d.coevDual ⊗ₘ 𝟙 A) ◁ (lunitInvAdj A).counit ▷ (d.coev ⊗ₘ 𝟙 A)) ▷ assoc A d.dual A ⊗≫
        assocInv A d.dual A ◁ ((tensorRightComp d.coevDual d.coev A).hom ≫
            (tensorFun B).map₂ (d.coevCounit ×ₘ 𝟙 (𝟙 A)) ≫ ((tensorFun B).mapId (A ⊗ d.dual, A)).hom) ▷ assoc A d.dual A ⊗≫
        (assocAdj A d.dual A).counit := by
  have hC : d.adjCoevRight.counit =
      (tensorRightComp d.coevDual d.coev A).hom ≫ (tensorFun B).map₂ (d.coevCounit ×ₘ 𝟙 (𝟙 A)) ≫
        ((tensorFun B).mapId (A ⊗ d.dual, A)).hom :=
    tensorRight_mapAdjunction_counit A d.adjCoev
  rw [adjP, Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit, Bicategory.Adjunction.comp_counit,
    Bicategory.Adjunction.compCounit, hC]
  bicategory

/-- The column's `C_E` out of a generalized sink `F`: `F ⇒ E ⊙ (E* ⊙ F)` (the cell [H5] `d.evUnit ▷ F` of `κ_csh`, rebracketed). -/
def sinkUnitCell (F : d.dual ⊗ A ⟶ unitObj B) : F ⟶ d.ev ≫ (d.evDual ≫ F) :=
  (λ_ F).inv ≫ d.evUnit ▷ F ≫ (α_ d.ev d.evDual F).hom

/-- The left column's composite in own cells: `C_E` in the sink slot of the zigzag (under `U_A ⊗ −`), the tensor factor split off by the
tensorator (twice), `u_R` inserted, then `△⁻¹` on `P ⊙ Q ≅ T_A`. -/
def sinkFrameOwn (F : d.dual ⊗ A ⟶ unitObj B) : zigSinkFrame d F ⟶ d.splitQStar ≫ sinkFrame d F :=
  d.splitP ◁ ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ sinkUnitCell d F) ▷ runit A) ⊗≫
    d.splitP ◁ ((tensorLeftComp A d.ev (d.evDual ≫ F)).inv ▷ runit A) ⊗≫
    d.splitP ◁ ((𝟙 A ⊗ₘ d.ev) ◁ ((tensorLeftComp A d.evDual F).inv ▷ runit A)) ⊗≫
    d.splitP ◁ ((𝟙 A ⊗ₘ d.ev) ◁ ((runitAdj A).unit ▷ ((𝟙 A ⊗ₘ d.evDual) ≫ sinkFrame d F))) ⊗≫
    (d.splitLeftIso.hom ≫ d.triangle.inv) ▷ (d.splitQStar ≫ sinkFrame d F) ⊗≫ 𝟙 (d.splitQStar ≫ sinkFrame d F)

/-- The pseudofunctor axioms of `G_A = U_A ⊗ −` (`tensorLeft A`) at the column's `C_E`, in the pseudofunctor's own letters: the unit axiom
at `λ_F`, the naturality of the composition constraint at `C_E ▷ F`, its associativity at `α_{E,E*,F}`. -/
theorem sinkUnitCell_tensorLeft' (F : d.dual ⊗ A ⟶ unitObj B) :
    (tensorLeft A).map₂ (sinkUnitCell d F) ≫ ((tensorLeft A).mapComp d.ev (d.evDual ≫ F)).hom ≫
        (tensorLeft A).map d.ev ◁ ((tensorLeft A).mapComp d.evDual F).hom =
      (λ_ ((tensorLeft A).map F)).inv ≫
        (((tensorLeft A).mapId (d.dual ⊗ A)).inv ≫ (tensorLeft A).map₂ d.evUnit ≫
          ((tensorLeft A).mapComp d.ev d.evDual).hom) ▷ (tensorLeft A).map F ≫
        (α_ ((tensorLeft A).map d.ev) ((tensorLeft A).map d.evDual) ((tensorLeft A).map F)).hom := by
  have h1 := (tensorLeft A).map₂_left_unitor F
  have h1' : (tensorLeft A).map₂ (λ_ F).inv =
      (λ_ ((tensorLeft A).map F)).inv ≫ ((tensorLeft A).mapId (d.dual ⊗ A)).inv ▷ (tensorLeft A).map F ≫
        ((tensorLeft A).mapComp (𝟙 (d.dual ⊗ A)) F).inv := by
    rw [← cancel_epi ((tensorLeft A).map₂ (λ_ F).hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id, PrelaxFunctor.map₂_id, h1]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Bicategory.hom_inv_whiskerRight_assoc, Iso.hom_inv_id]
  rw [sinkUnitCell, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, h1', Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_inv_hom,
    Category.comp_id]

/-- `sinkUnitCell_tensorLeft'` on the tensor 1-cells: `U_A ⊗ (C_E out of F)` followed by the two tensorator splittings is `(ι⁻¹ ; U_A ⊗ C_E ; χ⁻¹)` whiskered
by `U_A ⊗ F`. -/
theorem sinkUnitCell_tensorLeft (F : d.dual ⊗ A ⟶ unitObj B) :
    (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ sinkUnitCell d F) ≫ (tensorLeftComp A d.ev (d.evDual ≫ F)).inv ≫
        (𝟙 A ⊗ₘ d.ev) ◁ (tensorLeftComp A d.evDual F).inv =
      (λ_ (𝟙 A ⊗ₘ F)).inv ≫
        (((tensorFun B).mapId (A, d.dual ⊗ A)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ d.evUnit) ≫
          (tensorLeftComp A d.ev d.evDual).inv) ▷ (𝟙 A ⊗ₘ F) ≫
        (α_ (𝟙 A ⊗ₘ d.ev) (𝟙 A ⊗ₘ d.evDual) (𝟙 A ⊗ₘ F)).hom := by
  have h := sinkUnitCell_tensorLeft' d F
  rw [tensorLeft_mapComp_eq, tensorLeft_mapComp_eq, tensorLeft_mapComp_eq, tensorLeft_mapId] at h
  exact h

/-- **Transport for USE 1** (PROVED): the column's own composite is the square's side (ii) in the sink frame. Proof: `sinkUnitCell_tensorLeft` (the three
pseudofunctor axioms of `U_A ⊗ −` at `C_E out of F`), `adjQ_unit_eq_own`, coherence. -/
theorem sinkFrameOwn_eq_squareCE (F : d.dual ⊗ A ⟶ unitObj B) : sinkFrameOwn d F = sinkFrameSquareCE d F := by
  have hK := sinkUnitCell_tensorLeft d F
  calc sinkFrameOwn d F
      = 𝟙 _ ⊗≫ d.splitP ◁ (((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ sinkUnitCell d F) ≫ (tensorLeftComp A d.ev (d.evDual ≫ F)).inv ≫
            (𝟙 A ⊗ₘ d.ev) ◁ (tensorLeftComp A d.evDual F).inv) ▷ runit A) ⊗≫
          d.splitP ◁ ((𝟙 A ⊗ₘ d.ev) ◁ ((runitAdj A).unit ▷ ((𝟙 A ⊗ₘ d.evDual) ≫ sinkFrame d F))) ⊗≫
          (d.splitLeftIso.hom ≫ d.triangle.inv) ▷ (d.splitQStar ≫ sinkFrame d F) ⊗≫ 𝟙 (d.splitQStar ≫ sinkFrame d F) := by
        unfold sinkFrameOwn
        dsimp only [sinkFrame, zigSinkFrame, splitLeftIso, Iso.trans_hom]
        simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
        bicategory
    _ = sinkFrameSquareCE d F := by
        rw [hK]
        unfold sinkFrameSquareCE
        rw [adjQ_unit_eq_own]
        dsimp only [sinkFrame, zigSinkFrame, splitLeftIso, Iso.trans_hom]
        simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
        bicategory

/-- The column's `C_E` after a generalized source `G`: `G ⇒ (G ⊙ E) ⊙ E*` (the same cell [H5] of `κ_csh`, read from the left: for the right
column `G = C₁ ⊙ X_M ⊙ b`, and `G ⊙ E = ⟨M⟩` is a scalar). -/
def sourceUnitCell (G : unitObj B ⟶ d.dual ⊗ A) : G ⟶ (G ≫ d.ev) ≫ d.evDual :=
  (ρ_ G).inv ≫ G ◁ d.evUnit ≫ (α_ G d.ev d.evDual).inv

/-- The right column's composite in own cells: `C_E` in the source slot of the upper zigzag (under `U_A ⊗ −`), the tensor factor split off
by the tensorator (twice), `u_R` inserted, then `(△*)⁻¹` on `Q* ⊙ P* ≅ T*_A`. -/
def sourceFrameOwn (G : unitObj B ⟶ d.dual ⊗ A) : zigUpSourceFrame d G ⟶ sourceFrame d G ≫ d.splitQ :=
  (runitInv A ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ sourceUnitCell d G)) ▷ d.splitPStar ⊗≫
    (runitInv A ◁ (tensorLeftComp A (G ≫ d.ev) d.evDual).inv) ▷ d.splitPStar ⊗≫
    (runitInv A ◁ ((tensorLeftComp A G d.ev).inv ▷ (𝟙 A ⊗ₘ d.evDual))) ▷ d.splitPStar ⊗≫
    (sourceFrame d G ≫ (𝟙 A ⊗ₘ d.ev)) ◁ ((runitAdj A).unit ▷ ((𝟙 A ⊗ₘ d.evDual) ≫ d.splitPStar)) ⊗≫
    (sourceFrame d G ≫ d.splitQ) ◁ (d.splitRightIso.hom ≫ d.triangleStarInv) ⊗≫ 𝟙 (sourceFrame d G ≫ d.splitQ)

/-- The pseudofunctor axioms of `G_A = U_A ⊗ −` at the column's `C_E` after a generalized source, in the pseudofunctor's own letters: the unit
axiom at `ρ_G`, the naturality of the composition constraint at `G ◁ C_E`, its associativity at `α⁻¹_{G,E,E*}`. -/
theorem sourceUnitCell_tensorLeft' (G : unitObj B ⟶ d.dual ⊗ A) :
    (tensorLeft A).map₂ (sourceUnitCell d G) ≫ ((tensorLeft A).mapComp (G ≫ d.ev) d.evDual).hom ≫
        ((tensorLeft A).mapComp G d.ev).hom ▷ (tensorLeft A).map d.evDual =
      (ρ_ ((tensorLeft A).map G)).inv ≫
        (tensorLeft A).map G ◁ (((tensorLeft A).mapId (d.dual ⊗ A)).inv ≫ (tensorLeft A).map₂ d.evUnit ≫
          ((tensorLeft A).mapComp d.ev d.evDual).hom) ≫
        (α_ ((tensorLeft A).map G) ((tensorLeft A).map d.ev) ((tensorLeft A).map d.evDual)).inv := by
  have h1 := (tensorLeft A).map₂_right_unitor G
  have h1' : (tensorLeft A).map₂ (ρ_ G).inv =
      (ρ_ ((tensorLeft A).map G)).inv ≫ (tensorLeft A).map G ◁ ((tensorLeft A).mapId (d.dual ⊗ A)).inv ≫
        ((tensorLeft A).mapComp G (𝟙 (d.dual ⊗ A))).inv := by
    rw [← cancel_epi ((tensorLeft A).map₂ (ρ_ G).hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id, PrelaxFunctor.map₂_id, h1]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Bicategory.whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
  have h3 := (tensorLeft A).map₂_associator G d.ev d.evDual
  have h3' : (tensorLeft A).map₂ (α_ G d.ev d.evDual).inv =
      ((tensorLeft A).mapComp G (d.ev ≫ d.evDual)).hom ≫ (tensorLeft A).map G ◁ ((tensorLeft A).mapComp d.ev d.evDual).hom ≫
        (α_ ((tensorLeft A).map G) ((tensorLeft A).map d.ev) ((tensorLeft A).map d.evDual)).inv ≫
        ((tensorLeft A).mapComp G d.ev).inv ▷ (tensorLeft A).map d.evDual ≫ ((tensorLeft A).mapComp (G ≫ d.ev) d.evDual).inv := by
    rw [← cancel_epi ((tensorLeft A).map₂ (α_ G d.ev d.evDual).hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id, PrelaxFunctor.map₂_id, h3]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Bicategory.whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc,
      Bicategory.hom_inv_whiskerRight_assoc, Iso.hom_inv_id]
  rw [sourceUnitCell, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, h1', Pseudofunctor.map₂_whisker_left, h3']
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Bicategory.whiskerLeft_comp, Bicategory.inv_hom_whiskerRight, Category.comp_id]

/-- `sourceUnitCell_tensorLeft'` on the tensor 1-cells. -/
theorem sourceUnitCell_tensorLeft (G : unitObj B ⟶ d.dual ⊗ A) :
    (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ sourceUnitCell d G) ≫ (tensorLeftComp A (G ≫ d.ev) d.evDual).inv ≫
        (tensorLeftComp A G d.ev).inv ▷ (𝟙 A ⊗ₘ d.evDual) =
      (ρ_ (𝟙 A ⊗ₘ G)).inv ≫
        (𝟙 A ⊗ₘ G) ◁ (((tensorFun B).mapId (A, d.dual ⊗ A)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ d.evUnit) ≫
          (tensorLeftComp A d.ev d.evDual).inv) ≫
        (α_ (𝟙 A ⊗ₘ G) (𝟙 A ⊗ₘ d.ev) (𝟙 A ⊗ₘ d.evDual)).inv := by
  have h := sourceUnitCell_tensorLeft' d G
  rw [tensorLeft_mapComp_eq, tensorLeft_mapComp_eq, tensorLeft_mapComp_eq, tensorLeft_mapId] at h
  exact h

/-- **Transport for USE 2** (PROVED; the mirror of `sinkFrameOwn_eq_squareCE`): the right column's own composite is the mirror square's side (i) in the
source frame. Proof: `sourceUnitCell_tensorLeft`, `adjQ_unit_eq_own`, coherence. -/
theorem sourceFrameOwn_eq_squareCE (G : unitObj B ⟶ d.dual ⊗ A) : sourceFrameOwn d G = sourceFrameSquareCE d G := by
  have hK := sourceUnitCell_tensorLeft d G
  calc sourceFrameOwn d G
      = 𝟙 _ ⊗≫ (runitInv A ◁ ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ sourceUnitCell d G) ≫ (tensorLeftComp A (G ≫ d.ev) d.evDual).inv ≫
            (tensorLeftComp A G d.ev).inv ▷ (𝟙 A ⊗ₘ d.evDual))) ▷ d.splitPStar ⊗≫
          (sourceFrame d G ≫ (𝟙 A ⊗ₘ d.ev)) ◁ ((runitAdj A).unit ▷ ((𝟙 A ⊗ₘ d.evDual) ≫ d.splitPStar)) ⊗≫
          (sourceFrame d G ≫ d.splitQ) ◁ (d.splitRightIso.hom ≫ d.triangleStarInv) ⊗≫ 𝟙 (sourceFrame d G ≫ d.splitQ) := by
        unfold sourceFrameOwn
        dsimp only [sourceFrame, zigUpSourceFrame, splitRightIso, Iso.trans_hom, Iso.symm_hom]
        simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
        bicategory
    _ = sourceFrameSquareCE d G := by
        rw [hK]
        unfold sourceFrameSquareCE
        rw [adjQ_unit_eq_own]
        dsimp only [sourceFrame, zigUpSourceFrame, splitRightIso, Iso.trans_hom, Iso.symm_hom]
        simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
        bicategory

/-! ### 5. What the columns hold after the exchange -/

/-- After USE 1 the left column's source end is `△*` followed by `ε[C*₇ C₁]`, the counit of `adj_P`
inside the zigzag — in own cells `u_L⁻¹`, the tensorator, the bare `P_C = d.coevCounit` under `− ⊗ U_A`, `ι`, `c_a` (`adjP_counit_eq_own`). -/
theorem sinkFrameOwn_eq_squarePC (F : d.dual ⊗ A ⟶ unitObj B) :
    sinkFrameOwn d F =
      ((λ_ d.splitP).inv ≫ (d.triangleStar ≫ d.splitRightIso.inv) ▷ d.splitP ≫
        (α_ d.splitQStar d.splitPStar d.splitP).hom ≫ d.splitQStar ◁ d.adjP.counit ≫ (ρ_ d.splitQStar).hom) ▷ sinkFrame d F := by
  rw [sinkFrameOwn_eq_squareCE, ← dualTriangleCompare_sinkFrame]; rfl

/-- After USE 2 the right column's sink end is `△` followed by `ε[C*₂ C₅]`. -/
theorem sourceFrameOwn_eq_squarePC (G : unitObj B ⟶ d.dual ⊗ A) :
    sourceFrameOwn d G =
      sourceFrame d G ◁ ((ρ_ d.splitPStar).inv ≫ d.splitPStar ◁ (d.triangle.hom ≫ d.splitLeftIso.inv) ≫
        (α_ d.splitPStar d.splitP d.splitQ).inv ≫ d.adjP.counit ▷ d.splitQ ≫ (λ_ d.splitQ).hom) := by
  rw [sourceFrameOwn_eq_squareCE, dualTriangleCompareMirror_sourceFrame]; rfl

end TwoDualizableData

end Cattrace
