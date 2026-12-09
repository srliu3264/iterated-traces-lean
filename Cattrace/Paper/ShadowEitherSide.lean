import Cattrace.Bicategory.Monoidal.Symmetric
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.TriangleStar

/-!
# One-sided dualizability data and the shadow functors of either side

DAG node `def_shadow_functor_either_side` (the G1 split of Proposition 6.11, `prop_shadow`, through
`lem_shadow_either_side`). Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*,
proof of Proposition 6.11 (`literature/iterated_traces-src/iterated_traces.tex` lines 1090-1106: "the
shadow of `M` is the following bicategorical composition", `C`, then `M ⊗ U`, then `E` with the
symmetry where the circuit crosses; PDF p. 20) for the lower side, and proof of Theorem 6.18 (lines
1244-1257, Figure 6.26(B) of the PDF: the second shadow `⟨⟨M⟩⟩ = E* ⊙ b ⊙ (M ⊗ U_{A*}) ⊙ C*`) for the
upper side.

## The datum

A *one-sided dualizability datum of side `s`* for a 0-cell `A` of a monoidal bicategory is
`(A', C', E', △, △')` with, for `s = lower`: `C' : I → A ⊗ A'`, `E' : A' ⊗ A → I`,
`T = L^•_A ⊙ (C' ⊗ U_A) ⊙ a_{A,A',A} ⊙ (U_A ⊗ E') ⊙ R_A` and
`T' = R^•_{A'} ⊙ (U_{A'} ⊗ C') ⊙ a^•_{A',A,A'} ⊙ (E' ⊗ U_{A'}) ⊙ L_{A'}`; for `s = upper`:
`C' : I → A' ⊗ A`, `E' : A ⊗ A' → I`, `T = R^•_A ⊙ (U_A ⊗ C') ⊙ a^•_{A,A',A} ⊙ (E' ⊗ U_A) ⊙ L_A` and
`T' = L^•_{A'} ⊙ (C' ⊗ U_{A'}) ⊙ a_{A',A,A'} ⊙ (U_{A'} ⊗ E') ⊙ R_{A'}`; in both cases `△ : U_A ≅ T` and
`△' : U_{A'} ≅ T'` invertible 2-cells. The lower datum is literally Definition 6.4's
`(A*, C, E, △_A, △_{A*})` (`Cattrace.OneDualizableData A`); the upper words are the lower words with the
order of all tensor factors reversed (the node's mirror dictionary), which makes an upper datum for `A`
with dual `A'` *the same thing* as a `OneDualizableData A'` with dual `A` (its `triangleDual`, on
`U_A`, being the upper `△`, and its `triangle`, on `U_{A'}`, the upper `△'`): `T` of the upper side is
`triangleOneCellDual C' E'` and `T'` is `triangleOneCell C' E'` of `Cattrace.Bicategory.Monoidal.Dualizable`
with the roles of the two 0-cells exchanged. This is how the two examples of the node arise:
`OneDualizableData.toShadowDatum` (a 1-dualizability datum is a lower datum) and
`OneDualizableData.toUpperShadowDatum` (a 1-dualizability datum for `A'` with dual `A` is an upper datum
for `A`; `def_triangle_star`'s `starOneDualizableData : OneDualizableData A*` with dual `A`, the data
`(A, E*_A, C*_A, △*_{A*}, △*_A)`, gives the upper datum `(A*, E*_A, C*_A, △*_A, △*')` of Theorem 6.18,
`TwoDualizableData.upperShadowDatum`). All conversions are `rfl` on every field.

## The shadow functor

For a datum of side `s`, `Sh_A : B(A, A) → B(I, I)`: lower `Sh_A(M) = C' ⊙ ((M ⊗ U_{A'}) ⊙ (b_{A,A'} ⊙ E'))`,
upper `Sh_A(M) = C' ⊙ (b_{A',A} ⊙ ((M ⊗ U_{A'}) ⊙ E'))` (bracketed from the right, as agreed for Section 6:
`C ≫ ((M ⊗ U) ≫ (b ≫ E))` and `C ≫ (b ≫ ((M ⊗ U) ≫ E))`), on a 2-cell `α : M ⇒ M'` the whiskering
`C' ◁ ((α ⊗ 1_{U_{A'}}) ▷ (b_{A,A'} ⊙ E'))`, resp. `C' ◁ (b_{A',A} ◁ ((α ⊗ 1_{U_{A'}}) ▷ E'))`. It is built as
the node says (FUNCTORIALITY): the functor `M ↦ (M, U_{A'})` into the hom-category `(A, A') ⟶ (A, A')` of
`B × B` (Mathlib `CategoryTheory.Prod.sectL`), the hom-functor of the pseudofunctor `⊗`
(`PrelaxFunctor.mapFunctor`), and the pre- and post-composition functors by the fixed 1-cells
(`Bicategory.precomp`, `Bicategory.postcomp`), so functoriality is Mathlib's and the values are the
node's composites by `rfl` (`shadowFunctor_lower_obj`, `_map`, `shadowFunctor_upper_obj`, `_map`). The upper
form is the one Figure 6.26(B) draws (the braiding before `M`), not the exact mirror of the lower form
(`C' ⊙ (U_{A'} ⊗ M) ⊙ b_{A',A} ⊙ E'`, `M` on the upper strand); the two are naturally isomorphic by the
pseudonaturality 2-cell `b_{(U_{A'},M)}` whiskered by `C'` and `E'` (natural in `M` by
`Cattrace.Bicategory.Monoidal.BraidingNaturality`), along which the mirror proofs are transported; that
isomorphism belongs to the lemma that first needs it and is not stated here.

## Hypotheses and conventions

The datum needs only the 1-cell data of a monoidal bicategory (`Cattrace.MonoidalBicategoryStruct`, as
`OneDualizableData` does); the shadow functor needs the braiding (`Cattrace.BraidedMonoidalBicategoryStruct`);
the paper's symmetric monoidal bicategory (`Cattrace.SymmetricMonoidalBicategory`, imported for the DAG)
provides both. Composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); `X ⊗ Y`, `f ⊗ₘ g` as in
`Cattrace.Bicategory.Monoidal.Basic`; `braid X Y = b_{X,Y}`; `lunitInv`, `runitInv`, `assocInv` are
`L^•`, `R^•`, `a^•`. `ShadowSide.pair s X Y` is `X ⊗ Y` on the lower side and `Y ⊗ X` on the upper side;
it reduces by `rfl` at either side (`ShadowSide.pair_lower`, `pair_upper`), and so do the triangle 1-cells
and the functor (every lemma below is `rfl`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

/-- The two sides of the construction (the node's `s ∈ {lower, upper}`): `lower` is Proposition 6.11's
shadow (`C` below the strand, `M ⊗ U_{A'}`, the braiding, `E`), `upper` the second shadow of Theorem
6.18 (`E*`, the braiding, `M ⊗ U_{A*}`, `C*`), the mirror image. -/
inductive ShadowSide
  | lower
  | upper
  deriving DecidableEq

namespace ShadowSide

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `pair s X Y`: the tensor product of `X` and `Y` in the order of the side, `X ⊗ Y` for `lower` and
`Y ⊗ X` for `upper` (the node's mirror dictionary: the upper case reverses the order of all tensor
factors). The coevaluation of a datum of side `s` for `A` with dual `A'` is a 1-cell `I ⟶ pair s A A'`
and its evaluation a 1-cell `pair s A' A ⟶ I`. -/
abbrev pair : ShadowSide → B → B → B
  | .lower, X, Y => X ⊗ Y
  | .upper, X, Y => Y ⊗ X

@[simp] theorem pair_lower (X Y : B) : pair .lower X Y = X ⊗ Y := rfl

@[simp] theorem pair_upper (X Y : B) : pair .upper X Y = Y ⊗ X := rfl

open MonoidalBicategory in
/-- The triangle 1-cell `T` of a datum of side `s` for `A`, the target of `△ : U_A ⇒ T`: lower
`T = L^•_A ⊙ (C' ⊗ U_A) ⊙ a_{A,A',A} ⊙ (U_A ⊗ E') ⊙ R_A` (`triangleOneCell C' E'` of Definition 6.4, line
996), upper `T = R^•_A ⊙ (U_A ⊗ C') ⊙ a^•_{A,A',A} ⊙ (E' ⊗ U_A) ⊙ L_A` (the mirror word; it is
`triangleOneCellDual C' E'` with the roles of `A` and `A'` exchanged). -/
abbrev triangleOneCell (s : ShadowSide) {A A' : B} (coev : unitObj B ⟶ pair s A A')
    (ev : pair s A' A ⟶ unitObj B) : A ⟶ A :=
  match s, coev, ev with
  | .lower, coev, ev => MonoidalBicategory.triangleOneCell coev ev
  | .upper, coev, ev => MonoidalBicategory.triangleOneCellDual (A := A') (A' := A) coev ev

open MonoidalBicategory in
/-- The triangle 1-cell `T'` of the dual `A'` of a datum of side `s`, the target of `△' : U_{A'} ⇒ T'`:
lower `T' = R^•_{A'} ⊙ (U_{A'} ⊗ C') ⊙ a^•_{A',A,A'} ⊙ (E' ⊗ U_{A'}) ⊙ L_{A'}` (`triangleOneCellDual C' E'`,
Definition 6.4's `△_{A*}`, lines 998-1001), upper `T' = L^•_{A'} ⊙ (C' ⊗ U_{A'}) ⊙ a_{A',A,A'} ⊙ (U_{A'} ⊗ E') ⊙ R_{A'}`
(the mirror word; `triangleOneCell C' E'` with the roles exchanged). -/
abbrev triangleOneCellDual (s : ShadowSide) {A A' : B} (coev : unitObj B ⟶ pair s A A')
    (ev : pair s A' A ⟶ unitObj B) : A' ⟶ A' :=
  match s, coev, ev with
  | .lower, coev, ev => MonoidalBicategory.triangleOneCellDual coev ev
  | .upper, coev, ev => MonoidalBicategory.triangleOneCell (A := A') (A' := A) coev ev

end ShadowSide

open MonoidalBicategory

/-- A one-sided dualizability datum of side `s` for the 0-cell `A` (DAG node
`def_shadow_functor_either_side`, paragraphs SIDE and SECOND TRIANGLE 2-CELL): a dual `A'`, a
coevaluation `C' : I → pair s A A'` (`A ⊗ A'` for `lower`, `A' ⊗ A` for `upper`), an evaluation
`E' : pair s A' A → I`, the triangle 2-cell `△ : U_A ≅ T` on `U_A` and the second triangle 2-cell
`△' : U_{A'} ≅ T'` on `U_{A'}`, with `T`, `T'` the words of `ShadowSide.triangleOneCell`,
`ShadowSide.triangleOneCellDual`. For `lower` this is Definition 6.4's `(A*, C, E, △_A, △_{A*})`
(`Cattrace.OneDualizableData A`, `OneDualizableData.toShadowDatum`); for `upper` it is a 1-dualizability
datum for `A'` with dual `A` read from the other side (`OneDualizableData.toUpperShadowDatum`), as
`def_triangle_star`'s `(A*, E*, C*, △*_A, △*')` for Theorem 6.18. Only `△` enters the shadow functor and
the shadow isomorphism; `△'` is used in the unit axiom (`lem_shadow_triangle_rotation`), as the node says. -/
structure ShadowDatum {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]
    (s : ShadowSide) (A : B) where
  /-- The dual 0-cell `A'`. -/
  dual : B
  /-- The coevaluation `C' : I → pair s A A'`: into `A ⊗ A'` on the lower side (`C` emits `A` below `A'`),
  into `A' ⊗ A` on the upper side. -/
  coev : unitObj B ⟶ ShadowSide.pair s A dual
  /-- The evaluation `E' : pair s A' A → I`: from `A' ⊗ A` on the lower side (`E` consumes `A'` below `A`),
  from `A ⊗ A'` on the upper side. -/
  ev : ShadowSide.pair s dual A ⟶ unitObj B
  /-- The triangle 2-cell `△ : U_A ≅ T` on `U_A` (Definition 6.4's `△_A` on the lower side; on the upper
  side the mirror 2-cell, `def_triangle_star`'s `△*_A` in the application). -/
  triangle : 𝟙 A ≅ ShadowSide.triangleOneCell s coev ev
  /-- The second triangle 2-cell `△' : U_{A'} ≅ T'` on `U_{A'}` (Definition 6.4's `△_{A*}` on the lower
  side; the mirror 2-cell on the upper side). -/
  triangleDual : 𝟙 dual ≅ ShadowSide.triangleOneCellDual s coev ev

namespace ShadowDatum

section Triangles

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B] {s : ShadowSide} {A : B}
  (d : ShadowDatum s A)

/-- The triangle 1-cell `T : A → A` of the datum, the target of `△`. -/
abbrev T : A ⟶ A :=
  ShadowSide.triangleOneCell s d.coev d.ev

/-- The triangle 1-cell `T' : A' → A'` of the dual, the target of `△'`. -/
abbrev TDual : d.dual ⟶ d.dual :=
  ShadowSide.triangleOneCellDual s d.coev d.ev

end Triangles

section Conversions

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- A lower datum for `A` is a 1-dualizability datum for `A` (Definition 6.4), field for field. -/
def toOneDualizableData {A : B} (d : ShadowDatum .lower A) : OneDualizableData A where
  dual := d.dual
  coev := d.coev
  ev := d.ev
  triangle := d.triangle
  triangleDual := d.triangleDual

/-- An upper datum for `A` with dual `A'` is a 1-dualizability datum for `A'` with dual `A`, field for
field, the two triangle 2-cells exchanging roles: the upper `△` on `U_A` is its `triangleDual` and the
upper `△'` on `U_{A'}` is its `triangle` (the node's mirror dictionary). -/
def upperToOneDualizableData {A : B} (d : ShadowDatum .upper A) : OneDualizableData d.dual where
  dual := A
  coev := d.coev
  ev := d.ev
  triangle := d.triangleDual
  triangleDual := d.triangle

end Conversions

end ShadowDatum

namespace OneDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- A 1-dualizability datum `(A*, C, E, △_A, △_{A*})` for `A` (Definition 6.4) is a one-sided
dualizability datum of the lower side for `A`, field for field (the node's first example; the datum
Proposition 6.11 uses, `prop_shadow`). -/
def toShadowDatum {A : B} (d : OneDualizableData A) : ShadowDatum .lower A where
  dual := d.dual
  coev := d.coev
  ev := d.ev
  triangle := d.triangle
  triangleDual := d.triangleDual

/-- A 1-dualizability datum for `A'` with dual `A` is a one-sided dualizability datum of the upper side
for `A` with dual `A'`: its coevaluation `I → A' ⊗ A` and evaluation `A ⊗ A' → I` have the upper typing,
its `triangleDual` (on `U_A`) is the upper `△` and its `triangle` (on `U_{A'}`) the upper `△'` (the node's
second example: `def_triangle_star`'s `starOneDualizableData`, the data `(A, E*_A, C*_A, △*_{A*}, △*_A)`
for `A*` with dual `A`, gives the upper datum `(A*, E*_A, C*_A, △*_A, △*')` of Theorem 6.18, `lem_dual_shadow`). -/
def toUpperShadowDatum {A' : B} (d : OneDualizableData A') : ShadowDatum .upper d.dual where
  dual := A'
  coev := d.coev
  ev := d.ev
  triangle := d.triangleDual
  triangleDual := d.triangle

@[simp] theorem toShadowDatum_dual {A : B} (d : OneDualizableData A) : d.toShadowDatum.dual = d.dual := rfl
@[simp] theorem toShadowDatum_coev {A : B} (d : OneDualizableData A) : d.toShadowDatum.coev = d.coev := rfl
@[simp] theorem toShadowDatum_ev {A : B} (d : OneDualizableData A) : d.toShadowDatum.ev = d.ev := rfl
@[simp] theorem toShadowDatum_triangle {A : B} (d : OneDualizableData A) :
    d.toShadowDatum.triangle = d.triangle := rfl
@[simp] theorem toShadowDatum_triangleDual {A : B} (d : OneDualizableData A) :
    d.toShadowDatum.triangleDual = d.triangleDual := rfl

/-- The lower datum of a 1-dualizability datum has the triangle 1-cells `T_A`, `T_{A*}` of the datum. -/
theorem toShadowDatum_T {A : B} (d : OneDualizableData A) : d.toShadowDatum.T = d.T := rfl
theorem toShadowDatum_TDual {A : B} (d : OneDualizableData A) : d.toShadowDatum.TDual = d.TDual := rfl

@[simp] theorem toUpperShadowDatum_dual {A' : B} (d : OneDualizableData A') :
    d.toUpperShadowDatum.dual = A' := rfl
@[simp] theorem toUpperShadowDatum_coev {A' : B} (d : OneDualizableData A') :
    d.toUpperShadowDatum.coev = d.coev := rfl
@[simp] theorem toUpperShadowDatum_ev {A' : B} (d : OneDualizableData A') :
    d.toUpperShadowDatum.ev = d.ev := rfl
@[simp] theorem toUpperShadowDatum_triangle {A' : B} (d : OneDualizableData A') :
    d.toUpperShadowDatum.triangle = d.triangleDual := rfl
@[simp] theorem toUpperShadowDatum_triangleDual {A' : B} (d : OneDualizableData A') :
    d.toUpperShadowDatum.triangleDual = d.triangle := rfl

/-- The upper datum of a 1-dualizability datum for `A'` has `T = T_{A'*}` (its `TDual`) and `T' = T_{A'}`. -/
theorem toUpperShadowDatum_T {A' : B} (d : OneDualizableData A') : d.toUpperShadowDatum.T = d.TDual := rfl
theorem toUpperShadowDatum_TDual {A' : B} (d : OneDualizableData A') :
    d.toUpperShadowDatum.TDual = d.T := rfl

/-- The two conversions between lower data and 1-dualizability data are inverse (structure eta). -/
theorem toShadowDatum_toOneDualizableData {A : B} (d : OneDualizableData A) :
    d.toShadowDatum.toOneDualizableData = d := rfl

theorem toOneDualizableData_toShadowDatum {A : B} (d : ShadowDatum .lower A) :
    d.toOneDualizableData.toShadowDatum = d := rfl

/-- The two conversions between upper data for `A` and 1-dualizability data with dual `A` are inverse. -/
theorem upperToOneDualizableData_toUpperShadowDatum {A : B} (d : ShadowDatum .upper A) :
    d.upperToOneDualizableData.toUpperShadowDatum = d := rfl

theorem toUpperShadowDatum_upperToOneDualizableData {A' : B} (d : OneDualizableData A') :
    d.toUpperShadowDatum.upperToOneDualizableData = d := rfl

end OneDualizableData

namespace ShadowDatum

open BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B] {A : B}

/-- The shadow functor `Sh_A : B(A, A) → B(I, I)` of a one-sided dualizability datum (DAG node
`def_shadow_functor_either_side`, DEFINITION): lower `Sh_A(M) = C' ⊙ ((M ⊗ U_{A'}) ⊙ (b_{A,A'} ⊙ E'))`,
the composite of Proposition 6.11 (lines 1090-1106; `C`, then `M ⊗ U`, then `E` with the symmetry where
the circuit crosses, PDF p. 20); upper `Sh_A(M) = C' ⊙ (b_{A',A} ⊙ ((M ⊗ U_{A'}) ⊙ E'))`, the second shadow
`⟨⟨M⟩⟩ = E* ⊙ b_{A*,A} ⊙ (M ⊗ U_{A*}) ⊙ C*` of Theorem 6.18 (lines 1244-1257, Figure 6.26(B)). On a 2-cell
`α : M ⇒ M'` it is the whiskering `C' ◁ ((α ⊗ 1_{U_{A'}}) ▷ (b_{A,A'} ⊙ E'))`, resp.
`C' ◁ (b_{A',A} ◁ ((α ⊗ 1_{U_{A'}}) ▷ E'))`. Built as the composite of `M ↦ (M, U_{A'})`
(`CategoryTheory.Prod.sectL`), the hom-functor of `⊗` (`PrelaxFunctor.mapFunctor`) and the whiskering
functors `Bicategory.postcomp`, `Bicategory.precomp` by the fixed 1-cells, so its values are the node's
composites by `rfl` and its functoriality is Mathlib's (the node's FUNCTORIALITY paragraph). -/
def shadowFunctor : ∀ {s : ShadowSide}, ShadowDatum s A → (A ⟶ A) ⥤ (unitObj B ⟶ unitObj B)
  | .lower, d =>
      CategoryTheory.Prod.sectL (A ⟶ A) (𝟙 d.dual) ⋙ (tensorFun B).mapFunctor (A, d.dual) (A, d.dual) ⋙
        Bicategory.postcomp (A ⊗ d.dual) (braid A d.dual ≫ d.ev) ⋙ Bicategory.precomp (unitObj B) d.coev
  | .upper, d =>
      CategoryTheory.Prod.sectL (A ⟶ A) (𝟙 d.dual) ⋙ (tensorFun B).mapFunctor (A, d.dual) (A, d.dual) ⋙
        Bicategory.postcomp (A ⊗ d.dual) d.ev ⋙ Bicategory.precomp (unitObj B) (braid d.dual A) ⋙
        Bicategory.precomp (unitObj B) d.coev

/-- Lower side, on objects: `Sh_A(M) = C' ⊙ ((M ⊗ U_{A'}) ⊙ (b_{A,A'} ⊙ E'))`. -/
@[simp] theorem shadowFunctor_lower_obj (d : ShadowDatum .lower A) (M : A ⟶ A) :
    (shadowFunctor d).obj M = d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) := rfl

/-- Lower side, on 2-cells: `Sh_A(α) = C' ◁ ((α ⊗ 1_{U_{A'}}) ▷ (b_{A,A'} ⊙ E'))`. -/
@[simp] theorem shadowFunctor_lower_map (d : ShadowDatum .lower A) {M M' : A ⟶ A} (α : M ⟶ M') :
    (shadowFunctor d).map α =
      d.coev ◁ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev)) := rfl

/-- Upper side, on objects: `Sh_A(M) = C' ⊙ (b_{A',A} ⊙ ((M ⊗ U_{A'}) ⊙ E'))`. -/
@[simp] theorem shadowFunctor_upper_obj (d : ShadowDatum .upper A) (M : A ⟶ A) :
    (shadowFunctor d).obj M = d.coev ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.ev)) := rfl

/-- Upper side, on 2-cells: `Sh_A(α) = C' ◁ (b_{A',A} ◁ ((α ⊗ 1_{U_{A'}}) ▷ E'))`. -/
@[simp] theorem shadowFunctor_upper_map (d : ShadowDatum .upper A) {M M' : A ⟶ A} (α : M ⟶ M') :
    (shadowFunctor d).map α =
      d.coev ◁ (braid d.dual A ◁ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 d.dual)) ▷ d.ev)) := rfl

end ShadowDatum

namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B] {A : B} (d : TwoDualizableData A)

/-- The upper datum `(A*, E*_A, C*_A, △*_A, △*')` of Theorem 6.18 for a 2-dualizable 0-cell `A` (the node's
second example; `lem_dual_shadow`): `def_triangle_star`'s 1-dualizability data `starOneDualizableData`
for `A*` with dual `A` (`Cattrace.Bicategory.Monoidal.TriangleStar`: coevaluation `E*`, evaluation `C*`,
triangle 2-cells `△*_{A*}` on `U_{A*}` and `△*_A` on `U_A`, each rebracketed by the associators of `B`),
read as an upper datum for `A`: its coevaluation is `E* : I → A* ⊗ A`, its evaluation `C* : A ⊗ A* → I`,
its `△` on `U_A` is `△*_A` and its `△'` on `U_{A*}` is `△*_{A*}`. -/
abbrev upperShadowDatum : ShadowDatum .upper A :=
  d.starOneDualizableData.toUpperShadowDatum

@[simp] theorem upperShadowDatum_dual : d.upperShadowDatum.dual = d.dual := rfl
@[simp] theorem upperShadowDatum_coev : d.upperShadowDatum.coev = d.evDual := rfl
@[simp] theorem upperShadowDatum_ev : d.upperShadowDatum.ev = d.coevDual := rfl
theorem upperShadowDatum_triangle :
    d.upperShadowDatum.triangle = d.starOneDualizableData.triangleDual := rfl
theorem upperShadowDatum_triangleDual :
    d.upperShadowDatum.triangleDual = d.starOneDualizableData.triangle := rfl

end TwoDualizableData

end Cattrace
