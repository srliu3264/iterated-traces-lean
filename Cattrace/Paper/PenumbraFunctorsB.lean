import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Paper.ShadowEitherSide

/-!
# The four functors `B(A, A) → B(I, I)` of the penumbra of Theorem 6.18

DAG node `def_penumbra_functors_B`: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz
theorems*, proof of Theorem 6.18 (`literature/iterated_traces-src/iterated_traces.tex` lines
1244-1262) and Figure `fig:penumbra_functors_B` (`II-four_shadows.tex`; PDF Figure 6.26 (A)-(D), p. 26;
`GOAL.md`'s "Figure 19"). For a symmetric monoidal bicategory `B` (`Cattrace.SymmetricMonoidalBicategory`)
and a 0-cell `A` with chosen 2-dualizability data `d : TwoDualizableData A` (Definitions 6.4 and 6.16
in the form of condition (3) of `def_2_dualizable`: the dual `A* = d.dual`, `C = d.coev : I → A ⊗ A*`,
`E = d.ev : A* ⊗ A → I`, the triangle 2-cells, the right dual `C* = d.coevDual : A ⊗ A* → I` of `C`
with `I_C`, `P_C` (`d.adjCoev`) and the right dual `E* = d.evDual : I → A* ⊗ A` of `E` with `C_E`, `L_E`
(`d.adjEv`)), the four functors are, for `M ∈ B(A, A)`,

* `⟨M⟩ = C ⊙ ((M ⊗ U_{A*}) ⊙ (b_{A,A*} ⊙ E))`, the shadow of Proposition 6.11 (`sh`);
* `⟨⟨M⟩⟩ = E* ⊙ (b_{A*,A} ⊙ ((M ⊗ U_{A*}) ⊙ C*))`, the paper's "second shadow" (`dsh`);
* `⟨⟨M⟩ = C ⊙ ((M ⊗ U_{A*}) ⊙ C*)` (`csh`);
* `⟨M⟩⟩ = E* ⊙ ((U_{A*} ⊗ M) ⊙ E)` (`esh`),

and on a 2-cell `f : M ⇒ M'` the whiskering of `f ⊗ 1_{U_{A*}}` (resp. `1_{U_{A*}} ⊗ f`) by the other
factors. Conventions: composition is diagrammatic (`M ⊙ N` = `M ≫ N`, "`M` then `N`"); composites are
bracketed from the right, Lean's default for `≫` (fixed with G1, whose `ShadowDatum.shadowFunctor` uses
the same); in the circuit diagrams a 1-cell into `X ⊗ Y` has the strand of `X` below the strand of `Y`,
so `C` emits `A` below `A*`, `E` consumes `A*` below `A`, `E*` emits `A*` below `A`, `C*` consumes `A`
below `A*`, and `M ⊗ U_{A*}` acts on the strand `A`; no associativity or unit 1-cells of `⊗` are
suppressed in these four composites (each factor's target is the next factor's source). Names after
the paper's tex macros `\sh`, `\dsh`, `\csh`, `\esh`, as in `Cattrace.Penumbra`.

## Construction

Each functor is a composite of functors, exactly as G1's `ShadowDatum.shadowFunctor`: the section
`M ↦ (M, U_{A*})` (resp. `(U_{A*}, M)`) into the hom-category of `B × B` (`CategoryTheory.Prod.sectL`,
`sectR`), the hom-functor of the tensor pseudofunctor (`PrelaxFunctor.mapFunctor`), and whiskering by
the fixed 1-cells (`Bicategory.postcomp`, `precomp`). Hence the values are the node's composites by
`rfl` (`sh_obj`, `sh_map`, ...), and the functor laws are Mathlib's (the node: `whiskerLeft_comp`,
`whiskerLeft_id`, `comp_whiskerRight`, `id_whiskerRight`, `map₂_comp`, `map₂_id`). In fact

* `sh d` *is* `ShadowDatum.shadowFunctor d.toOneDualizableData.toShadowDatum`, the lower shadow functor
  of G1 and G4's `ShadowOfSymmetricMonoidal.sh` (`sh_eq_shadowOfSymmetricMonoidal_sh`, `rfl`, stated in
  `Cattrace.Paper.DualShadow`, which imports that data module), the functor Proposition 6.11 makes a shadow (`prop_shadow`);
* `dsh d` *is* `ShadowDatum.shadowFunctor d.upperShadowDatum`, the upper shadow functor for the datum
  `(A*, E*, C*)` (`dsh_eq_upper_shadowFunctor`, `rfl`): that it is a shadow is `lem_dual_shadow`.

The family versions over `data : ∀ A : B, TwoDualizableData A`, as the fields `sh`, `dsh`, `csh`, `esh`
of a `Cattrace.Penumbra B (I ⟶ I)` need them, are `PenumbraFunctorsB.sh data`, ... .
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory

namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A)

/-- `⟨−⟩ : B(A, A) → B(I, I)`, `M ↦ C ⊙ ((M ⊗ U_{A*}) ⊙ (b_{A,A*} ⊙ E))`: the shadow of Proposition
6.11 for the 1-dualizability part of `d` (Figure 6.26 (A); `C` emits `A` below `A*`, `M` acts on the
strand `A`, `b_{A,A*}` exchanges the two strands, `E` consumes `A*` below `A`). It is G1's lower
`ShadowDatum.shadowFunctor` and G4's `ShadowOfSymmetricMonoidal.sh`. -/
def sh : (A ⟶ A) ⥤ (unitObj B ⟶ unitObj B) :=
  ShadowDatum.shadowFunctor d.toOneDualizableData.toShadowDatum

/-- `⟨⟨−⟩⟩ : B(A, A) → B(I, I)`, `M ↦ E* ⊙ (b_{A*,A} ⊙ ((M ⊗ U_{A*}) ⊙ C*))`: the paper's "second shadow"
(lines 1244-1250; Figure 6.26 (B); `E*` emits `A*` below `A`, `b_{A*,A}` puts the strand `A` at the
bottom, `M` acts on it, `C*` consumes `A` below `A*`). It is G1's upper `ShadowDatum.shadowFunctor` for
the datum `(A*, E*, C*)` (`TwoDualizableData.upperShadowDatum`). -/
def dsh : (A ⟶ A) ⥤ (unitObj B ⟶ unitObj B) :=
  ShadowDatum.shadowFunctor d.upperShadowDatum

/-- `⟨⟨−⟩ : B(A, A) → B(I, I)`, `M ↦ C ⊙ ((M ⊗ U_{A*}) ⊙ C*)` (Figure 6.26 (C); `C` emits `A` below `A*`,
`M` acts on the strand `A`, `C*` consumes `A` below `A*`): the first of the paper's "two other
bicategorical compositions defined using `C`, `E` and their duals" (line 1255). -/
def csh : (A ⟶ A) ⥤ (unitObj B ⟶ unitObj B) :=
  CategoryTheory.Prod.sectL (A ⟶ A) (𝟙 d.dual) ⋙ (tensorFun B).mapFunctor (A, d.dual) (A, d.dual) ⋙
    Bicategory.postcomp (A ⊗ d.dual) d.coevDual ⋙ Bicategory.precomp (unitObj B) d.coev

/-- `⟨−⟩⟩ : B(A, A) → B(I, I)`, `M ↦ E* ⊙ ((U_{A*} ⊗ M) ⊙ E)` (Figure 6.26 (D); `E*` emits `A*` below `A`,
`M` acts on the strand `A` above `A*`, `E` consumes `A*` below `A`): the second of the paper's "two
other bicategorical compositions" (line 1255). -/
def esh : (A ⟶ A) ⥤ (unitObj B ⟶ unitObj B) :=
  CategoryTheory.Prod.sectR (𝟙 d.dual) (A ⟶ A) ⋙ (tensorFun B).mapFunctor (d.dual, A) (d.dual, A) ⋙
    Bicategory.postcomp (d.dual ⊗ A) d.ev ⋙ Bicategory.precomp (unitObj B) d.evDual

section Values

variable {M M' : A ⟶ A}

/-- `⟨M⟩ = C ⊙ ((M ⊗ U_{A*}) ⊙ (b_{A,A*} ⊙ E))`. -/
@[simp] theorem sh_obj (M : A ⟶ A) :
    d.sh.obj M = d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) := rfl

/-- `⟨f⟩ = C ◁ ((f ⊗ 1_{U_{A*}}) ▷ (b_{A,A*} ⊙ E))`. -/
@[simp] theorem sh_map (f : M ⟶ M') :
    d.sh.map f = d.coev ◁ ((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev)) := rfl

/-- `⟨⟨M⟩⟩ = E* ⊙ (b_{A*,A} ⊙ ((M ⊗ U_{A*}) ⊙ C*))`. -/
@[simp] theorem dsh_obj (M : A ⟶ A) :
    d.dsh.obj M = d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) := rfl

/-- `⟨⟨f⟩⟩ = E* ◁ (b_{A*,A} ◁ ((f ⊗ 1_{U_{A*}}) ▷ C*))`. -/
@[simp] theorem dsh_map (f : M ⟶ M') :
    d.dsh.map f =
      d.evDual ◁ (braid d.dual A ◁ ((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual)) ▷ d.coevDual)) := rfl

/-- `⟨⟨M⟩ = C ⊙ ((M ⊗ U_{A*}) ⊙ C*)`. -/
@[simp] theorem csh_obj (M : A ⟶ A) :
    d.csh.obj M = d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) := rfl

/-- `⟨⟨f⟩ = C ◁ ((f ⊗ 1_{U_{A*}}) ▷ C*)`. -/
@[simp] theorem csh_map (f : M ⟶ M') :
    d.csh.map f = d.coev ◁ ((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual)) ▷ d.coevDual) := rfl

/-- `⟨M⟩⟩ = E* ⊙ ((U_{A*} ⊗ M) ⊙ E)`. -/
@[simp] theorem esh_obj (M : A ⟶ A) :
    d.esh.obj M = d.evDual ≫ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev) := rfl

/-- `⟨f⟩⟩ = E* ◁ ((1_{U_{A*}} ⊗ f) ▷ E)`. -/
@[simp] theorem esh_map (f : M ⟶ M') :
    d.esh.map f = d.evDual ◁ ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ f) ▷ d.ev) := rfl

end Values

/-- `⟨−⟩` is the shadow functor of Proposition 6.11 (G1's lower `ShadowDatum.shadowFunctor` of the
1-dualizability datum of `d`), as the same term. -/
theorem sh_eq_shadowFunctor : d.sh = ShadowDatum.shadowFunctor d.toOneDualizableData.toShadowDatum :=
  rfl

/-- `⟨⟨−⟩⟩` is G1's upper `ShadowDatum.shadowFunctor` of the datum `(A*, E*, C*)` of `def_triangle_star`,
as the same term (`lem_dual_shadow` shows it is a shadow). -/
theorem dsh_eq_upper_shadowFunctor : d.dsh = ShadowDatum.shadowFunctor d.upperShadowDatum := rfl

end TwoDualizableData

/-! ### The families over the data of every 0-cell

The four functors as families over the chosen data of every 0-cell, in the form the fields `sh`,
`dsh`, `csh`, `esh` of a penumbra `Cattrace.Penumbra B (I ⟶ I)` take (Definition 5.1), and G4's
`ShadowOfSymmetricMonoidal.sh data`. -/

namespace PenumbraFunctorsB

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableData A)

/-- `⟨−⟩_A` for every `A`. -/
abbrev sh (A : B) : (A ⟶ A) ⥤ (unitObj B ⟶ unitObj B) := (data A).sh

/-- `⟨⟨−⟩⟩_A` for every `A`. -/
abbrev dsh (A : B) : (A ⟶ A) ⥤ (unitObj B ⟶ unitObj B) := (data A).dsh

/-- `⟨⟨−⟩_A` for every `A`. -/
abbrev csh (A : B) : (A ⟶ A) ⥤ (unitObj B ⟶ unitObj B) := (data A).csh

/-- `⟨−⟩⟩_A` for every `A`. -/
abbrev esh (A : B) : (A ⟶ A) ⥤ (unitObj B ⟶ unitObj B) := (data A).esh

end PenumbraFunctorsB

end Cattrace
