import Cattrace.Bicategory.Monoidal.Dualizable

/-!
# Dual pairs of 0-cells in a monoidal bicategory (Pstrągowski)

DAG node `pstragowski_defn_dual_pair`. Source: P. Pstrągowski, *On dualizable objects in monoidal
bicategories, framed surfaces and the Cobordism Hypothesis* (arXiv:1411.6691;
`literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`),
Section 2.1 "Dual pairs": the Definition at lines 627-668 (the two triangles for `α` and `β`), the
Notation `⟨L, R⟩_d` (lines 670-672) and the Proposition at lines 676-683 ("an object `L` is
dualizable if and only if it can be made part of a dual pair `⟨L, R⟩_d`").

A *dual pair* in a monoidal bicategory `M` is a tuple `(L, R, e, c, α, β)`: 0-cells `L, R`, an
evaluation `e : L ⊗ R → I`, a coevaluation `c : I → R ⊗ L`, and two invertible 2-cells, the *cusp
isomorphisms*,

* `α : U_L ⇒ r•_L ⊙ (U_L ⊗ c) ⊙ a•_{L,R,L} ⊙ (e ⊗ U_L) ⊙ l_L`
  (`L → L ⊗ I → L ⊗ (R ⊗ L) → (L ⊗ R) ⊗ L → I ⊗ L → L`), and
* `β : U_R ⇒ l•_R ⊙ (c ⊗ U_R) ⊙ a_{R,L,R} ⊙ (U_R ⊗ e) ⊙ r_R`
  (`R → I ⊗ R → (R ⊗ L) ⊗ R → R ⊗ (L ⊗ R) → R ⊗ I → R`),

written here in diagrammatic order (Pstrągowski's `g ∘ f` is `f ⊙ g`, Mathlib's `f ≫ g`), with his
`a•, l•, r•` the adjoint inverses `assocInv`, `lunitInv`, `runitInv` and his `X ⊗ f` the 1-cell
`𝟙 X ⊗ₘ f`.

## Dictionary with Definition 6.4 of the paper (`Cattrace.Bicategory.Monoidal.Dualizable`)

With `(A, A') := (R, L)`, the target of `β` is literally `triangleOneCell coev ev` and the target of
`α` is literally `triangleOneCellDual coev ev` (same factors, same bracketing, same inverses): a dual
pair `⟨L, R⟩_d` is exactly 1-dualizability data `Cattrace.OneDualizableData R` for `R` with
`dual = L`, `coev = c`, `ev = e`, `triangle = β` and `triangleDual = α`. So the paper's
`(A*, C, E, △_A, △_{A*})` is the dual pair `(L, R, e, c, α, β) = (A*, A, E, C, △_{A*}, △_A)`, and
Pstrągowski's "`L` is (left) dualizable" refers to the paper's dual `A* = L`, while the paper's
"`A` is 1-dualizable" refers to his `R = A`. The two conversions `DualPair.toOneDualizableData`,
`OneDualizableData.toDualPair` are inverse by `rfl`, and `DualPair.sigmaEquiv` packages this as
`(Σ L, DualPair L R) ≃ OneDualizableData R`; the structure `DualPair L R` exists only to carry
Pstrągowski's letters, with `L` and `R` as parameters, for his Swallowtail equations, Lemma
`lem:hom_equivalences` and the strictification theorem (`pstragowski_defn_coherent_dual_pair`,
`pstragowski_lem_hom_equivalences`, `pstragowski_thm_strictification_gray_case`).

## Main declarations

* `Cattrace.MonoidalBicategory.DualPair L R`: the dual pairs `⟨L, R⟩_d`, fields `ev`, `coev`,
  `cuspL` (`α`), `cuspR` (`β`).
* `Cattrace.MonoidalBicategory.DualPair.toOneDualizableData`, `Cattrace.OneDualizableData.toDualPair`,
  `Cattrace.MonoidalBicategory.DualPair.sigmaEquiv`: the dictionary above.
* `Cattrace.MonoidalBicategory.LeftDualizable L`: "`L` is (left) dualizable", as Pstrągowski's
  Proposition characterizes it: `L` is part of a dual pair `⟨L, R⟩_d` for some `R`; and
  `Cattrace.MonoidalBicategory.oneDualizable_iff_exists_dualPair`: the paper's `OneDualizable R` is
  "`R` is the second member of a dual pair".

Only the structure `MonoidalBicategoryStruct` (tensor, unit, associator, unitors) is used, as in
`Dualizable`; the 2-unitors and axioms of `MonoidalBicategory` are not needed to state the notion.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- A dual pair `⟨L, R⟩_d = (L, R, e, c, α, β)` in a monoidal bicategory (Pstrągowski, Section 2.1,
Definition at lines 627-668 of `on_dualizable_objects_in_monoidal_bicategories.tex`; DAG node
`pstragowski_defn_dual_pair`): the evaluation `e : L ⊗ R → I`, the coevaluation `c : I → R ⊗ L`, and
the cusp isomorphisms `α` on `L` and `β` on `R`, written in diagrammatic order with the adjoint
inverses `assocInv`, `lunitInv`, `runitInv` for his `a•`, `l•`, `r•`. Under `(A, A') := (R, L)` this is
`Cattrace.OneDualizableData R` with `dual = L` (`DualPair.toOneDualizableData`,
`OneDualizableData.toDualPair`): the target of `cuspR` is `triangleOneCell coev ev` and that of
`cuspL` is `triangleOneCellDual coev ev`, definitionally. -/
structure DualPair (L R : B) where
  /-- The evaluation `e : L ⊗ R → I`. -/
  ev : L ⊗ R ⟶ unitObj B
  /-- The coevaluation `c : I → R ⊗ L`. -/
  coev : unitObj B ⟶ R ⊗ L
  /-- The cusp isomorphism `α : U_L ⇒ r•_L ⊙ (U_L ⊗ c) ⊙ a•_{L,R,L} ⊙ (e ⊗ U_L) ⊙ l_L` (Pstrągowski's
  first triangle, lines 636-651): `L → L ⊗ I → L ⊗ (R ⊗ L) → (L ⊗ R) ⊗ L → I ⊗ L → L`. Its target is
  `triangleOneCellDual coev ev` (the paper's `T_{A*}`, `△_{A*}` of Definition 6.4). -/
  cuspL : 𝟙 L ≅ runitInv L ≫ (𝟙 L ⊗ₘ coev) ≫ assocInv L R L ≫ (ev ⊗ₘ 𝟙 L) ≫ lunit L
  /-- The cusp isomorphism `β : U_R ⇒ l•_R ⊙ (c ⊗ U_R) ⊙ a_{R,L,R} ⊙ (U_R ⊗ e) ⊙ r_R` (Pstrągowski's
  second triangle, lines 653-668): `R → I ⊗ R → (R ⊗ L) ⊗ R → R ⊗ (L ⊗ R) → R ⊗ I → R`. Its target is
  `triangleOneCell coev ev` (the paper's `T_A`, `△_A` of Definition 6.4). -/
  cuspR : 𝟙 R ≅ lunitInv R ≫ (coev ⊗ₘ 𝟙 R) ≫ assoc R L R ≫ (𝟙 R ⊗ₘ ev) ≫ runit R

namespace DualPair

variable {L R : B} (p : DualPair L R)

/-- The target of `cuspR` is the triangle 1-cell `T_R` of Definition 6.4 for the data `(coev, ev)`
read as data for `R` with dual `L`; by definition (`triangleOneCell` is an abbreviation). -/
theorem cuspR_target :
    (lunitInv R ≫ (p.coev ⊗ₘ 𝟙 R) ≫ assoc R L R ≫ (𝟙 R ⊗ₘ p.ev) ≫ runit R) =
      triangleOneCell p.coev p.ev :=
  rfl

/-- The target of `cuspL` is the dual triangle 1-cell `T_L` of Definition 6.4 for `(coev, ev)`; by
definition (`triangleOneCellDual` is an abbreviation). -/
theorem cuspL_target :
    (runitInv L ≫ (𝟙 L ⊗ₘ p.coev) ≫ assocInv L R L ≫ (p.ev ⊗ₘ 𝟙 L) ≫ lunit L) =
      triangleOneCellDual p.coev p.ev :=
  rfl

/-- The dictionary, one way: a dual pair `⟨L, R⟩_d` is 1-dualizability data for `R` with dual `L`
(Definition 6.4 of the paper, `Cattrace.OneDualizableData`): `C = coev`, `E = ev`, `△_R = cuspR`,
`△_L = cuspL`. The paper's `(A*, C, E, △_A, △_{A*})` is the dual pair `(A*, A, E, C, △_{A*}, △_A)`. -/
@[simps]
def toOneDualizableData : OneDualizableData R where
  dual := L
  coev := p.coev
  ev := p.ev
  triangle := p.cuspR
  triangleDual := p.cuspL

end DualPair

end MonoidalBicategory

namespace OneDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B] {A : B}

/-- The dictionary, the other way: 1-dualizability data `(A*, C, E, △_A, △_{A*})` for `A` is the dual
pair `⟨A*, A⟩_d = (A*, A, E, C, △_{A*}, △_A)` of Pstrągowski (`Cattrace.MonoidalBicategory.DualPair`). -/
@[simps]
def toDualPair (d : OneDualizableData A) : DualPair d.dual A where
  ev := d.ev
  coev := d.coev
  cuspL := d.triangleDual
  cuspR := d.triangle

/-- The two conversions are inverse (by structure eta). -/
@[simp]
theorem toDualPair_toOneDualizableData (d : OneDualizableData A) :
    d.toDualPair.toOneDualizableData = d :=
  rfl

end OneDualizableData

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

namespace DualPair

variable {L R : B}

/-- The two conversions are inverse (by structure eta). -/
@[simp]
theorem toOneDualizableData_toDualPair (p : DualPair L R) :
    p.toOneDualizableData.toDualPair = p :=
  rfl

/-- The dictionary as an equivalence of types: 1-dualizability data for `R` (Definition 6.4) is the
same as a dual pair `⟨L, R⟩_d` together with its first member `L` (Pstrągowski, Section 2.1). Both
round trips hold by `rfl`. -/
def sigmaEquiv (R : B) : (Σ L : B, DualPair L R) ≃ OneDualizableData R where
  toFun p := p.2.toOneDualizableData
  invFun d := ⟨d.dual, d.toDualPair⟩
  left_inv _ := rfl
  right_inv _ := rfl

end DualPair

/-- "`L` is (left) dualizable" (Pstrągowski, Section 2.1, Proposition at lines 676-683: an object `L`
is dualizable if and only if it can be made part of a dual pair `⟨L, R⟩_d` for some `R`, which is
taken here as the definition, his homotopy-category definition at lines 620-622 being out of scope;
DAG node `pstragowski_defn_dual_pair`, last sentence). In the paper's letters `L` is the dual `A*` of
a 1-dualizable `A = R`. -/
abbrev LeftDualizable (L : B) : Prop :=
  ∃ R : B, Nonempty (DualPair L R)

/-- The paper's "`R` is 1-dualizable" (`Cattrace.OneDualizable`, Definition 6.4) says that `R` is
the second member of some dual pair `⟨L, R⟩_d`; by the dictionary `DualPair.sigmaEquiv`. -/
theorem oneDualizable_iff_exists_dualPair (R : B) :
    OneDualizable R ↔ ∃ L : B, Nonempty (DualPair L R) :=
  ⟨fun ⟨d⟩ => ⟨d.dual, ⟨d.toDualPair⟩⟩, fun ⟨_, ⟨p⟩⟩ => ⟨p.toOneDualizableData⟩⟩

end MonoidalBicategory

end Cattrace
