import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.AdjointEquivalenceSymm

/-!
# The triangle 1-cells of a 2-dualizable 0-cell form dual pairs

DAG node `lem_triangle_dual_pair`. Let `B` be a monoidal bicategory (Campbell–Ponto, *Iterated traces
in 2-categories and Lefschetz theorems*, Definition 6.3; `Cattrace.MonoidalBicategoryStruct`) and `A` a
2-dualizable 0-cell with chosen data `d : Cattrace.TwoDualizableData A` (Definitions 6.4 and 6.16,
`iterated_traces.tex` lines 988-1003 and 1194-1202): a dual `A*`, `C ∈ B(I, A ⊗ A*)`, `E ∈ B(A* ⊗ A, I)`,
the triangle 2-cells `△_A : U_A ⇒ T_A` and `△_{A*} : U_{A*} ⇒ T'_{A*}`, and the dual pairs
`adj_C = (C, C*, I_C, P_C)` and `adj_E = (E, E*, C_E, L_E)` (`d.adjCoev`, `d.adjEv`). The lemma is not
stated in the paper: it is what the proof of Theorem 6.18 uses when it draws `I_C`, `C_E`, `P_C`, `L_E`
inside the circuit diagrams of Figures `fig:dual_triangle_2` and `fig:triangle_star_invertible` (lines
1219-1235; PDF Figures 6.23-6.24, p. 25) with the associativity, unit and interchange cells suppressed
(Section 6, lines 1049-1050). Its two sides, for the two triangles of Definition 6.4:

* **Lower side** (`△_A`). `T_A = L^•_A ⊙ (C ⊗ U_A) ⊙ a_{A,A*,A} ⊙ (U_A ⊗ E) ⊙ R_A` (`d.T`) and
  `T*_A = R^•_A ⊙ (U_A ⊗ E*) ⊙ a^•_{A,A*,A} ⊙ (C* ⊗ U_A) ⊙ L_A` (`d.TStar`) form a dual pair `T_A ⊣ T*_A`,
  the composite (Lemma 2.11, `Bicategory.Adjunction.comp`) of the five dual pairs
  `adj_L = L^•_A ⊣ L_A` (`lunitInvAdj A`), `adj^A_C = F_A(adj_C) = (C ⊗ U_A) ⊣ (C* ⊗ U_A)`
  (`d.adjCoevRight`), `adj_a = a ⊣ a^•` (`assocAdj A A* A`), `adj^A_E = G_A(adj_E) = (U_A ⊗ E) ⊣ (U_A ⊗ E*)`
  (`d.adjEvLeft`) and `adj_R = R_A ⊣ R^•_A` (`runitAdj A`), in this order: `d.triangleAdjunction`.
* **Upper side** (`△_{A*}`, the mirror image, which the paper does not draw).
  `T'_{A*} = R^•_{A*} ⊙ (U_{A*} ⊗ C) ⊙ a^•_{A*,A,A*} ⊙ (E ⊗ U_{A*}) ⊙ L_{A*}` (`d.TDual`) and
  `T*'_{A*} = L^•_{A*} ⊙ (E* ⊗ U_{A*}) ⊙ a_{A*,A,A*} ⊙ (U_{A*} ⊗ C*) ⊙ R_{A*}` (`d.TStarDual`) form a dual
  pair, the composite of `adj'_R = R^•_{A*} ⊣ R_{A*}` (`runitInvAdj A*`),
  `adj^{A*}_C = G_{A*}(adj_C) = (U_{A*} ⊗ C) ⊣ (U_{A*} ⊗ C*)` (`d.adjCoevLeft`), `adj'_a = a^• ⊣ a`
  (`assocInvAdj A* A A*`), `adj^{A*}_E = F_{A*}(adj_E) = (E ⊗ U_{A*}) ⊣ (E* ⊗ U_{A*})` (`d.adjEvRight`) and
  `adj'_L = L_{A*} ⊣ L^•_{A*}` (`lunitAdj A*`): `d.triangleAdjunctionDual`.

Here `F_Y = − ⊗ Y` and `G_Y = Y ⊗ −` are the pseudofunctors `tensorRight Y`, `tensorLeft Y` of
`Cattrace.Bicategory.Monoidal.TensorWith` (DAG node `def_tensor_with_0_cell`), which carry dual pairs to
dual pairs (`Pseudofunctor.mapAdjunction`); the component adjoint equivalences of the associator and the
unitors are `(assocEquiv B).app`, `(lunitEquiv B).app`, `(runitEquiv B).app`
(`Cattrace.Bicategory.PseudonaturalAdjointEquivalence`, DAG node `def_pseudonatural_adjoint_equivalence`),
with `.adj : hom ⊣ inv` (Mathlib) and `.symm.adj : inv ⊣ hom` (`Cattrace.Bicategory.AdjointEquivalenceSymm`,
DAG node `lem_adjoint_equivalence_symm`). The construction is pure composition, so nothing is left to
prove: the triangle identities of the composite are Mathlib's `Adjunction.comp` (Lemma 2.11,
DAG node `lem_duals_compose`).

## The unit and counit, as the node writes them

Mathlib's `Adjunction.comp adj₁ adj₂` has unit `compUnit adj₁ adj₂ = adj₁.unit ⊗≫ f₁ ◁ adj₂.unit ▷ g₁ ⊗≫ 𝟙 _`
("`η₁`, then `η₂` inserted between `f₁` and `g₁`") and counit
`compCounit adj₁ adj₂ = 𝟙 _ ⊗≫ g₂ ◁ adj₁.counit ▷ f₂ ⊗≫ adj₂.counit` ("`ε₁` on `g₁ ⊙ f₁` in the middle,
then `ε₂`"), where `⊗≫` inserts the associators and unitors of `B`. Unwinding the right-nested composite
`adj_L.comp (adj^A_C.comp (adj_a.comp (adj^A_E.comp adj_R)))` four times therefore gives exactly the node's

`η_T = c_L⁻¹ ; L^•_A ◁ [η_C ; (C ⊗ U_A) ◁ [u_a ; a ◁ [η_E ; (U_A ⊗ E) ◁ u_R ▷ (U_A ⊗ E*)] ▷ a^•] ▷ (C* ⊗ U_A)] ▷ L_A`

(insert `L^•_A ⊙ L_A` by `c_L⁻¹`, between them `(C ⊗ U_A) ⊙ (C* ⊗ U_A)` by `η_C`, between those `a ⊙ a^•` by
`u_a`, then `(U_A ⊗ E) ⊙ (U_A ⊗ E*)` by `η_E`, then `R_A ⊙ R^•_A` by `u_R`), and

`ε_T = u_L⁻¹` on `L_A ⊙ L^•_A` in the middle of `T*_A ⊙ T_A`, then `ε_C`, then `c_a`, then `ε_E`, then `c_R`,

each inside the previous (`triangleAdjunction_unit`, `triangleAdjunction_counit` are the first level of
this unwinding, by `rfl`; `triangleAdjunction_unit_eq`, `triangleAdjunction_counit_eq` the whole of it, by
coherence, since the structural isomorphisms `⊗≫` picks for the concrete composites differ from Mathlib's
generic ones by coherence only). The upper side unwinds likewise to `η'_T = c'_R⁻¹ ; R^•_{A*} ◁ [η'_C ; … ◁ [c'_a⁻¹ ;
a^• ◁ [η'_E ; … ◁ u'_L ▷ …] ▷ a] ▷ …] ▷ R_{A*}` and `ε'_T = u'_R⁻¹, ε'_C, u'_a⁻¹, ε'_E, c'_L`. Here `η_C`,
`ε_C`, `η_E`, `ε_E` are the units and counits of `mapAdjunction`, i.e. `I_C`, `P_C`, `C_E`, `L_E` conjugated
by the constraint cells of `F_A`, `G_A` (`mapAdjunction_unit`, `mapAdjunction_counit`), as the node writes
them; `c_L⁻¹`, `u_L⁻¹` are the unit and counit of `((lunitEquiv B).app A).symm.adj` (`symm_unit`,
`symm_counit`), `u_a`, `c_a`, `u_R`, `c_R` those of the `.adj` of the components.

## Bracketing

Composites written without brackets are bracketed from the right, as in
`Cattrace.Bicategory.Monoidal.Dualizable`; the left adjoints `d.T`, `d.TDual` of the right-nested
composites are *definitionally* `triangleOneCell`, `triangleOneCellDual` of that module. The right
adjoint of `Adjunction.comp adj₁ adj₂` is `g₂ ≫ g₁`, so the right adjoint of a right-nested composite
is bracketed from the *left*: `T*_A` is `(((R^•_A ≫ (U_A ⊗ E*)) ≫ a^•) ≫ (C* ⊗ U_A)) ≫ L_A`
(`triangleOneCellStar`), and likewise `T*'_{A*}` (`triangleOneCellStarDual`). The DAG node
`def_triangle_star` leaves the associators between bracketings of `T*_A` implicit; this is the bracketing
`Adjunction.comp` imposes, and any other differs from it by associators of `B`.

## The `P`/`Q` split

For `lem_dual_triangle_compare` (G4) the composite is also given in two halves,
`adj_P = (adj_L ∘ adj^A_C) ∘ adj_a : P ⊣ P*` with `P = (L^•_A ≫ (C ⊗ U_A)) ≫ a`,
`P* = a^• ≫ ((C* ⊗ U_A) ≫ L_A)` (`d.adjP`), and `adj_Q = adj^A_E ∘ adj_R : Q ⊣ Q*` with
`Q = (U_A ⊗ E) ≫ R_A`, `Q* = R^•_A ≫ (U_A ⊗ E*)` (`d.adjQ`); the mirror `adj'_P`, `adj'_Q` are
`d.adjPDual`, `d.adjQDual`. `adj_P.comp adj_Q` has the same unit and counit as `d.triangleAdjunction` up
to the associators of `B` that rebracket `P ≫ Q` to `T_A` (`splitLeftIso`) and `Q* ≫ P*` to `T*_A`
(`splitRightIso`): `adjP_comp_adjQ_unit`, `adjP_comp_adjQ_counit`, and their mirrors.

## Main declarations

* `Cattrace.MonoidalBicategory.lunitAdj`, `lunitInvAdj`, `runitAdj`, `runitInvAdj`, `assocAdj`,
  `assocInvAdj`: the component adjoint equivalences of `L`, `R`, `a` as dual pairs, both ways.
* `Cattrace.MonoidalBicategory.triangleOneCellStar`, `triangleOneCellStarDual`: `T*_A`, `T*'_{A*}`.
* `Cattrace.TwoDualizableData.TStar`, `TStarDual`, `adjCoevRight`, `adjEvLeft`, `adjCoevLeft`, `adjEvRight`.
* `Cattrace.TwoDualizableData.triangleAdjunction : d.T ⊣ d.TStar` and
  `triangleAdjunctionDual : d.TDual ⊣ d.TStarDual`, with `_unit`, `_counit` simp lemmas (first level,
  `rfl`) and `_unit_eq`, `_counit_eq` (fully unwound to the node's `η_T`, `ε_T`, `η'_T`, `ε'_T`, by coherence).
* `Cattrace.TwoDualizableData.adjP`, `adjQ`, `adjPDual`, `adjQDual`, `splitLeftIso`, `splitRightIso`,
  `splitLeftIsoDual`, `splitRightIsoDual`, and the four relation lemmas.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The component `L_X ⊣ L^•_X` of the left unitor as a dual pair, with unit `u_L : U_{I ⊗ X} ≅ L_X ⊙ L^•_X`
and counit `c_L : L^•_X ⊙ L_X ≅ U_X` (Mathlib's `Equivalence.adj` of the component adjoint equivalence;
DAG node `mathlib_bicategory_equivalence`). The `adj'_L` of `lem_triangle_dual_pair` at `X = A*`. -/
abbrev lunitAdj (X : B) : lunit X ⊣ lunitInv X :=
  (Pseudofunctor.AdjEquiv.app (lunitEquiv B) X).adj

/-- The dual pair `L^•_X ⊣ L_X`, with unit `c_L⁻¹ : U_X ⇒ L^•_X ⊙ L_X` and counit
`u_L⁻¹ : L_X ⊙ L^•_X ⇒ U_{I ⊗ X}`: the inverse adjoint equivalence (`Bicategory.Equivalence.symm`, DAG
node `lem_adjoint_equivalence_symm`) of the component of the left unitor. The `adj_L` of
`lem_triangle_dual_pair` at `X = A`. -/
abbrev lunitInvAdj (X : B) : lunitInv X ⊣ lunit X :=
  (Pseudofunctor.AdjEquiv.app (lunitEquiv B) X).symm.adj

/-- The component `R_X ⊣ R^•_X` of the right unitor as a dual pair, with unit `u_R` and counit `c_R`.
The `adj_R` of `lem_triangle_dual_pair` at `X = A`. -/
abbrev runitAdj (X : B) : runit X ⊣ runitInv X :=
  (Pseudofunctor.AdjEquiv.app (runitEquiv B) X).adj

/-- The dual pair `R^•_X ⊣ R_X`, with unit `c_R⁻¹` and counit `u_R⁻¹` (the inverse adjoint equivalence
of the component of the right unitor). The `adj'_R` of `lem_triangle_dual_pair` at `X = A*`. -/
abbrev runitInvAdj (X : B) : runitInv X ⊣ runit X :=
  (Pseudofunctor.AdjEquiv.app (runitEquiv B) X).symm.adj

/-- The component `a_{X,Y,Z} ⊣ a^•_{X,Y,Z}` of the associator as a dual pair, with unit `u_a` and
counit `c_a`. The `adj_a` of `lem_triangle_dual_pair` at `(A, A*, A)`. -/
abbrev assocAdj (X Y Z : B) : assoc X Y Z ⊣ assocInv X Y Z :=
  (Pseudofunctor.AdjEquiv.app (assocEquiv B) (X, Y, Z)).adj

/-- The dual pair `a^•_{X,Y,Z} ⊣ a_{X,Y,Z}`, with unit `c_a⁻¹` and counit `u_a⁻¹` (the inverse adjoint
equivalence of the component of the associator). The `adj'_a` of `lem_triangle_dual_pair` at
`(A*, A, A*)`. -/
abbrev assocInvAdj (X Y Z : B) : assocInv X Y Z ⊣ assoc X Y Z :=
  (Pseudofunctor.AdjEquiv.app (assocEquiv B) (X, Y, Z)).symm.adj

/-- The 1-cell `T*_A = R^•_A ⊙ (U_A ⊗ E*) ⊙ a^•_{A,A',A} ⊙ (C* ⊗ U_A) ⊙ L_A : A → A`, for right duals
`C* : A ⊗ A' → I` of a coevaluation and `E* : I → A' ⊗ A` of an evaluation
(`A → A ⊗ I → A ⊗ (A' ⊗ A) → (A ⊗ A') ⊗ A → I ⊗ A → A`): the right adjoint of `triangleOneCell`, the
target of `def_triangle_star`'s `△*_A`. Bracketed from the *left*, as the right adjoint of the right-nested
`Adjunction.comp` is (`g₂ ≫ g₁`); in the circuit diagram the strand `A` enters the lower input of `C*`,
`E*` emits `A*` into its upper input and emits `A` onward. -/
abbrev triangleOneCellStar {A A' : B} (coevDual : A ⊗ A' ⟶ unitObj B) (evDual : unitObj B ⟶ A' ⊗ A) :
    A ⟶ A :=
  (((runitInv A ≫ (𝟙 A ⊗ₘ evDual)) ≫ assocInv A A' A) ≫ (coevDual ⊗ₘ 𝟙 A)) ≫ lunit A

/-- The 1-cell `T*'_{A'} = L^•_{A'} ⊙ (E* ⊗ U_{A'}) ⊙ a_{A',A,A'} ⊙ (U_{A'} ⊗ C*) ⊙ R_{A'} : A' → A'`
(`A' → I ⊗ A' → (A' ⊗ A) ⊗ A' → A' ⊗ (A ⊗ A') → A' ⊗ I → A'`): the right adjoint of
`triangleOneCellDual`, the target of `def_triangle_star`'s mirror 2-cell `△*_{A*}`; the mirror image of
`triangleOneCellStar`, bracketed from the left for the same reason. In the circuit diagram `E*` emits
`A*` and `A` below the strand `A*`, `C*` consumes `E*`'s `A` and the strand, and `E*`'s `A*` continues. -/
abbrev triangleOneCellStarDual {A A' : B} (coevDual : A ⊗ A' ⟶ unitObj B)
    (evDual : unitObj B ⟶ A' ⊗ A) : A' ⟶ A' :=
  (((lunitInv A' ≫ (evDual ⊗ₘ 𝟙 A')) ≫ assoc A' A A') ≫ (𝟙 A' ⊗ₘ coevDual)) ≫ runit A'

end MonoidalBicategory

open MonoidalBicategory

namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B] {A : B}
  (d : TwoDualizableData A)

/-- `T*_A = R^•_A ⊙ (U_A ⊗ E*) ⊙ a^• ⊙ (C* ⊗ U_A) ⊙ L_A`, the right dual of `d.T` (`triangleOneCellStar`). -/
abbrev TStar : A ⟶ A :=
  triangleOneCellStar d.coevDual d.evDual

/-- `T*'_{A*} = L^•_{A*} ⊙ (E* ⊗ U_{A*}) ⊙ a ⊙ (U_{A*} ⊗ C*) ⊙ R_{A*}`, the right dual of `d.TDual`
(`triangleOneCellStarDual`). -/
abbrev TStarDual : d.dual ⟶ d.dual :=
  triangleOneCellStarDual d.coevDual d.evDual

/-- `adj^A_C = F_A(adj_C) : (C ⊗ U_A) ⊣ (C* ⊗ U_A)`, the dual pair `(C, C*)` carried by `− ⊗ A`
(`Pseudofunctor.mapAdjunction`, DAG node `mathlib_pseudofunctor_map_adjunction`); its unit `η_C` and
counit `ε_C` are `I_C ⊗ 1_{U_A}` and `P_C ⊗ 1_{U_A}` conjugated by the constraint cells of `− ⊗ A`
(`mapAdjunction_unit`, `mapAdjunction_counit`). -/
abbrev adjCoevRight : (d.coev ⊗ₘ 𝟙 A) ⊣ (d.coevDual ⊗ₘ 𝟙 A) :=
  (tensorRight A).mapAdjunction d.adjCoev

/-- `adj^A_E = G_A(adj_E) : (U_A ⊗ E) ⊣ (U_A ⊗ E*)`, the dual pair `(E, E*)` carried by `A ⊗ −`; its unit
`η_E` and counit `ε_E` are `1_{U_A} ⊗ C_E` and `1_{U_A} ⊗ L_E` conjugated by the constraint cells of
`A ⊗ −`. -/
abbrev adjEvLeft : (𝟙 A ⊗ₘ d.ev) ⊣ (𝟙 A ⊗ₘ d.evDual) :=
  (tensorLeft A).mapAdjunction d.adjEv

/-- `adj^{A*}_C = G_{A*}(adj_C) : (U_{A*} ⊗ C) ⊣ (U_{A*} ⊗ C*)`, the dual pair `(C, C*)` carried by
`A* ⊗ −` (upper side); unit `η'_C`, counit `ε'_C`. -/
abbrev adjCoevLeft : (𝟙 d.dual ⊗ₘ d.coev) ⊣ (𝟙 d.dual ⊗ₘ d.coevDual) :=
  (tensorLeft d.dual).mapAdjunction d.adjCoev

/-- `adj^{A*}_E = F_{A*}(adj_E) : (E ⊗ U_{A*}) ⊣ (E* ⊗ U_{A*})`, the dual pair `(E, E*)` carried by
`− ⊗ A*` (upper side); unit `η'_E`, counit `ε'_E`. -/
abbrev adjEvRight : (d.ev ⊗ₘ 𝟙 d.dual) ⊣ (d.evDual ⊗ₘ 𝟙 d.dual) :=
  (tensorRight d.dual).mapAdjunction d.adjEv

/-- **Lower side** of `lem_triangle_dual_pair`: the dual pair `adj_T : T_A ⊣ T*_A`, the composite
(Lemma 2.11, `Adjunction.comp`, right-nested) of `adj_L = L^•_A ⊣ L_A`, `adj^A_C = (C ⊗ U_A) ⊣ (C* ⊗ U_A)`,
`adj_a = a ⊣ a^•`, `adj^A_E = (U_A ⊗ E) ⊣ (U_A ⊗ E*)` and `adj_R = R_A ⊣ R^•_A`, in this order. Its left
adjoint is definitionally `d.T = triangleOneCell d.coev d.ev`, the target of `△_A`; its unit is
`η_T = c_L⁻¹ ; L^•_A ◁ [η_C ; (C ⊗ U_A) ◁ [u_a ; a ◁ [η_E ; (U_A ⊗ E) ◁ u_R ▷ (U_A ⊗ E*)] ▷ a^•] ▷ (C* ⊗ U_A)] ▷ L_A`
and its counit `ε_T` contracts `L_A ⊙ L^•_A` by `u_L⁻¹`, then `(C* ⊗ U_A) ⊙ (C ⊗ U_A)` by `ε_C`, then
`a^• ⊙ a` by `c_a`, then `(U_A ⊗ E*) ⊙ (U_A ⊗ E)` by `ε_E`, then `R^•_A ⊙ R_A` by `c_R` (the module docstring).
So `T_A` is right dualizable with right dual `T*_A`; `def_triangle_star`'s `△*_A` and `(△*_A)⁻¹` are the
conjugates of `△_A⁻¹` and `△_A` under `Adjunction.id A` and this adjunction (`lem_triangle_star_conjugate`). -/
def triangleAdjunction : d.T ⊣ d.TStar :=
  (lunitInvAdj A).comp
    (d.adjCoevRight.comp ((assocAdj A d.dual A).comp (d.adjEvLeft.comp (runitAdj A))))

/-- **Upper side** of `lem_triangle_dual_pair`: the dual pair `adj'_T : T'_{A*} ⊣ T*'_{A*}`, the composite
(right-nested) of `adj'_R = R^•_{A*} ⊣ R_{A*}`, `adj^{A*}_C = (U_{A*} ⊗ C) ⊣ (U_{A*} ⊗ C*)`, `adj'_a = a^• ⊣ a`
at `(A*, A, A*)`, `adj^{A*}_E = (E ⊗ U_{A*}) ⊣ (E* ⊗ U_{A*})` and `adj'_L = L_{A*} ⊣ L^•_{A*}`, in this order:
the mirror image of `triangleAdjunction` (`L` and `R`, `− ⊗ A` and `A ⊗ −`, `a` and `a^•` exchanged). Its
left adjoint is definitionally `d.TDual = triangleOneCellDual d.coev d.ev`, the target of `△_{A*}`; its
unit is `η'_T = c'_R⁻¹ ; R^•_{A*} ◁ [η'_C ; (U_{A*} ⊗ C) ◁ [c'_a⁻¹ ; a^• ◁ [η'_E ; (E ⊗ U_{A*}) ◁ u'_L ▷ (E* ⊗ U_{A*})] ▷ a] ▷ (U_{A*} ⊗ C*)] ▷ R_{A*}`
and its counit `ε'_T` contracts `R_{A*} ⊙ R^•_{A*}` by `u'_R⁻¹`, then `ε'_C`, then `u'_a⁻¹`, then `ε'_E`,
then `c'_L`. `def_triangle_star`'s mirror 2-cells `△*_{A*}`, `(△*_{A*})⁻¹` are the conjugates of `△_{A*}⁻¹`
and `△_{A*}` under `Adjunction.id A*` and this adjunction. -/
def triangleAdjunctionDual : d.TDual ⊣ d.TStarDual :=
  (runitInvAdj d.dual).comp
    (d.adjCoevLeft.comp
      ((assocInvAdj d.dual A d.dual).comp (d.adjEvRight.comp (lunitAdj d.dual))))

/-- The unit `η_T`, first level: `c_L⁻¹`, then the unit of the composite of the other four dual pairs
inserted between `L^•_A` and `L_A` (`compUnit`). -/
@[simp]
theorem triangleAdjunction_unit :
    d.triangleAdjunction.unit =
      Adjunction.compUnit (lunitInvAdj A)
        (d.adjCoevRight.comp ((assocAdj A d.dual A).comp (d.adjEvLeft.comp (runitAdj A)))) :=
  rfl

/-- The counit `ε_T`, first level: the counit of the composite of the other four dual pairs on the
middle, then `u_L⁻¹` on `L_A ⊙ L^•_A` (`compCounit`). -/
@[simp]
theorem triangleAdjunction_counit :
    d.triangleAdjunction.counit =
      Adjunction.compCounit (lunitInvAdj A)
        (d.adjCoevRight.comp ((assocAdj A d.dual A).comp (d.adjEvLeft.comp (runitAdj A)))) :=
  rfl

/-- The unit `η'_T`, first level: `c'_R⁻¹`, then the unit of the composite of the other four dual pairs
inserted between `R^•_{A*}` and `R_{A*}`. -/
@[simp]
theorem triangleAdjunctionDual_unit :
    d.triangleAdjunctionDual.unit =
      Adjunction.compUnit (runitInvAdj d.dual)
        (d.adjCoevLeft.comp
          ((assocInvAdj d.dual A d.dual).comp (d.adjEvRight.comp (lunitAdj d.dual)))) :=
  rfl

/-- The counit `ε'_T`, first level: the counit of the composite of the other four dual pairs on the
middle, then `u'_R⁻¹` on `R_{A*} ⊙ R^•_{A*}`. -/
@[simp]
theorem triangleAdjunctionDual_counit :
    d.triangleAdjunctionDual.counit =
      Adjunction.compCounit (runitInvAdj d.dual)
        (d.adjCoevLeft.comp
          ((assocInvAdj d.dual A d.dual).comp (d.adjEvRight.comp (lunitAdj d.dual)))) :=
  rfl

/-- The unit `η_T` fully unwound, as the DAG node writes it:
`c_L⁻¹ ; L^•_A ◁ [η_C ; (C ⊗ U_A) ◁ [u_a ; a ◁ [η_E ; (U_A ⊗ E) ◁ u_R ▷ (U_A ⊗ E*)] ▷ a^•] ▷ (C* ⊗ U_A)] ▷ L_A`,
with `⊗≫` supplying the associators and unitors of `B` ("read with the associators and unitors of `B` that
the bracketing requires"). Equal to `compUnit` unwound four times up to coherence (`bicategory`): the
structural isomorphisms `⊗≫` inserts for the concrete composite 1-cells differ from Mathlib's generic
ones only by coherence, so this is not `rfl`. -/
theorem triangleAdjunction_unit_eq :
    d.triangleAdjunction.unit =
      (lunitInvAdj A).unit ⊗≫
        lunitInv A ◁ (d.adjCoevRight.unit ⊗≫
          (d.coev ⊗ₘ 𝟙 A) ◁ ((assocAdj A d.dual A).unit ⊗≫
            assoc A d.dual A ◁ (d.adjEvLeft.unit ⊗≫
              (𝟙 A ⊗ₘ d.ev) ◁ (runitAdj A).unit ▷ (𝟙 A ⊗ₘ d.evDual) ⊗≫
                𝟙 (((𝟙 A ⊗ₘ d.ev) ≫ runit A) ≫ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)))) ▷
              assocInv A d.dual A ⊗≫
              𝟙 ((assoc A d.dual A ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫
                ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ assocInv A d.dual A))) ▷ (d.coevDual ⊗ₘ 𝟙 A) ⊗≫
            𝟙 (((d.coev ⊗ₘ 𝟙 A) ≫ (assoc A d.dual A ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A))) ≫
              (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ assocInv A d.dual A) ≫ (d.coevDual ⊗ₘ 𝟙 A)))) ▷
          lunit A ⊗≫ 𝟙 (d.T ≫ d.TStar) := by
  simp only [Adjunction.comp_unit, Adjunction.compUnit, triangleAdjunction_unit]
  bicategory

/-- The counit `ε_T` fully unwound, as the DAG node writes it: on
`T*_A ⊙ T_A = R^•_A ⊙ (U_A ⊗ E*) ⊙ a^• ⊙ (C* ⊗ U_A) ⊙ L_A ⊙ L^•_A ⊙ (C ⊗ U_A) ⊙ a ⊙ (U_A ⊗ E) ⊙ R_A`,
contract `L_A ⊙ L^•_A` in the middle by `u_L⁻¹`, then `(C* ⊗ U_A) ⊙ (C ⊗ U_A)` by `ε_C`, then `a^• ⊙ a` by
`c_a`, then `(U_A ⊗ E*) ⊙ (U_A ⊗ E)` by `ε_E`, then `R^•_A ⊙ R_A` by `c_R` (`compCounit` unwound four
times, up to coherence). -/
theorem triangleAdjunction_counit_eq :
    d.triangleAdjunction.counit =
      𝟙 (d.TStar ≫ d.T) ⊗≫
        (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ assocInv A d.dual A) ≫ (d.coevDual ⊗ₘ 𝟙 A)) ◁
          (lunitInvAdj A).counit ▷
            ((d.coev ⊗ₘ 𝟙 A) ≫ (assoc A d.dual A ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A))) ⊗≫
        (𝟙 ((((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ assocInv A d.dual A) ≫ (d.coevDual ⊗ₘ 𝟙 A)) ≫
              ((d.coev ⊗ₘ 𝟙 A) ≫ (assoc A d.dual A ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ⊗≫
          ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ assocInv A d.dual A) ◁
            d.adjCoevRight.counit ▷ (assoc A d.dual A ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ⊗≫
          (𝟙 (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ assocInv A d.dual A) ≫
                (assoc A d.dual A ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A))) ⊗≫
            (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ◁
              (assocAdj A d.dual A).counit ▷ ((𝟙 A ⊗ₘ d.ev) ≫ runit A) ⊗≫
            (𝟙 ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ⊗≫
              runitInv A ◁ d.adjEvLeft.counit ▷ runit A ⊗≫ (runitAdj A).counit))) := by
  simp only [Adjunction.comp_counit, Adjunction.compCounit, triangleAdjunction_counit]
  bicategory

/-- The unit `η'_T` of the upper side fully unwound, the mirror of `triangleAdjunction_unit_eq`:
`c'_R⁻¹ ; R^•_{A*} ◁ [η'_C ; (U_{A*} ⊗ C) ◁ [c'_a⁻¹ ; a^• ◁ [η'_E ; (E ⊗ U_{A*}) ◁ u'_L ▷ (E* ⊗ U_{A*})] ▷ a] ▷ (U_{A*} ⊗ C*)] ▷ R_{A*}`. -/
theorem triangleAdjunctionDual_unit_eq :
    d.triangleAdjunctionDual.unit =
      (runitInvAdj d.dual).unit ⊗≫
        runitInv d.dual ◁ (d.adjCoevLeft.unit ⊗≫
          (𝟙 d.dual ⊗ₘ d.coev) ◁ ((assocInvAdj d.dual A d.dual).unit ⊗≫
            assocInv d.dual A d.dual ◁ (d.adjEvRight.unit ⊗≫
              (d.ev ⊗ₘ 𝟙 d.dual) ◁ (lunitAdj d.dual).unit ▷ (d.evDual ⊗ₘ 𝟙 d.dual) ⊗≫
                𝟙 (((d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ≫
                  (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)))) ▷ assoc d.dual A d.dual ⊗≫
              𝟙 ((assocInv d.dual A d.dual ≫ ((d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫
                ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) ≫ assoc d.dual A d.dual))) ▷
            (𝟙 d.dual ⊗ₘ d.coevDual) ⊗≫
            𝟙 (((𝟙 d.dual ⊗ₘ d.coev) ≫ (assocInv d.dual A d.dual ≫ ((d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫
              (((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) ≫ assoc d.dual A d.dual) ≫
                (𝟙 d.dual ⊗ₘ d.coevDual)))) ▷ runit d.dual ⊗≫ 𝟙 (d.TDual ≫ d.TStarDual) := by
  simp only [Adjunction.comp_unit, Adjunction.compUnit, triangleAdjunctionDual_unit]
  bicategory

/-- The counit `ε'_T` of the upper side fully unwound, the mirror of `triangleAdjunction_counit_eq`:
contract `R_{A*} ⊙ R^•_{A*}` by `u'_R⁻¹`, then `ε'_C`, then `a ⊙ a^•` by `u'_a⁻¹`, then `ε'_E`, then
`L^•_{A*} ⊙ L_{A*}` by `c'_L`. -/
theorem triangleAdjunctionDual_counit_eq :
    d.triangleAdjunctionDual.counit =
      𝟙 (d.TStarDual ≫ d.TDual) ⊗≫
        (((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) ≫ assoc d.dual A d.dual) ≫
            (𝟙 d.dual ⊗ₘ d.coevDual)) ◁
          (runitInvAdj d.dual).counit ▷
            ((𝟙 d.dual ⊗ₘ d.coev) ≫ (assocInv d.dual A d.dual ≫ ((d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ⊗≫
        (𝟙 ((((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) ≫ assoc d.dual A d.dual) ≫
                (𝟙 d.dual ⊗ₘ d.coevDual)) ≫
              ((𝟙 d.dual ⊗ₘ d.coev) ≫ (assocInv d.dual A d.dual ≫ ((d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ⊗≫
          ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) ≫ assoc d.dual A d.dual) ◁
            d.adjCoevLeft.counit ▷ (assocInv d.dual A d.dual ≫ ((d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗≫
          (𝟙 (((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) ≫ assoc d.dual A d.dual) ≫
                (assocInv d.dual A d.dual ≫ ((d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ⊗≫
            (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) ◁
              (assocInvAdj d.dual A d.dual).counit ▷ ((d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗≫
            (𝟙 ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) ≫ ((d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗≫
              lunitInv d.dual ◁ d.adjEvRight.counit ▷ lunit d.dual ⊗≫ (lunitAdj d.dual).counit))) := by
  simp only [Adjunction.comp_counit, Adjunction.compCounit, triangleAdjunctionDual_counit]
  bicategory

/-! ### The `P`/`Q` split (for `lem_dual_triangle_compare` and its mirror) -/

/-- `adj_P = (adj_L ∘ adj^A_C) ∘ adj_a : P ⊣ P*`, `P = L^•_A ⊙ (C ⊗ U_A) ⊙ a`, `P* = a^• ⊙ (C* ⊗ U_A) ⊙ L_A`
(the first three factors of `triangleAdjunction`), with evaluation `ε_P` = `u_L⁻¹` inside
`(C* ⊗ U_A) ⊙ − ⊙ (C ⊗ U_A)`, then `ε_C`, both inside `a^• ⊙ − ⊙ a`, then `c_a` (the "`P_C` with its
suppressed structure" of `lem_dual_triangle_compare`). -/
def adjP :
    ((lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A)) ≫ assoc A d.dual A) ⊣
      (assocInv A d.dual A ≫ ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) :=
  ((lunitInvAdj A).comp d.adjCoevRight).comp (assocAdj A d.dual A)

/-- `adj_Q = adj^A_E ∘ adj_R : Q ⊣ Q*`, `Q = (U_A ⊗ E) ⊙ R_A`, `Q* = R^•_A ⊙ (U_A ⊗ E*)` (the last two factors
of `triangleAdjunction`), with coevaluation `η_Q` = `η_E`, then `u_R` inside `(U_A ⊗ E) ⊙ − ⊙ (U_A ⊗ E*)`
(the "`C_E` with its suppressed structure" of `lem_dual_triangle_compare`). -/
def adjQ : ((𝟙 A ⊗ₘ d.ev) ≫ runit A) ⊣ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) :=
  d.adjEvLeft.comp (runitAdj A)

/-- `adj'_P = (adj'_R ∘ adj^{A*}_C) ∘ adj'_a`, the first three factors of `triangleAdjunctionDual`
(the mirror of `adjP`). -/
def adjPDual :
    ((runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)) ≫ assocInv d.dual A d.dual) ⊣
      (assoc d.dual A d.dual ≫ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) :=
  ((runitInvAdj d.dual).comp d.adjCoevLeft).comp (assocInvAdj d.dual A d.dual)

/-- `adj'_Q = adj^{A*}_E ∘ adj'_L`, the last two factors of `triangleAdjunctionDual` (the mirror of
`adjQ`). -/
def adjQDual :
    ((d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊣ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) :=
  d.adjEvRight.comp (lunitAdj d.dual)

/-- The associators of `B` rebracketing `P ⊙ Q`, the left adjoint of `adjP.comp adjQ`, to `T_A`. -/
abbrev splitLeftIso :
    ((lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A)) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A) ≅ d.T :=
  α_ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A)) (assoc A d.dual A) ((𝟙 A ⊗ₘ d.ev) ≫ runit A) ≪≫
    α_ (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A))

/-- The associators of `B` rebracketing `Q* ⊙ P*`, the right adjoint of `adjP.comp adjQ`, to `T*_A`. -/
abbrev splitRightIso :
    (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≅
      d.TStar :=
  (α_ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A) ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)).symm ≪≫
    (α_ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).symm

/-- The associators of `B` rebracketing the left adjoint of `adjPDual.comp adjQDual` to `T'_{A*}`. -/
abbrev splitLeftIsoDual :
    ((runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)) ≫ assocInv d.dual A d.dual) ≫
        ((d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ≅ d.TDual :=
  α_ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)) (assocInv d.dual A d.dual)
      ((d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ≪≫
    α_ (runitInv d.dual) (𝟙 d.dual ⊗ₘ d.coev)
      (assocInv d.dual A d.dual ≫ ((d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))

/-- The associators of `B` rebracketing the right adjoint of `adjPDual.comp adjQDual` to `T*'_{A*}`. -/
abbrev splitRightIsoDual :
    (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) ≫
        (assoc d.dual A d.dual ≫ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≅ d.TStarDual :=
  (α_ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) (assoc d.dual A d.dual)
      ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)).symm ≪≫
    (α_ ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) ≫ assoc d.dual A d.dual)
      (𝟙 d.dual ⊗ₘ d.coevDual) (runit d.dual)).symm

/-- `adj_P ∘ adj_Q` and the right-nested `adj_T` have the same unit up to the rebracketing associators:
both unwind to `c_L⁻¹, η_C, u_a, η_E, u_R`, each inside the previous. -/
theorem adjP_comp_adjQ_unit :
    (d.adjP.comp d.adjQ).unit ≫ d.splitLeftIso.hom ▷ _ ≫ d.T ◁ d.splitRightIso.hom =
      d.triangleAdjunction.unit := by
  simp only [adjP, adjQ, triangleAdjunction, Adjunction.comp_unit, Adjunction.compUnit,
    splitLeftIso, splitRightIso, Iso.trans_hom, Iso.symm_hom, OneDualizableData.T,
    triangleOneCell, TStar, triangleOneCellStar]
  bicategory

/-- `adj_P ∘ adj_Q` and the right-nested `adj_T` have the same counit up to the rebracketing
associators: both unwind to `u_L⁻¹, ε_C, c_a, ε_E, c_R`. -/
theorem adjP_comp_adjQ_counit :
    d.splitRightIso.inv ▷ d.T ≫ _ ◁ d.splitLeftIso.inv ≫ (d.adjP.comp d.adjQ).counit =
      d.triangleAdjunction.counit := by
  simp only [adjP, adjQ, triangleAdjunction, Adjunction.comp_counit, Adjunction.compCounit,
    splitLeftIso, splitRightIso, Iso.trans_inv, Iso.symm_inv, OneDualizableData.T,
    triangleOneCell, TStar, triangleOneCellStar]
  bicategory

/-- The mirror of `adjP_comp_adjQ_unit`. -/
theorem adjPDual_comp_adjQDual_unit :
    (d.adjPDual.comp d.adjQDual).unit ≫ d.splitLeftIsoDual.hom ▷ _ ≫ d.TDual ◁ d.splitRightIsoDual.hom =
      d.triangleAdjunctionDual.unit := by
  simp only [adjPDual, adjQDual, triangleAdjunctionDual, Adjunction.comp_unit, Adjunction.compUnit,
    splitLeftIsoDual, splitRightIsoDual, Iso.trans_hom, Iso.symm_hom, OneDualizableData.TDual,
    triangleOneCellDual, TStarDual, triangleOneCellStarDual]
  bicategory

/-- The mirror of `adjP_comp_adjQ_counit`. -/
theorem adjPDual_comp_adjQDual_counit :
    d.splitRightIsoDual.inv ▷ d.TDual ≫ _ ◁ d.splitLeftIsoDual.inv ≫
        (d.adjPDual.comp d.adjQDual).counit =
      d.triangleAdjunctionDual.counit := by
  simp only [adjPDual, adjQDual, triangleAdjunctionDual, Adjunction.comp_counit,
    Adjunction.compCounit, splitLeftIsoDual, splitRightIsoDual, Iso.trans_inv, Iso.symm_inv,
    OneDualizableData.TDual, triangleOneCellDual, TStarDual, triangleOneCellStarDual]
  bicategory

end TwoDualizableData

end Cattrace
