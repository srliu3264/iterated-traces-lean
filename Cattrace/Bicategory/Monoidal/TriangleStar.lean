import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The triangle 2-cells for the duals `C*`, `E*` of a 2-dualizable 0-cell

DAG node `def_triangle_star`. Let `A` be a 2-dualizable 0-cell of a monoidal bicategory with chosen data
`d : Cattrace.TwoDualizableData A` (Campbell–Ponto, Definitions 6.4 and 6.16; `A* = d.dual`,
`C = d.coev`, `E = d.ev`, `△_A = d.triangle : U_A ≅ T_A`, `△_{A*} = d.triangleDual : U_{A*} ≅ T'_{A*}`,
`C* = d.coevDual`, `E* = d.evDual`, `I_C, P_C = d.coevUnit, d.coevCounit`, `C_E, L_E = d.evUnit, d.evCounit`).
The paper's proof of Theorem 6.18 begins (`literature/iterated_traces-src/iterated_traces.tex` lines
1218-1219): "If `A` is a 2-dualizable 0-cell there are maps as in Figure `fig:dual_triangle_2`",
Figure 6.23 of the PDF (p. 25; sources `II-dual_triangle.tex`, the dashed arrow `△*` defined as the
composite `I_C`, `C_E`, `△⁻¹`, and `II-dual_triangle_1.tex`, the dashed arrow `(△*)⁻¹` defined as the
composite `△`, `P_C`, `L_E`): the 2-cells

* `△*_A : U_A ⇒ T*_A := R^•_A ⊙ (U_A ⊗ E*) ⊙ a^• ⊙ (C* ⊗ U_A) ⊙ L_A` and `(△*_A)⁻¹ : T*_A ⇒ U_A`
  (items (1), (2) of the node; `T*_A = d.TStar`), and their mirror images on `A*`, which the paper
  leaves implicit and the node writes out in (3), (4):
* `△*_{A*} : U_{A*} ⇒ T*'_{A*} := L^•_{A*} ⊙ (E* ⊗ U_{A*}) ⊙ a ⊙ (U_{A*} ⊗ C*) ⊙ R_{A*}` and
  `(△*_{A*})⁻¹` (`T*'_{A*} = d.TStarDual`).

## Definition by conjugation

As the node's `formalization_note` fixes (G2's recommendation, adopted), the four 2-cells are defined as
*conjugates* (Mathlib `CategoryTheory.Bicategory.conjugateEquiv`, DAG node
`mathlib_conjugate_equiv_comm`): with the dual pair `adj_T = d.triangleAdjunction : T_A ⊣ T*_A` of
`lem_triangle_dual_pair` (`Cattrace.Bicategory.Monoidal.TriangleAdjunction`; the composite of the five dual
pairs `L^•_A ⊣ L_A`, `C ⊗ U_A ⊣ C* ⊗ U_A`, `a ⊣ a^•`, `U_A ⊗ E ⊣ U_A ⊗ E*`, `R_A ⊣ R^•_A`, whose unit
`η_T` and counit `ε_T` are the composites of `c_L⁻¹, η_C, u_a, η_E, u_R` and `u_L⁻¹, ε_C, c_a, ε_E, c_R`,
`triangleAdjunction_unit_eq`, `triangleAdjunction_counit_eq`) and the identity dual pair
`U_A ⊣ U_A` (`Bicategory.Adjunction.id A`):

* `△*_A := conjugateEquiv (Adjunction.id A) adj_T △_A⁻¹`, the conjugate of `△_A⁻¹ : T_A ⇒ U_A`;
* `(△*_A)⁻¹ := conjugateEquiv adj_T (Adjunction.id A) △_A`, the conjugate of `△_A : U_A ⇒ T_A`;

and likewise on `A*` with `adj'_T = d.triangleAdjunctionDual : T'_{A*} ⊣ T*'_{A*}` and `△_{A*}`. By
`conjugateEquiv_apply'` and the unwinding lemmas of `TriangleAdjunction`, these are exactly the
seven-factor composites the node writes: `△*_A = η_T ; (△_A⁻¹ ▷ T*_A) ; l_{T*_A}` — the figure's
`I_C` (as `η_C`), `C_E` (as `η_E`) and `△⁻¹`, with the units `c_L⁻¹, u_a, u_R` of the adjoint equivalences
creating the suppressed unit 1-cells — and `(△*_A)⁻¹ = r⁻¹_{T*_A} ; (T*_A ◁ △_A) ; ε_T` — the figure's
`△`, `P_C` (as `ε_C`) and `L_E` (as `ε_E`), with `u_L⁻¹, c_a, c_R` destroying them (DAG node
`lem_triangle_star_conjugate`, a lemma about these definitions, stated separately). That the two
2-cells are mutually inverse is `conjugateEquiv_comm` (`triangleStar_comp_triangleStarInv`,
`triangleStarInv_comp_triangleStar` below; this is the content of DAG node
`lem_triangle_star_invertible`, Figure `fig:triangle_star_invertible`, PDF 6.24, whose diagram pastes
the triangle identities of `C ⊣ C*` and `E ⊣ E*` — in Mathlib the triangle identities of the composite
adjunction `adj_T`).

## Main declarations (namespace `Cattrace.TwoDualizableData`, for `d : TwoDualizableData A`)

* `d.triangleStar : 𝟙 A ⟶ d.TStar` (`△*_A`), `d.triangleStarInv : d.TStar ⟶ 𝟙 A` (`(△*_A)⁻¹`),
  `d.triangleStarIso : 𝟙 A ≅ d.TStar` (`conjugateIsoEquiv`, `hom = triangleStar`, `inv = triangleStarInv`),
  the theorems `triangleStar_comp_triangleStarInv`, `triangleStarInv_comp_triangleStar` and the
  instances `IsIso d.triangleStar`, `IsIso d.triangleStarInv`.
* `d.triangleStarDual : 𝟙 d.dual ⟶ d.TStarDual` (`△*_{A*}`), `d.triangleStarDualInv`,
  `d.triangleStarDualIso`, and the corresponding theorems and instances.
* `d.starOneDualizableData : OneDualizableData d.dual`: the 1-dualizability data `(A, E*, C*, △*_{A*}, △*_A)`
  for the 0-cell `A*` with dual `A` of the node's last paragraph (Definition 6.4 with `C' := E*`,
  `E' := C*`), the datum `lem_dual_shadow` passes to the shadow construction for `⟨⟨−⟩⟩`; its two triangle
  2-cells are `△*_{A*}` and `△*_A` followed by the rebracketing of `d.TStarDual`, `d.TStar` (left-bracketed,
  as `Adjunction.comp` produces) into the right-nested words `triangleOneCell E* C*`,
  `triangleOneCellDual E* C*` of `OneDualizableData`, by the associators of `B` (`bicategoricalIso`,
  `mathlib_bicategory_coherence`) — the one rebracketing the node's `formalization_note` foresees.

Conventions as in `Cattrace.Bicategory.Monoidal.TriangleAdjunction`: composition is diagrammatic
(`f ≫ g` = "`f` then `g`", the paper's `f ⊙ g`); `a^•, L^•, R^•` are `assocInv`, `lunitInv`, `runitInv`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B] {A : B}
  (d : TwoDualizableData A)

section Lower

/-- `△*_A : U_A ⇒ T*_A = R^•_A ⊙ (U_A ⊗ E*) ⊙ a^• ⊙ (C* ⊗ U_A) ⊙ L_A` (DAG node `def_triangle_star` (1);
Figure `fig:dual_triangle_2`, left half, `II-dual_triangle.tex`, the dashed arrow `△*`): the conjugate
of `△_A⁻¹ : T_A ⇒ U_A` under the dual pairs `U_A ⊣ U_A` and `adj_T = d.triangleAdjunction : T_A ⊣ T*_A`.
Unwound (`conjugateEquiv_apply'`, `triangleAdjunction_unit_eq`), it is the node's composite of seven
2-cells `c_L⁻¹ ; η_C ; u_a ; η_E ; u_R ; (△_A⁻¹ ▷ T*_A) ; l_{T*_A}` — the figure's `I_C` (the loop `C ⊙ C*`
placed below the strand `A`), `C_E` (on the pair of strands `C`'s `A*`, the strand `A`) and `△⁻¹` (on the
first five factors, the target of `△_A`), with the suppressed unit 1-cells created by the units of the
adjoint equivalences `L_A`, `a`, `R_A` (`lem_triangle_star_conjugate` (i)). -/
def triangleStar : 𝟙 A ⟶ d.TStar :=
  conjugateEquiv (Adjunction.id A) d.triangleAdjunction d.triangle.inv

/-- `(△*_A)⁻¹ : T*_A ⇒ U_A` (DAG node `def_triangle_star` (2); Figure `fig:dual_triangle_2`, right half,
`II-dual_triangle_1.tex`, the dashed arrow `(△*)⁻¹`): the conjugate of `△_A : U_A ⇒ T_A` under `adj_T`
and `U_A ⊣ U_A`. Unwound (`conjugateEquiv_apply'`, `triangleAdjunction_counit_eq`), it is the node's
composite `r⁻¹_{T*_A} ; (T*_A ◁ △_A) ; u_L⁻¹ ; ε_C ; c_a ; ε_E ; c_R` — the figure's `△` (on the strand `A`
leaving `E*`), `P_C` (on the adjacent pair `C* ⊙ C`) and `L_E`, with the unit 1-cells destroyed by the
counits (`lem_triangle_star_conjugate` (ii)). -/
def triangleStarInv : d.TStar ⟶ 𝟙 A :=
  conjugateEquiv d.triangleAdjunction (Adjunction.id A) d.triangle.hom

/-- `△*_A ; (△*_A)⁻¹ = 𝟙` (DAG node `lem_triangle_star_invertible`, first composite; Figure
`fig:triangle_star_invertible`, PDF 6.24): conjugation respects composition and identities
(`conjugateEquiv_comm`, `mathlib_conjugate_equiv_comm`), and `△_A ; △_A⁻¹ = 𝟙`. -/
theorem triangleStar_comp_triangleStarInv : d.triangleStar ≫ d.triangleStarInv = 𝟙 (𝟙 A) :=
  conjugateEquiv_comm _ _ d.triangle.hom_inv_id

/-- `(△*_A)⁻¹ ; △*_A = 𝟙` (DAG node `lem_triangle_star_invertible`, second composite, which the paper
asserts without drawing): `conjugateEquiv_comm` with `△_A⁻¹ ; △_A = 𝟙`. -/
theorem triangleStarInv_comp_triangleStar : d.triangleStarInv ≫ d.triangleStar = 𝟙 d.TStar :=
  conjugateEquiv_comm _ _ d.triangle.inv_hom_id

/-- `△*_A` as an invertible 2-cell `U_A ≅ T*_A`, with inverse `(△*_A)⁻¹`: the image of `△_A⁻¹ : T_A ≅ U_A`
under `conjugateIsoEquiv (Adjunction.id A) adj_T`. -/
def triangleStarIso : 𝟙 A ≅ d.TStar :=
  conjugateIsoEquiv (Adjunction.id A) d.triangleAdjunction d.triangle.symm

@[simp] theorem triangleStarIso_hom : d.triangleStarIso.hom = d.triangleStar := rfl

@[simp] theorem triangleStarIso_inv : d.triangleStarIso.inv = d.triangleStarInv := rfl

instance triangleStar_isIso : IsIso d.triangleStar :=
  ⟨⟨d.triangleStarInv, d.triangleStar_comp_triangleStarInv, d.triangleStarInv_comp_triangleStar⟩⟩

instance triangleStarInv_isIso : IsIso d.triangleStarInv :=
  ⟨⟨d.triangleStar, d.triangleStarInv_comp_triangleStar, d.triangleStar_comp_triangleStarInv⟩⟩

end Lower

section Upper

/-- `△*_{A*} : U_{A*} ⇒ T*'_{A*} = L^•_{A*} ⊙ (E* ⊗ U_{A*}) ⊙ a ⊙ (U_{A*} ⊗ C*) ⊙ R_{A*}` (DAG node
`def_triangle_star` (3), the mirror image of (1), which the paper leaves implicit): the conjugate of
`△_{A*}⁻¹ : T'_{A*} ⇒ U_{A*}` under `U_{A*} ⊣ U_{A*}` and `adj'_T = d.triangleAdjunctionDual :
T'_{A*} ⊣ T*'_{A*}`. Unwound (`triangleAdjunctionDual_unit_eq`), it is the node's composite
`c'_R⁻¹ ; η'_C ; c'_a⁻¹ ; η'_E ; u'_L ; (△_{A*}⁻¹ ▷ T*'_{A*}) ; l_{T*'_{A*}}` — `I_C` (the loop `C ⊙ C*` placed
above the strand `A*`), `C_E` (on the pair the strand `A*`, `C`'s `A`) and `△_{A*}⁻¹`
(`lem_triangle_star_conjugate` (i')). -/
def triangleStarDual : 𝟙 d.dual ⟶ d.TStarDual :=
  conjugateEquiv (Adjunction.id d.dual) d.triangleAdjunctionDual d.triangleDual.inv

/-- `(△*_{A*})⁻¹ : T*'_{A*} ⇒ U_{A*}` (DAG node `def_triangle_star` (4)): the conjugate of
`△_{A*} : U_{A*} ⇒ T'_{A*}` under `adj'_T` and `U_{A*} ⊣ U_{A*}`. Unwound
(`triangleAdjunctionDual_counit_eq`), it is `r⁻¹ ; (T*'_{A*} ◁ △_{A*}) ; u'_R⁻¹ ; ε'_C ; u'_a⁻¹ ; ε'_E ; c'_L`
(`lem_triangle_star_conjugate` (ii')). -/
def triangleStarDualInv : d.TStarDual ⟶ 𝟙 d.dual :=
  conjugateEquiv d.triangleAdjunctionDual (Adjunction.id d.dual) d.triangleDual.hom

/-- `△*_{A*} ; (△*_{A*})⁻¹ = 𝟙` (the mirror of `lem_triangle_star_invertible`): `conjugateEquiv_comm`. -/
theorem triangleStarDual_comp_triangleStarDualInv :
    d.triangleStarDual ≫ d.triangleStarDualInv = 𝟙 (𝟙 d.dual) :=
  conjugateEquiv_comm _ _ d.triangleDual.hom_inv_id

/-- `(△*_{A*})⁻¹ ; △*_{A*} = 𝟙`: `conjugateEquiv_comm`. -/
theorem triangleStarDualInv_comp_triangleStarDual :
    d.triangleStarDualInv ≫ d.triangleStarDual = 𝟙 d.TStarDual :=
  conjugateEquiv_comm _ _ d.triangleDual.inv_hom_id

/-- `△*_{A*}` as an invertible 2-cell `U_{A*} ≅ T*'_{A*}`, with inverse `(△*_{A*})⁻¹`. -/
def triangleStarDualIso : 𝟙 d.dual ≅ d.TStarDual :=
  conjugateIsoEquiv (Adjunction.id d.dual) d.triangleAdjunctionDual d.triangleDual.symm

@[simp] theorem triangleStarDualIso_hom : d.triangleStarDualIso.hom = d.triangleStarDual := rfl

@[simp] theorem triangleStarDualIso_inv : d.triangleStarDualIso.inv = d.triangleStarDualInv := rfl

instance triangleStarDual_isIso : IsIso d.triangleStarDual :=
  ⟨⟨d.triangleStarDualInv, d.triangleStarDual_comp_triangleStarDualInv,
    d.triangleStarDualInv_comp_triangleStarDual⟩⟩

instance triangleStarDualInv_isIso : IsIso d.triangleStarDualInv :=
  ⟨⟨d.triangleStarDual, d.triangleStarDualInv_comp_triangleStarDual,
    d.triangleStarDual_comp_triangleStarDualInv⟩⟩

end Upper

section StarData

/-- The 1-dualizability data `(A, E*, C*, △*_{A*}, △*_A)` for the 0-cell `A*` with dual `A` (DAG node
`def_triangle_star`, last paragraph; Definition 6.4 with `C' := E* ∈ B(I, A* ⊗ A)` and
`E' := C* ∈ B(A ⊗ A*, I)`): its first triangle 2-cell, on `U_{A*}`, is `△*_{A*}` and its second, on
`U_A`, is `△*_A`, each followed by the rebracketing of the left-bracketed `d.TStarDual`, `d.TStar` into the
right-nested words `triangleOneCell E* C*`, `triangleOneCellDual E* C*` of `OneDualizableData` by the
associators of `B` (`bicategoricalIso`; `mathlib_bicategory_coherence`). This is the datum that
`lem_dual_shadow` passes to the shadow construction for `⟨⟨−⟩⟩` (the functors, `γ` and `θ'` use `△*_A`;
the unit axiom of `lem_shadow_either_side` uses `△*_{A*}`). -/
def starOneDualizableData : OneDualizableData d.dual where
  dual := A
  coev := d.evDual
  ev := d.coevDual
  triangle := d.triangleStarDualIso ≪≫
    bicategoricalIso d.TStarDual (triangleOneCell d.evDual d.coevDual)
  triangleDual := d.triangleStarIso ≪≫
    bicategoricalIso d.TStar (triangleOneCellDual d.evDual d.coevDual)

@[simp] theorem starOneDualizableData_dual : d.starOneDualizableData.dual = A := rfl

@[simp] theorem starOneDualizableData_coev : d.starOneDualizableData.coev = d.evDual := rfl

@[simp] theorem starOneDualizableData_ev : d.starOneDualizableData.ev = d.coevDual := rfl

end StarData

end Cattrace.TwoDualizableData
