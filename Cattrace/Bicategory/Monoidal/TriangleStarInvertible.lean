import Cattrace.Bicategory.Monoidal.TriangleStar

/-!
# The triangle 2-cells `△*_A`, `△*_{A*}` are invertible, and the 1-dualizability data of `A*`

DAG node `lem_triangle_star_invertible`, stated **in place over `Cattrace.MonoidalBicategoryStruct`** (the maintainer's
ruling of 2026-11-13 17:15Z, the in-place rule of `dag/README.md` for a cast-free quasistrict node): one lemma for the
quasistrict and the fully weak reading alike, the former twin node `lem_triangle_star_invertible_weak` being merged
into this one. Let `A` be a 2-dualizable 0-cell of a monoidal bicategory — quasistrict (`Cattrace.MonoidalBicategory`,
node `def_2_dualizable`) or fully weak (`Cattrace.MonoidalBicategoryWeak`, node `def_2_dualizable_weak`), both of
which reach the data below through the shared 1-cell data `MonoidalBicategoryStruct B` — with chosen data
`d : Cattrace.TwoDualizableData A` (Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*,
Definitions 6.4 and 6.16; `literature/iterated_traces-src/iterated_traces.tex` lines 988-1003, 1194-1202), and let
`△*_A = d.triangleStar : U_A ⇒ T*_A`, `(△*_A)⁻¹ = d.triangleStarInv`, `△*_{A*} = d.triangleStarDual : U_{A*} ⇒ T*'_{A*}`,
`(△*_{A*})⁻¹ = d.triangleStarDualInv` be the four 2-cells of DAG node `def_triangle_star`
(`Cattrace.Bicategory.Monoidal.TriangleStar`; Figure `fig:dual_triangle_2`, PDF 6.23), with
`T*_A = d.TStar = L^•_A ⊙ (U_A ⊗ E*) ⊙ a^• ⊙ (C* ⊗ U_A) ⊙ R_A` and `T*'_{A*} = d.TStarDual`, every factor a genuine
1-cell of the structure (in the fully weak reading the adjoint inverses `L^•`, `a^•`, `R^•` and the units and counits
of the adjoint equivalences inside the composite dual pair are genuine cells, where the quasistrict class has casts;
the statements below never mention them). The node claims:

* (a) lower side: `△*_A ; (△*_A)⁻¹ = id_{U_A}` and `(△*_A)⁻¹ ; △*_A = id_{T*_A}`, so `△*_A` is invertible
  (the paper: "These are inverses. See Figure `fig:triangle_star_invertible`", lines 1218-1219, PDF 6.24,
  which draws the first composite and asserts the second);
* (b) upper side: the same for `△*_{A*}` (the mirror image, not in the paper);
* consequently `(A, E*, C*, △*_{A*}, △*_A)` is 1-dualizability data for `A*` with dual `A`
  (Definition 6.4 with `C' := E*`, `E' := C*`), the datum `lem_dual_shadow` and its weak form `lem_dual_shadow_weak`
  pass to the construction of the second shadow `⟨⟨−⟩⟩`.

## Where the claims are proved

Because `def_triangle_star` defines the four 2-cells as *conjugates* (Mathlib
`CategoryTheory.Bicategory.conjugateEquiv`) of `△_A⁻¹`, `△_A`, `△_{A*}⁻¹`, `△_{A*}` under the identity dual
pair and the dual pair `adj_T = d.triangleAdjunction : T_A ⊣ T*_A` (resp. `adj'_T`) of
`lem_triangle_dual_pair` (`Cattrace.Bicategory.Monoidal.TriangleAdjunction`), the two composites of (a)
and of (b) are each one application of `conjugateEquiv_comm` (DAG node `mathlib_conjugate_equiv_comm`),
with `△_A ; △_A⁻¹ = id` resp. `△_A⁻¹ ; △_A = id` as hypothesis — the node's steps 12, 14, 20, 22. These
theorems, and the `IsIso` instances and isomorphisms they give, are stated and proved next to the
definitions, in `Cattrace.Bicategory.Monoidal.TriangleStar`, over `MonoidalBicategoryStruct B` alone (no
normalization field, no cast module in its import closure `TriangleAdjunction`, `TensorWith`, `TwoDualizable`,
`Dualizable`, `Struct`, Mathlib), which is why the one statement serves both readings:

* `triangleStar_comp_triangleStarInv : △*_A ≫ (△*_A)⁻¹ = 𝟙 (𝟙 A)`,
  `triangleStarInv_comp_triangleStar : (△*_A)⁻¹ ≫ △*_A = 𝟙 T*_A` (claim (a)); `triangleStar_isIso`,
  `triangleStarInv_isIso`; `triangleStarIso : 𝟙 A ≅ d.TStar` with `hom = △*_A`, `inv = (△*_A)⁻¹`;
* `triangleStarDual_comp_triangleStarDualInv`, `triangleStarDualInv_comp_triangleStarDual` (claim (b));
  `triangleStarDual_isIso`, `triangleStarDualInv_isIso`; `triangleStarDualIso`;
* `starOneDualizableData : OneDualizableData d.dual`, the 1-dualizability data `(A, E*, C*, △*_{A*}, △*_A)`
  for `A*` (the node's last paragraph), with `starOneDualizableData_dual/_coev/_ev`.

The figure-by-figure proof of the node (steps 3-11: regions R1-R8 of Figure 6.24, the interchange law
`whisker_exchange`, the naturality of the unitors, the triangle identity of the composite dual pair
`adj_T` — itself the pasting of the triangle identities of `C ⊣ C*`, `E ⊣ E*` and of the adjoint
equivalences `L_A`, `a`, `R_A` — and `△_A ; △_A⁻¹ = id`; steps 13 and 16-23 for the other composite and
the upper side) is the proof of `conjugateEquiv_comm` written out for this instance; nothing of it is
repeated here.

## What this module states

Claims (a) and (b) as the node's own statements, `triangleStar_inverse` and `triangleStarDual_inverse` (each the
conjunction of the two identities of `TriangleStar`, so that neither restates a theorem of that module word for
word); the remaining claims of the node about `starOneDualizableData`: its two triangle 2-cells *are*
`△*_{A*}` and `△*_A`, each followed by the rebracketing isomorphism `bicategoricalIso` of `B`
(`starOneDualizableData_triangle`, `starOneDualizableData_triangleDual`, with their `hom` and `inv` forms), so
that both are invertible with inverses `(△*_{A*})⁻¹`, `(△*_A)⁻¹` composed with the inverse rebracketing;
and the identification of Mathlib's `inv` of the four 2-cells with the named inverses
(`inv_triangleStar`, `inv_triangleStarInv`, `inv_triangleStarDual`, `inv_triangleStarDualInv`) and of the
isomorphisms with `asIso` (`triangleStarIso_eq_asIso`, `triangleStarDualIso_eq_asIso`), so that a user
may write `inv d.triangleStar` or `asIso d.triangleStar` and rewrite to the composites of
`def_triangle_star`. Everything is proved, nothing is left open.

Stage-2 §4 check for the two readings: the statement binds `d : TwoDualizableData A` over `MonoidalBicategoryStruct B`,
the form that both `def_2_dualizable` (a quasistrict `B` gives the Struct through `MonoidalBicategory → … →
MonoidalBicategoryStruct`) and `def_2_dualizable_weak` (`TwoDualizableDataWeak A` is by definition
`TwoDualizableData A`) reach, so a consumer in either reading applies the theorems to its datum directly.

Conventions as in `TriangleStar`: composition is diagrammatic (`f ≫ g` = "`f` then `g`", the paper's
`f ⊙ g`); `T*_A = d.TStar`, `T*'_{A*} = d.TStarDual`; the module lives beside `TriangleStar` under
`Bicategory/Monoidal/` (the node's proposal says `Paper/`), since the definitions it is about live there. The
earlier file of this name (the quasistrict node's module of 2026-10-25, parked to `lean/Archive/` on 2026-11-13) is
superseded by this one, which contains it.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B] {A : B}
  (d : TwoDualizableData A)

section Inverse

/-- Claim (a) of the node, the lower side, as one statement: the triangle 2-cells `△*_A = d.triangleStar : U_A ⇒ T*_A`
and `(△*_A)⁻¹ = d.triangleStarInv` of `def_triangle_star` are mutually inverse, `△*_A ; (△*_A)⁻¹ = id_{U_A}` and
`(△*_A)⁻¹ ; △*_A = id_{T*_A}` (the paper, proof of Theorem 6.18, lines 1218-1219, Figure
`fig:triangle_star_invertible`, PDF 6.24). The two conjuncts are `TriangleStar`'s `triangleStar_comp_triangleStarInv`
and `triangleStarInv_comp_triangleStar`, each one application of `conjugateEquiv_comm` to `△_A ; △_A⁻¹ = id`,
`△_A⁻¹ ; △_A = id`; over `MonoidalBicategoryStruct B`, so for the quasistrict and the fully weak structure alike. -/
theorem triangleStar_inverse :
    d.triangleStar ≫ d.triangleStarInv = 𝟙 (𝟙 A) ∧ d.triangleStarInv ≫ d.triangleStar = 𝟙 d.TStar :=
  ⟨d.triangleStar_comp_triangleStarInv, d.triangleStarInv_comp_triangleStar⟩

/-- Claim (b) of the node, the upper side (the mirror image, not drawn in the paper): `△*_{A*} = d.triangleStarDual :
U_{A*} ⇒ T*'_{A*}` and `(△*_{A*})⁻¹ = d.triangleStarDualInv` are mutually inverse; the conjuncts are `TriangleStar`'s
`triangleStarDual_comp_triangleStarDualInv` and `triangleStarDualInv_comp_triangleStarDual`. -/
theorem triangleStarDual_inverse :
    d.triangleStarDual ≫ d.triangleStarDualInv = 𝟙 (𝟙 d.dual) ∧
      d.triangleStarDualInv ≫ d.triangleStarDual = 𝟙 d.TStarDual :=
  ⟨d.triangleStarDual_comp_triangleStarDualInv, d.triangleStarDualInv_comp_triangleStarDual⟩

end Inverse

section StarData

/-- The first triangle 2-cell of the 1-dualizability data `(A, E*, C*, △*_{A*}, △*_A)` for `A*` is
`△*_{A*}` followed by the rebracketing of `T*'_{A*}` into `triangleOneCell E* C*` (DAG node
`lem_triangle_star_invertible`, last paragraph: "its first triangle, on `U_{A*}`, is `△*_{A*}`"). -/
@[simp]
theorem starOneDualizableData_triangle :
    d.starOneDualizableData.triangle =
      d.triangleStarDualIso ≪≫ bicategoricalIso d.TStarDual (triangleOneCell d.evDual d.coevDual) :=
  rfl

/-- The second triangle 2-cell of the 1-dualizability data for `A*` is `△*_A` followed by the
rebracketing of `T*_A` into `triangleOneCellDual E* C*` ("its second, on `U_A`, is `△*_A`"). -/
@[simp]
theorem starOneDualizableData_triangleDual :
    d.starOneDualizableData.triangleDual =
      d.triangleStarIso ≪≫ bicategoricalIso d.TStar (triangleOneCellDual d.evDual d.coevDual) :=
  rfl

/-- The underlying 2-cell of the first triangle of the star data: `△*_{A*}` then the rebracketing. -/
theorem starOneDualizableData_triangle_hom :
    d.starOneDualizableData.triangle.hom =
      d.triangleStarDual ≫
        (bicategoricalIso d.TStarDual (triangleOneCell d.evDual d.coevDual)).hom :=
  rfl

/-- The underlying 2-cell of the second triangle of the star data: `△*_A` then the rebracketing. -/
theorem starOneDualizableData_triangleDual_hom :
    d.starOneDualizableData.triangleDual.hom =
      d.triangleStar ≫
        (bicategoricalIso d.TStar (triangleOneCellDual d.evDual d.coevDual)).hom :=
  rfl

/-- The inverse of the first triangle of the star data: the inverse rebracketing, then `(△*_{A*})⁻¹`. -/
theorem starOneDualizableData_triangle_inv :
    d.starOneDualizableData.triangle.inv =
      (bicategoricalIso d.TStarDual (triangleOneCell d.evDual d.coevDual)).inv ≫
        d.triangleStarDualInv :=
  rfl

/-- The inverse of the second triangle of the star data: the inverse rebracketing, then `(△*_A)⁻¹`. -/
theorem starOneDualizableData_triangleDual_inv :
    d.starOneDualizableData.triangleDual.inv =
      (bicategoricalIso d.TStar (triangleOneCellDual d.evDual d.coevDual)).inv ≫
        d.triangleStarInv :=
  rfl

end StarData

section Inverses

/-- Mathlib's inverse of `△*_A` (from `IsIso △*_A`) is the named `(△*_A)⁻¹` of `def_triangle_star`: the
first composite identity of DAG node `lem_triangle_star_invertible` (a), `△*_A ; (△*_A)⁻¹ = 𝟙`
(`triangleStar_comp_triangleStarInv`), read as an equation for `inv`. -/
@[simp]
theorem inv_triangleStar : inv d.triangleStar = d.triangleStarInv :=
  IsIso.inv_eq_of_hom_inv_id d.triangleStar_comp_triangleStarInv

/-- Mathlib's inverse of `(△*_A)⁻¹` is `△*_A`: the second composite identity of (a),
`(△*_A)⁻¹ ; △*_A = 𝟙` (`triangleStarInv_comp_triangleStar`). -/
@[simp]
theorem inv_triangleStarInv : inv d.triangleStarInv = d.triangleStar :=
  IsIso.inv_eq_of_hom_inv_id d.triangleStarInv_comp_triangleStar

/-- Mathlib's inverse of `△*_{A*}` is `(△*_{A*})⁻¹`: the first composite identity of (b),
`△*_{A*} ; (△*_{A*})⁻¹ = 𝟙` (`triangleStarDual_comp_triangleStarDualInv`). -/
@[simp]
theorem inv_triangleStarDual : inv d.triangleStarDual = d.triangleStarDualInv :=
  IsIso.inv_eq_of_hom_inv_id d.triangleStarDual_comp_triangleStarDualInv

/-- Mathlib's inverse of `(△*_{A*})⁻¹` is `△*_{A*}`: the second composite identity of (b),
`(△*_{A*})⁻¹ ; △*_{A*} = 𝟙` (`triangleStarDualInv_comp_triangleStarDual`). -/
@[simp]
theorem inv_triangleStarDualInv : inv d.triangleStarDualInv = d.triangleStarDual :=
  IsIso.inv_eq_of_hom_inv_id d.triangleStarDualInv_comp_triangleStarDual

/-- `△*_A` as an isomorphism is `asIso △*_A`: the isomorphism `U_A ≅ T*_A` of `def_triangle_star` has
`hom = △*_A` and `inv = (△*_A)⁻¹ = inv △*_A`. -/
theorem triangleStarIso_eq_asIso : d.triangleStarIso = asIso d.triangleStar :=
  Iso.ext rfl

/-- `△*_{A*}` as an isomorphism is `asIso △*_{A*}`. -/
theorem triangleStarDualIso_eq_asIso : d.triangleStarDualIso = asIso d.triangleStarDual :=
  Iso.ext rfl

end Inverses

end Cattrace.TwoDualizableData
