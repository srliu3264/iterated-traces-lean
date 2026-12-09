import Cattrace.DoubleCategory.Companion
import Cattrace.DoubleCategory.Monoidal
import Cattrace.DoubleCategory.CompanionUnit
import Cattrace.DoubleCategory.CompanionComp
import Cattrace.DoubleCategory.CompanionTensor
import Cattrace.DoubleCategory.Theta
import Cattrace.DoubleCategory.HorizontalMap
import Cattrace.DoubleCategory.ThetaTensor
import Cattrace.DoubleCategory.ThetaFunctorConstraints

/-!
# The tensorator and the unit constraint of `⊗_H` on `H(D)` are θ's

DAG node `lem_theta_tensorator` (the first step Shulman omits in the proof of Theorem 5.1: he strictifies
`D`, `smbicat.tex` lines 512-523, and does not name `x` or `u` at line 1732, "every 2-cell in these diagrams is
a θ isomorphism"). Let `D` be a monoidal double category on `D₀` (`Cattrace.MonoidalDoubleCategory`, node
`def_monoidal_double_category`). The tensor pseudofunctor of Shulman's Theorem 5.1 (i) on the horizontal
bicategory `H(D)` is `⊗_H := H(⊗) ∘ ofProd : H(D) × H(D) → H(D)`, Theorem 4.1's pseudofunctor `Horizontal.map`
(node `shulman_symmetric_4_1`) of the tensor double functor `MonoidalDoubleCategory.tensorFunctor D₀` (`F_⊙ = x`,
`F_U = u`; node `lem_monoidal_double_category_pseudomonoid` (a)), precomposed with the strict identification
`Horizontal.ofProd : H(D) × H(D) → H(D × D)` (node `def_double_category_prod` (P1)); in
`Cattrace.DoubleCategory.ShulmanSymmetric` it is the `abbrev tensorH D₀`, and the registered weak class's
`tensorFun (Horizontal D₀)` unfolds to it. Its composition constraint `tensorH.mapComp` is the tensorator `χ` of
the weak monoidal bicategory `H(D)` (G1's class owner, 2026-11-13: the class `Cattrace.MonoidalBicategoryStruct`
has no tensorator field; the tensorator of the class **is** `(tensorFun B).mapComp (f ×ₘ g) (f' ×ₘ g')`), and its
unit constraint `tensorH.mapId` is the unit constraint `ι`. This module is stated on the spelled-out
pseudofunctor `(ofProd D₀ D₀).toPseudofunctor.comp (Horizontal.map (tensorFunctor D₀))`, which is `tensorH D₀`
by `abbrev`, so that it does not import `ShulmanSymmetric` (which imports it, `stages/2-statements.md` §3.7),
and it needs neither fibrancy nor the symmetry of `D`: it holds for arbitrary companions.

## Statements

For companions `c = f̂` of `f : A ⟶ A'`, `c' = f̂'` of `f' : A' ⟶ A''`, `d = ĝ` of `g : B ⟶ B'`, `d' = ĝ'` of
`g' : B' ⟶ B''` (`Companion`, node `def_companion`):

1. `Companion.theta_tensorator`: the tensorator component `χ = tensorH.mapComp (f̂ ×ₘ ĝ) (f̂' ×ₘ ĝ')`, a 2-cell
   `(f̂ ⊙ f̂') ⊗ (ĝ ⊙ ĝ') → (f̂ ⊗ ĝ) ⊙ (f̂' ⊗ ĝ')` of `H(D)` (Mathlib's direction, `F.map (f ≫ g) ≅ F.map f ≫
   F.map g`), is the canonical isomorphism `θ` of Shulman's Lemma 3.8 (`Companion.thetaHom`, node
   `shulman_symmetric_3_8`) from the companion structure **"tensor of composites"** `(c.comp c').tensor
   (d.comp d')` on `(f̂ ⊙ f̂') ⊗ (ĝ ⊙ ĝ')` (Lemma 3.17 applied to the composite structures of Lemma 3.13,
   `Companion.tensor`, `Companion.comp`; a companion of `(f ≫ f') ⊗ₘ (g ≫ g')`) to the structure **"composite of
   tensors"** `(c.tensor d).comp (c'.tensor d')` on `(f̂ ⊗ ĝ) ⊙ (f̂' ⊗ ĝ')` (3.13 applied to the tensor structures
   of 3.17; a companion of `(f ⊗ₘ g) ≫ (f' ⊗ₘ g')`). The two are companions of the same vertical morphism by
   the functoriality of `⊗` in `D₀` (Mathlib's `MonoidalCategory.tensorHom_comp_tensorHom`), and the source is
   transported along it by `Companion.cast` — the cast on the source, the convention of every landed
   θ-statement (`ThetaFunctorConstraints.theta_mapComp`, `HatCellKit.eqToHom_hat_app`, the modifications of
   `ShulmanSymmetric`). `theta_tensorator_iso` is the same equation for the isomorphisms (`GlobularIso.toIso`
   of `Companion.theta` against `tensorH.mapComp` itself).
2. `Companion.theta_unitConstraint`: the unit constraint `ι = tensorH.mapId (A, B)`, a 2-cell `U_A ⊗ U_B →
   U_{A ⊗ B}`, is `θ` from the tensor structure `(Companion.unit A).tensor (Companion.unit B)` of Lemma 3.17
   applied to two copies of Lemma 3.12's unit structure (`Companion.unit`, node `shulman_symmetric_3_12`; a
   companion of `𝟙 A ⊗ₘ 𝟙 B`), transported along `𝟙 A ⊗ₘ 𝟙 B = 𝟙 (A ⊗ B)` (`MonoidalCategory.id_tensorHom_id`),
   to Lemma 3.12's structure `Companion.unit (A ⊗ B)` on `U_{A ⊗ B}`. `theta_unitConstraint_iso` likewise.
3. The model property (`Horizontal.map_tensorFunctor_ofProd_mapComp_hom`, `…_mapId_hom`): for arbitrary
   1-cells, `χ = x⁻¹` and `ι = u⁻¹` literally (`MonoidalDoubleCategory.interchange`, `unitInterchange`, inverted),
   once the identity constraints of `ofProd` are removed (`mapG_idSq`, `id_gcomp`). This is the named `sorry`
   `tensorH_mapComp_hom` of `ShulmanSymmetric` (LEAN SHAPE), which a proof-only re-landing closes by
   `map_tensorFunctor_ofProd_mapComp_hom f f' g g'` (the class's `tensorFun (Horizontal D₀)` is `tensorH D₀` by
   the seven reducible layers).

The node's last sentence — every cell of Stay's axioms of the form `A ⊗ Γ` or `Γ ⊗ D` with `Γ` a θ, conjugated
by tensorators (the conventions of `def_monoidal_bicategory_weak`: `tensorLeftComp`, `tensorIdLeft`,
`tensorLeftIso₃₂`, … of `Cattrace.Bicategory.Monoidal.Struct`), is a θ between the syntactic companion
structures of its source and target — is assembled by the users from (1) and (2) here together with the two
clauses of Lemma 3.19 (`ThetaTensor.theta_unitTensor`, `theta_tensorUnit`: `1_{U_A} ⊗ θ_{ĝ,ĝ'} = θ_{U_A ⊗ ĝ, U_A ⊗ ĝ'}`
and `θ_{f̂,f̂'} ⊗ 1_{U_D} = θ_{f̂ ⊗ U_D, f̂' ⊗ U_D}`, node `shulman_symmetric_3_19`, which in `H(D)` are
`tensorH.map₂ (1 ×ₘ θ)` and `tensorH.map₂ (θ ×ₘ 1)` on the nose), the unitors as θ's (`ThetaUnit.theta_unit_left`,
`theta_unit_right`) and Lemma 3.11 (`Theta.thetaHom_trans`: composites of θ's are θ's); it is not a declaration
of this module because its shapes are those of the class's helpers, one per axiom.

## Proofs

Both clauses are Shulman's Lemma 3.18 pattern (`F(θ) = θ` for a double functor, here the constraints of `F`)
at `F = ⊗`: node `lem_theta_double_functor_constraints` (`Cattrace.DoubleCategory.ThetaFunctorConstraints`)
proves for every double functor `F` and companions `c`, `d` that `F_⊙ : F f̂ ⊙ F ĝ → F (f̂ ⊙ ĝ)` is
`θ_{((c.map F).comp (d.map F)).cast, (c.comp d).map F}` (`theta_mapComp`) and `F_U : U_{F A} → F (U_A)` is
`θ_{(Companion.unit (F A)).cast, (Companion.unit A).map F}` (`theta_mapUnit`), both by the uniqueness clause of
Lemma 3.8 (the node's steps 1-6: the naturality of `x` and `u` in squares and the axioms (4b), (4c) of
`def_monoidal_double_category` are the double-functor axioms of `tensorFunctor`, `interchange_naturality`,
`interchange_leftUnitor`, …, and (C1) of the composite structure closes (3.9)). Apply them to
`F = tensorFunctor D₀` and the pair companions `(f̂, ĝ) = Companion.prod c d`, `(f̂', ĝ') = Companion.prod c' d'`
of `(f, g)`, `(f', g')` in `D × D` (`ProdCompanion`, Shulman line 991). Then, **definitionally**:
`(c.prod d).map ⊗ = c.tensor d` (`CompanionTensor.tensor_eq_map`, Shulman's own proof of 3.17), the composite in
`D × D` of two pair companions is the pair of the composites (`Companion.comp`, `compEps`, `compEta` are
componentwise in `D × D`, whose `vcomp`, `hcompSq`, unitors are pairs: `Prod.lean`), so `((c.prod d).comp
(c'.prod d')).map ⊗ = (c.comp c').tensor (d.comp d')`; and `Companion.unit (A, B) = (Companion.unit A).prod
(Companion.unit B)`, so `(Companion.unit (A, B)).map ⊗ = (Companion.unit A).tensor (Companion.unit B)`; and
`⊗.mapHcomp (f̂, ĝ) (f̂', ĝ') = x`, `⊗.mapUnit (A, B) = u` (`tensorFunctor_mapHcomp`, `tensorFunctor_mapUnit`).
So `theta_mapComp` at `⊗` reads `θ_{CT.cast, TC} = x` with `CT` the composite of tensors and `TC` the tensor of
composites, i.e. `θ_{TC, CT.cast} = x⁻¹` (the inverse of `Companion.theta` is `thetaHom` the other way round, by
definition). Mathlib's constraint is `x⁻¹` with the identity constraint of `ofProd` in front
(`map_tensorFunctor_ofProd_mapComp_hom`), and the cast moves to the source by `thetaHom_cast_left`
(`θ_{c.cast h, c'} = θ_{c, c'.cast h.symm}`: after `subst`, both are Lemma 3.8's formula with one identity square
inserted, `vcomp_id`). The unit clause is the same with `theta_mapUnit`.

Mathlib (v4.35.0) has no double categories, companions or θ's (the searches recorded in the node); nothing here
is in Mathlib. Conventions as in `Basic`, `Companion`, `Theta`, `CompanionTensor`, `HorizontalMap`: `M ⊗ₕ N` the
tensor of horizontal 1-cells, `f ⊗ₘ g` and `A ⊗ B` the monoidal structure of `D₀` (`open scoped
MonoidalCategory`), `f ×ₘ g` the pair morphism of Mathlib's product category (`open scoped CategoryTheory.Prod`,
`Prod.mkHom`), a 1-cell `f̂ : A ⇸ A'` of `D` written as a 1-cell `⟨A⟩ ⟶ ⟨A'⟩` of `H(D)` by a type ascription,
`vcomp α β hf hg` "`α` then `β`", `gcomp` the vertical composite of globular squares.
-/

universe w v' v u

open CategoryTheory
open scoped MonoidalCategory
open scoped CategoryTheory.Prod

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct MonoidalDoubleCategory

namespace Companion

/-! ### Moving a cast across `θ` -/

section Cast

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀]


/-- `θ` with the transport on the source is `θ` with the inverse transport on the target:
`θ_{c.cast h, c'} = θ_{c, c'.cast h.symm}` for `h : f = f'`, `c` a companion of `f`, `c'` one of `f'`. After
`subst`, both sides are Lemma 3.8's formula `l⁻¹` then `(η' ⊙ₘ ε)` then `r` with one identity square inserted by
`Companion.cast` (`ε` then `1` on the left, `η'` then `1` on the right), removed by `vcomp_id`. The companion of
`HatCellKit.thetaHom_cast_cast` (both structures cast along one equation) for one structure cast along it and
the other along its inverse; it turns a θ-statement with the cast on the target, such as
`ThetaFunctorConstraints.theta_mapComp` read backwards, into one with the cast on the source. -/
theorem thetaHom_cast_left {A B : D₀} {f f' : A ⟶ B} (h : f = f') (c : Companion f)
    (c' : Companion f') :
    thetaHom (c.cast h) c' = thetaHom c (c'.cast h.symm) := by
  subst h
  show gcomp (gcomp (leftUnitor c.hat).inv
      (hcompSq c'.η (vcomp c.ε (idSq (DoubleCategoryStruct.unit B)) _ _))) (rightUnitor c'.hat).hom =
    gcomp (gcomp (leftUnitor c.hat).inv
      (hcompSq (vcomp c'.η (idSq c'.hat) _ _) c.ε)) (rightUnitor c'.hat).hom
  rw [DoubleCategory.vcomp_id, DoubleCategory.vcomp_id]

end Cast

end Companion

variable {D₀ : Type u} [Category.{v} D₀] [MonoidalCategory D₀] [DoubleCategory.{w, v'} D₀]
  [MonoidalDoubleCategory.{w, v'} D₀]

namespace Horizontal

/-! ### The model property: the constraints of `H(⊗) ∘ ofProd` are `x⁻¹` and `u⁻¹` -/

/-- **The tensorator of `H(D)` is `x⁻¹`.** For 1-cells `f : X ⟶ X'`, `f' : X' ⟶ X''`, `g : Y ⟶ Y'`,
`g' : Y' ⟶ Y''` of `H(D)`, the composition constraint of `⊗_H = H(⊗) ∘ ofProd` at `(f ×ₘ g)`, `(f' ×ₘ g')`, a 2-cell
`(f ⊙ f') ⊗ (g ⊙ g') → (f ⊗ g) ⊙ (f' ⊗ g')`, is the inverse of the interchange isomorphism `x` of
`def_monoidal_double_category` (4) (`MonoidalDoubleCategory.interchange f g f' g' : (f ⊗ g) ⊙ (f' ⊗ g') ≅
(f ⊙ f') ⊗ (g ⊙ g')`). By the formula of Mathlib's `Pseudofunctor.comp` the constraint is
`H(⊗).map₂Iso (ofProd.mapComp _ _) ≪≫ H(⊗).mapComp _ _`, `ofProd` has identity constraints, `H(⊗).map₂ (𝟙 _) = ⊗(1) =
1` (`mapG_idSq`) and `H(⊗).mapComp = ⊗_⊙⁻¹ = x⁻¹` (`Horizontal.map_mapComp_hom`, `tensorFunctor_mapHcomp`). This is
the statement `tensorH_mapComp_hom` of `Cattrace.DoubleCategory.ShulmanSymmetric` (LEAN SHAPE), whose
`tensorFun (Horizontal D₀)` is this pseudofunctor by unfolding; its proof-only re-landing is `exact
map_tensorFunctor_ofProd_mapComp_hom f f' g g'`. -/
theorem map_tensorFunctor_ofProd_mapComp_hom {X X' X'' Y Y' Y'' : Horizontal D₀} (f : X ⟶ X')
    (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    (((ofProd D₀ D₀).toPseudofunctor.comp (map (tensorFunctor D₀))).mapComp (f ×ₘ g) (f' ×ₘ g')).hom =
      (interchange f g f' g').inv := by
  show gcomp ((tensorFunctor D₀).mapG (idSq ((ofProd D₀ D₀).map ((f ×ₘ g) ≫ (f' ×ₘ g')))))
    (interchange f g f' g').inv = _
  rw [DoubleFunctor.mapG_idSq]
  exact id_gcomp _

/-- **The unit constraint of `H(D)` is `u⁻¹`.** For 0-cells `X`, `Y` of `H(D)`, the unit constraint of
`⊗_H = H(⊗) ∘ ofProd` at `(X, Y)`, a 2-cell `U_X ⊗ U_Y → U_{X ⊗ Y}`, is the inverse of the unit interchange
isomorphism `u` of `def_monoidal_double_category` (4) (`MonoidalDoubleCategory.unitInterchange X Y : U_{X ⊗ Y} ≅
U_X ⊗ U_Y`): `H(⊗).map₂Iso (ofProd.mapId _) ≪≫ H(⊗).mapId _` with `ofProd.mapId = 𝟙`, `⊗(1) = 1` and
`H(⊗).mapId = ⊗_U⁻¹ = u⁻¹` (`Horizontal.map_mapId_hom`, `tensorFunctor_mapUnit`). -/
theorem map_tensorFunctor_ofProd_mapId_hom (X Y : Horizontal D₀) :
    (((ofProd D₀ D₀).toPseudofunctor.comp (map (tensorFunctor D₀))).mapId (X, Y)).hom =
      (unitInterchange X.as Y.as).inv := by
  show gcomp ((tensorFunctor D₀).mapG (idSq ((ofProd D₀ D₀).map (𝟙 (X, Y)))))
    (unitInterchange X.as Y.as).inv = _
  rw [DoubleFunctor.mapG_idSq]
  exact id_gcomp _

end Horizontal

namespace Companion

/-! ### The tensorator and the unit constraint are θ's -/

variable {A A' A'' B B' B'' : D₀} {f : A ⟶ A'} {f' : A' ⟶ A''} {g : B ⟶ B'} {g' : B' ⟶ B''}

/-- **The tensorator is a θ** (node `lem_theta_tensorator`, first clause; the first step Shulman omits in the
proof of Theorem 5.1). For companions `c = f̂` of `f : A ⟶ A'`, `c' = f̂'` of `f' : A' ⟶ A''`, `d = ĝ` of `g : B ⟶ B'`,
`d' = ĝ'` of `g' : B' ⟶ B''`, the tensorator `χ = tensorH.mapComp (f̂ ×ₘ ĝ) (f̂' ×ₘ ĝ') : (f̂ ⊙ f̂') ⊗ (ĝ ⊙ ĝ') →
(f̂ ⊗ ĝ) ⊙ (f̂' ⊗ ĝ')` of the tensor pseudofunctor `⊗_H = H(⊗) ∘ ofProd` of `H(D)` (Theorem 5.1 (i), the class's
tensorator; `x⁻¹` by `Horizontal.map_tensorFunctor_ofProd_mapComp_hom`) is Lemma 3.8's canonical isomorphism
`θ` from the companion structure "tensor of composites" `(f̂ ⊙ f̂') ⊗ (ĝ ⊙ ĝ')` (Lemma 3.17 of two Lemma 3.13
structures, `(c.comp c').tensor (d.comp d')`, a companion of `(f ≫ f') ⊗ₘ (g ≫ g')`, transported along
`(f ≫ f') ⊗ₘ (g ≫ g') = (f ⊗ₘ g) ≫ (f' ⊗ₘ g')`, Mathlib's `tensorHom_comp_tensorHom`) to the structure
"composite of tensors" `(f̂ ⊗ ĝ) ⊙ (f̂' ⊗ ĝ')` (3.13 of two 3.17 structures, `(c.tensor d).comp (c'.tensor d')`).

**Proof** (the node's steps 1-5, through node `lem_theta_double_functor_constraints`). `theta_mapComp` for the
double functor `⊗ : D × D → D` and the pair companions `(f̂, ĝ)`, `(f̂', ĝ')` of `(f, g)`, `(f', g')` says that
`⊗_⊙ = x : (f̂ ⊗ ĝ) ⊙ (f̂' ⊗ ĝ') → (f̂ ⊙ f̂') ⊗ (ĝ ⊙ ĝ')` is `θ` from the cast of the composite of the transports to the
transport of the composite, which are by definition the composite of the tensor structures and the tensor of
the composite structures (`tensor_eq_map`; the composite of pair companions in `D × D` is the pair of the
composites, componentwise). The inverse of Lemma 3.8's isomorphism is `θ` the other way round, so `x⁻¹ = θ_{TC,
CT.cast}`, and `thetaHom_cast_left` puts the cast on the source. -/
theorem theta_tensorator (c : Companion f) (c' : Companion f') (d : Companion g) (d' : Companion g') :
    thetaHom (((c.comp c').tensor (d.comp d')).cast
        (MonoidalCategory.tensorHom_comp_tensorHom f g f' g').symm)
      ((c.tensor d).comp (c'.tensor d')) =
    (((Horizontal.ofProd D₀ D₀).toPseudofunctor.comp (Horizontal.map (tensorFunctor D₀))).mapComp
      ((c.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨A'⟩) ×ₘ (d.hat : (⟨B⟩ : Horizontal D₀) ⟶ ⟨B'⟩))
      ((c'.hat : (⟨A'⟩ : Horizontal D₀) ⟶ ⟨A''⟩) ×ₘ (d'.hat : (⟨B'⟩ : Horizontal D₀) ⟶ ⟨B''⟩))).hom := by
  rw [Horizontal.map_tensorFunctor_ofProd_mapComp_hom, thetaHom_cast_left]
  exact congrArg GlobularIso.inv (theta_mapComp (tensorFunctor D₀)
    (Companion.prod (g := ((f, g) : (A, B) ⟶ (A', B'))) c d)
    (Companion.prod (g := ((f', g') : (A', B') ⟶ (A'', B''))) c' d'))

/-- **The tensorator is a θ**, as isomorphisms: `tensorH.mapComp (f̂ ×ₘ ĝ) (f̂' ×ₘ ĝ')` is Lemma 3.8's
isomorphism `Companion.theta` from the cast tensor-of-composites structure to the composite-of-tensors
structure, read as an isomorphism of the hom-category of `H(D)` (`GlobularIso.toIso`). From
`theta_tensorator` by `Iso.ext`. -/
theorem theta_tensorator_iso (c : Companion f) (c' : Companion f') (d : Companion g)
    (d' : Companion g') :
    (theta (((c.comp c').tensor (d.comp d')).cast
        (MonoidalCategory.tensorHom_comp_tensorHom f g f' g').symm)
      ((c.tensor d).comp (c'.tensor d'))).toIso =
    ((Horizontal.ofProd D₀ D₀).toPseudofunctor.comp (Horizontal.map (tensorFunctor D₀))).mapComp
      ((c.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨A'⟩) ×ₘ (d.hat : (⟨B⟩ : Horizontal D₀) ⟶ ⟨B'⟩))
      ((c'.hat : (⟨A'⟩ : Horizontal D₀) ⟶ ⟨A''⟩) ×ₘ (d'.hat : (⟨B'⟩ : Horizontal D₀) ⟶ ⟨B''⟩)) :=
  Iso.ext (theta_tensorator c c' d d')

/-- **The unit constraint is a θ** (node `lem_theta_tensorator`, second clause). For 0-cells `A`, `B` of `D`,
the unit constraint `ι = tensorH.mapId (A, B) : U_A ⊗ U_B → U_{A ⊗ B}` of the tensor pseudofunctor `⊗_H` of `H(D)`
(`u⁻¹` by `Horizontal.map_tensorFunctor_ofProd_mapId_hom`) is Lemma 3.8's canonical isomorphism `θ` from the
tensor structure of `(U_A, U_B)` (Lemma 3.17 applied to two copies of Lemma 3.12's unit structure,
`(Companion.unit A).tensor (Companion.unit B)`, a companion of `𝟙 A ⊗ₘ 𝟙 B`, transported along `𝟙 A ⊗ₘ 𝟙 B =
𝟙 (A ⊗ B)`, Mathlib's `id_tensorHom_id`) to Lemma 3.12's unit structure `Companion.unit (A ⊗ B)` on `U_{A ⊗ B}`.

**Proof** (the node's step 6): `theta_mapUnit` for `⊗ : D × D → D` at `(A, B)` says that `⊗_U = u : U_{A ⊗ B} →
U_A ⊗ U_B` is `θ` from the cast unit structure of `U_{A ⊗ B}` to the transport along `⊗` of the unit structure of
`(A, B)` in `D × D`, which is by definition the tensor of the two unit structures (the unit structure of `D × D`
is the pair of the unit structures, `tensor_eq_map`); invert and move the cast to the source
(`thetaHom_cast_left`). In words: both squares of 3.12 are identities and those of 3.17(3.12, 3.12) are `u` and
`u⁻¹`, so (3.9) for `u⁻¹` reads `u` then `(1 ⊗ 1)` then `u⁻¹ = 1 = U_{1_{A ⊗ B}}`. -/
theorem theta_unitConstraint (A B : D₀) :
    thetaHom (((Companion.unit A).tensor (Companion.unit B)).cast
        (MonoidalCategory.id_tensorHom_id A B))
      (Companion.unit (A ⊗ B)) =
    (((Horizontal.ofProd D₀ D₀).toPseudofunctor.comp (Horizontal.map (tensorFunctor D₀))).mapId
      ((⟨A⟩, ⟨B⟩) : Horizontal D₀ × Horizontal D₀)).hom := by
  rw [Horizontal.map_tensorFunctor_ofProd_mapId_hom, thetaHom_cast_left]
  exact congrArg GlobularIso.inv (theta_mapUnit (tensorFunctor D₀) (A, B))

/-- **The unit constraint is a θ**, as isomorphisms: `tensorH.mapId (A, B)` is Lemma 3.8's isomorphism
`Companion.theta` from the cast tensor-of-units structure to the unit structure of `U_{A ⊗ B}`, read as an
isomorphism of the hom-category of `H(D)`. From `theta_unitConstraint` by `Iso.ext`. -/
theorem theta_unitConstraint_iso (A B : D₀) :
    (theta (((Companion.unit A).tensor (Companion.unit B)).cast
        (MonoidalCategory.id_tensorHom_id A B))
      (Companion.unit (A ⊗ B))).toIso =
    ((Horizontal.ofProd D₀ D₀).toPseudofunctor.comp (Horizontal.map (tensorFunctor D₀))).mapId
      ((⟨A⟩, ⟨B⟩) : Horizontal D₀ × Horizontal D₀) :=
  Iso.ext (theta_unitConstraint A B)

end Companion

end Cattrace.DoubleCategory
