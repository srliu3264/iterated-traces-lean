import Cattrace.DoubleCategory.Companion
import Cattrace.DoubleCategory.Theta
import Cattrace.DoubleCategory.CompanionUnit
import Cattrace.DoubleCategory.CompanionComp
import Cattrace.DoubleCategory.ThetaHComp
import Cattrace.DoubleCategory.ThetaUnit
import Cattrace.DoubleCategory.ThetaAssoc
import Cattrace.DoubleCategory.ConjointOfIso
import Cattrace.DoubleCategory.ConjointTheta
import Cattrace.DoubleCategory.CompanionAdjunction
import Cattrace.DoubleCategory.HatCellKit
import Cattrace.DoubleCategory.Hat
import Cattrace.DoubleCategory.HatNaturality
import Cattrace.Bicategory.Monoidal.Weak.Braided

/-!
# The cells of the adjoint inverses are `θ`'s

DAG node `lem_theta_conjoint_cells`: the third step that Shulman omits in the proof of Theorem 5.1
(*Constructing symmetric monoidal bicategories*,
`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`). Shulman proves
Lemmas 3.8-3.19 "only for companions, but all have dual versions for conjoints" (lines 701-702),
identifies the unit and counit of `f̂ ⊣ f̌` with `θ`'s in the proof of Lemma 3.21 (lines 1175-1183), and
in the proof of Theorem 5.1 counts "every 2-cell in these diagrams" as "a `θ` isomorphism relating two
companions of the same vertical isomorphism" (lines 1730-1737) — without treating the cells that
involve the adjoint inverses `ǎ, Ľ, Ř, š` of the weak structure, which Stay's axioms contain (the units
and counits of the adjoint equivalences, the naturality cells of the inverses, and the variations
(V1)-(V4) and full reversals `π^•, R^•, S^•`). This module states and proves those identifications over
the conventions of `Cattrace.DoubleCategory.Hat` (Theorem 4.6): an invertible transformation is an
isomorphism `e : F ≅ G` of double functors, its hat is `hat e` (chosen companions `α̂_A`), its check is
`check e = hatOf e.symm (c20 e)` (chosen conjoints `α̌_A` carrying the companion structures `c20 e A` of
`α_A⁻¹`), and `hatAdjEquiv e = (hat e, check e, hatUnit e, hatCounit e)`.

* **(1)** The structure `c20 e A` on the chosen conjoint `α̌_A` IS the dual of Lemma 3.20
  (`Conjoint.companionOfIso`, node `shulman_symmetric_3_20`): its squares are `U_{α_A⁻¹}` then `η'_{α_A}`
  and `ε'_{α_A}` then `U_{α_A⁻¹}` (`c20_eq_companionOfIso`, `c20_η`, `c20_ε`, all by definition). Hence the
  components of the adjoint inverse `check e` of `hatAdjEquiv e` are companion 1-cells of the `α_A⁻¹`
  (`check_app_eq_c20_hat`, `hatAdjEquiv_invApp`): in Theorem 5.1, `ǎ, Ľ, Ř, š` are companions of
  `a⁻¹, l⁻¹, r⁻¹, s⁻¹` (`ShulmanSymmetric.assocConjComp` and its siblings are `c20` at the four
  transformations, and `assocInv_eq` and its siblings are `rfl`).
* **(2)** The unit `η^{α_A} : U_{F A} ≅ α̂_A ⊙ α̌_A` and counit `ε^{α_A} : α̌_A ⊙ α̂_A ≅ U_{G A}` of the adjoint
  equivalence `α̂_A ⊣ α̌_A` of Lemma 3.21 (`Companion.adjEquiv`, the components of `hatUnit e`,
  `hatCounit e`) are `θ_{U_{F A}, α̂_A ⊙ α̌_A}` and `θ_{α̌_A ⊙ α̂_A, U_{G A}}` for the structures of Lemma 3.12
  (`Companion.unit`) and Lemma 3.13 (`Companion.comp`) built with (1), read as companions of `𝟙` through
  `α_A ≫ α_A⁻¹ = 𝟙` (`hatUnitApp_hom_eq_theta`, `hatCounitApp_hom_eq_theta`, and their inverses, all by
  definition); they are Shulman's pastings `l⁻¹ then (η ⊙ₘ η')` and `(ε' ⊙ₘ ε) then l`
  (`hatUnitApp_hom_eq_adjUnit`, `hatCounitApp_hom_eq_adjCounit`, from `Companion.adjUnit_eq_theta`,
  `adjCounit_eq_theta`).
* **(3)** For a companion `k = (f̂, ε_f, η_f)` of `f : A ⟶ B` in `D`, the naturality cell of the check at
  `f̂`, `α̌^{f̂} : G f̂ ⊙ α̌_B ≅ α̌_A ⊙ F f̂`, is `θ` between the composite structures
  `((k.map G).comp (c20 e B)).cast _` and `(c20 e A).comp (k.map F)` of `G f ≫ α_B⁻¹ = α_A⁻¹ ≫ F f`:
  this is Lemma 4.10 (`HatNaturality.hat_naturality_eq_theta`) at `α := e.inv`, `c := c20 e`, landed as
  `HatNaturality.check_naturality_hom_eq_theta` — the ROUTE SIMPLIFICATION recorded in the node (G1,
  2026-11-12): no reading in `D^{hop}` and no Lemma 3.20 beyond `c20` is needed. Shulman's lax 2-cell
  `α̌_{f̂} : α̌_A ⊙ F f̂ ⇒ G f̂ ⊙ α̌_B` is the inverse of that isomorphism, the `θ` in the other direction
  (`check_naturality_inv_eq_theta`, by Lemma 3.11 with 3.10). The node's alternative reading (the dual of
  Lemma 4.10 in `D^{hop}` transported along (1), or the mate of `α̂_{f̂}`) is valid mathematics but not the
  Lean route.
* **(4)** Closure: Stay's variations (V1)-(V4) of a `θ` along an adjoint equivalence whose unit and counit
  are `θ`'s, the full reversal `Γ^•`, and the composite units and counits of composites of adjoint
  equivalences are `θ`'s between the syntactic companion structures of their source and target
  (`varSrcFirst_hom_eq_theta`, `varTgtFirst_hom_eq_theta`, `varSrcLast_hom_eq_theta`,
  `varTgtLast_hom_eq_theta`, `fullMate_hom_eq_theta`, `compUnit₂_hom_eq_theta`, `compCounit₂_hom_eq_theta`),
  stated for the generic combinators `Cattrace.varSrcFirst`, …, `fullMate`, `compUnit₂`, `compCounit₂` of
  `Cattrace.Bicategory.Monoidal.Struct` (node `def_braided_monoidal_bicategory_weak` (0), through which
  `pentRev`, `pentVar₁`-`pentVar₄`, `hexRVar₁`, `hexSVarFirst`, `hexSVar₁`, `hexSVarLast` are defined) in the
  horizontal bicategory of ANY double category: each is the composite of the given `θ` with the unit or
  counit (a `θ` by hypothesis — by (2) for the adjoint equivalences of Lemma 3.21, by Lemma 3.11 for an
  inverse unit, by node `lem_theta_tensorator` for a tensor-whiskered one), whiskerings (Lemma 3.14,
  `theta_hcomp_idSq`, `idSq_hcomp_theta`), associators (`thetaHom_assoc`, node `lem_theta_assoc_associator`)
  and unitors (Lemma 3.15, `theta_unit_left/right`), composed by Lemma 3.11 (`thetaHom_trans`) with every
  cast pushed to the source (`Companion.cast_cast`, `thetaHom_cast_cast` of node `lem_hat_cell_kit`, and
  `cast_comp`, `comp_cast` below).

## Conventions

Those of `Cattrace.DoubleCategory.Hat` and `Horizontal`: `≫` of 1-cells of `H(D)` is `⊙` (diagrammatic),
2-cells are globular squares composed by `gcomp`, `M ◁ η = 1_M ⊙ₘ η`, `η ▷ N = η ⊙ₘ 1_N`, and the associator
and unitors of `H(D)` are those of `D` (`GlobularIso.toIso`). A companion structure is written with its
1-cell retyped as a 1-cell of `H(D)` by `Companion.hatH` (`CompanionAdjunction`). The `θ` between two
companions of DIFFERENT (equal) vertical morphisms carries its `Companion.cast` on the SOURCE structure,
the convention of `theta_cast_eq`, `thetaHom_assoc` and `hat_naturality_eq_theta`.

## LEAN SHAPE (for the users: the stage-3 proofs of the axioms of `shulman_symmetric_5_1`, `lem_hat_coherence`)

* The four instances of (3) at the adjoint inverses of Theorem 5.1 are `check_naturality_hom_eq_theta`
  at `e := MonoidalDoubleCategory.associatorIso D₀`, `leftUnitorTransIso D₀`, `rightUnitorTransIso D₀`,
  `SymmetricMonoidalDoubleCategory.braidingTransIso D₀`: `assocInvNat f g h` is
  `(check (associatorIso D₀)).naturality (f, g, h)` by definition (`AdjEquiv.transport`, `HEq.rfl`), so at
  a companion 1-cell `k.hat` its `hom` is `thetaHom (((k.map tensorRightAssoc).comp (assocConjComp …)).cast _)
  ((assocConjComp …).comp (k.map tensorLeftAssoc))`, and `CompanionTransportFunctorial.map_tensorLeftAssoc`
  and its siblings turn `k.map (endpoint)` into the syntactic tensor structures on the nose. They are
  written where `ShulmanSymmetric` is imported — that module imports this one (the node is a proof
  dependency of Theorem 5.1), so they cannot be stated here.
* The instance of (2) at Theorem 5.1: `assocUnit X Y Z = (Companion.adjEquiv …).unit` is `rfl` there
  (`assocUnit_eq`), so `(assocUnit X Y Z).hom = thetaHom (Companion.unit _) (((assocComp X Y Z).comp
  (assocConjComp X Y Z)).cast _)` is `hatUnitApp_hom_eq_theta` at `associatorIso D₀`.
* The variation lemmas of (4) take the unit or counit as an ISO WITH A HYPOTHESIS `hε : ε.hom = thetaHom …`
  rather than as `(adjEquiv e c k).counit`, so that they apply alike to the counits of Lemma 3.21
  (hypothesis discharged by (2)), to an inverse unit `(η^a)⁻¹` used as a counit (`hexSVarFirst`,
  `hexSVar₁`, `hexSVarLast`; hypothesis `hatUnitApp_inv_eq_theta`) and to the tensor-whiskered units and
  counits `whiskerLeftEquivUnit`, … (hypothesis from node `lem_theta_tensorator`).

## What is proved, what is `sorry`

Everything: (1), (2), (3) are instances of landed theorems (most by `rfl`); the seven closure lemmas of
(4) are proved as `θ`-chains. The module has no `sorry`; every theorem depends on `propext`,
`Classical.choice`, `Quot.sound` only.
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

namespace Transformation

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]
  {F G : DoubleFunctor D₀ E₀} [Fibrant.{w₂, v₂', v₂, u₂} E₀]

/-! ### (1) The adjoint inverses are companion 1-cells, with the structure of the dual of Lemma 3.20 -/

/-- **(1)** The companion structure `c20 e A` of `α_A⁻¹` on the chosen conjoint `α̌_A` (`Hat.c20`) is the
dual of Lemma 3.20 applied to the chosen conjoint of the vertical isomorphism `α_A`
(`Conjoint.companionOfIso`, node `shulman_symmetric_3_20`). By definition. -/
theorem c20_eq_companionOfIso (e : F ≅ G) (A : D₀) :
    c20 e A = Conjoint.companionOfIso (appIso e A) (Fibrant.conjoint (e.hom.app A)) :=
  rfl

/-- **(1)** The square `η` of `c20 e A` is `U_{α_A⁻¹}` then `η'_{α_A} : U_{G A} → U_{F A} → α̌_A`, over
`(α_A⁻¹ ≫ α_A, α_A⁻¹ ≫ 𝟙) = (𝟙, α_A⁻¹)` (the node's "squares `U_{f⁻¹}` then `η'_f`"). By definition. -/
theorem c20_η (e : F ≅ G) (A : D₀) :
    (c20 e A).η =
      DoubleCategoryStruct.vcomp (unitSq (e.inv.app A)) (Fibrant.conjoint (e.hom.app A)).η'
        (app_inv_hom_id e A) (Category.comp_id (e.inv.app A)) :=
  rfl

/-- **(1)** The square `ε` of `c20 e A` is `ε'_{α_A}` then `U_{α_A⁻¹} : α̌_A → U_{G A} → U_{F A}`, over
`(𝟙 ≫ α_A⁻¹, α_A ≫ α_A⁻¹) = (α_A⁻¹, 𝟙)` (the node's "`ε'_f` then `U_{f⁻¹}`"). By definition. -/
theorem c20_ε (e : F ≅ G) (A : D₀) :
    (c20 e A).ε =
      DoubleCategoryStruct.vcomp (Fibrant.conjoint (e.hom.app A)).ε' (unitSq (e.inv.app A))
        (Category.id_comp (e.inv.app A)) (app_hom_inv_id e A) :=
  rfl

/-- **(1)** The check `α̌ = check e` is the hat of `α⁻¹ = e.symm` in the structures `c20 e` (Theorem 4.6
(ii), `Hat.check`). By definition. -/
theorem check_eq_hatOf_c20 (e : F ≅ G) : check e = hatOf e.symm (c20 e) :=
  rfl

/-- **(1)** The component of the check at `A` is the companion 1-cell of the structure `c20 e A`: the
adjoint inverse `α̌_A` is a companion 1-cell of `α_A⁻¹`. By definition. -/
theorem check_app_eq_c20_hat (e : F ≅ G) (A : D₀) : (check e).app ⟨A⟩ = (c20 e A).hat :=
  rfl

/-- **(1)** The component at `A` of the adjoint inverse of the pseudonatural adjoint equivalence
`hatAdjEquiv e` (Theorem 4.6 (iii)) is the companion 1-cell of `c20 e A` — the form in which Theorem 5.1
reads `a^•_{X,Y,Z} = ǎ_{X,Y,Z}` (`ShulmanSymmetric.assocInv_eq`). By definition. -/
theorem hatAdjEquiv_invApp (e : F ≅ G) (A : D₀) :
    (hatAdjEquiv e).invApp ⟨A⟩ = (c20 e A).hat :=
  rfl

/-! ### (2) The unit and counit of `α̂_A ⊣ α̌_A` are `θ`'s (Lemma 3.21 with (1)) -/

/-- **(2)** The unit `η^{α_A} : U_{F A} ≅ α̂_A ⊙ α̌_A` of the adjoint equivalence `α̂_A ⊣ α̌_A` (the component
of `hatUnit e`, `Hat.hatUnitApp`) is `θ_{U_{F A}, α̂_A ⊙ α̌_A}`, from the unit structure of Lemma 3.12 to
the composite structure of Lemma 3.13 of the chosen companion `α̂_A` with `c20 e A` (a companion of
`α_A ≫ α_A⁻¹`, transported to `𝟙_{F A}`). This is `Companion.adjEquiv`'s unit, by definition
(`CompanionAdjunction.hatCheckCompanion` unfolded through (1)). -/
theorem hatUnitApp_hom_eq_theta (e : F ≅ G) (A : D₀) :
    (hatUnitApp e A).hom =
      Companion.thetaHom (Companion.unit (F.obj A))
        (((Fibrant.companion (e.hom.app A)).comp (c20 e A)).cast (app_hom_inv_id e A)) :=
  rfl

/-- **(2)** The inverse of the unit is the `θ` in the other direction (Lemma 3.8: `theta`'s `inv` is
`thetaHom c' c`). By definition. -/
theorem hatUnitApp_inv_eq_theta (e : F ≅ G) (A : D₀) :
    (hatUnitApp e A).inv =
      Companion.thetaHom
        (((Fibrant.companion (e.hom.app A)).comp (c20 e A)).cast (app_hom_inv_id e A))
        (Companion.unit (F.obj A)) :=
  rfl

/-- **(2)** The unit is Shulman's pasting `l_{U_{F A}}⁻¹` then `(η_{α_A} ⊙ₘ η'_{α_A})` (Lemma 3.21, lines
1139-1174; `Companion.adjUnit`): `Companion.adjUnit_eq_theta` read through `hatUnitApp_hom_eq_theta`. -/
theorem hatUnitApp_hom_eq_adjUnit (e : F ≅ G) (A : D₀) :
    (hatUnitApp e A).hom =
      Companion.adjUnit (Fibrant.companion (e.hom.app A)) (Fibrant.conjoint (e.hom.app A)) :=
  (Companion.adjUnit_eq_theta (appIso e A) (Fibrant.companion (e.hom.app A))
    (Fibrant.conjoint (e.hom.app A))).symm

/-- **(2)** The counit `ε^{α_A} : α̌_A ⊙ α̂_A ≅ U_{G A}` (the component of `hatCounit e`, `Hat.hatCounitApp`)
is `θ_{α̌_A ⊙ α̂_A, U_{G A}}`, from the composite structure of `c20 e A` with the chosen companion `α̂_A` (a
companion of `α_A⁻¹ ≫ α_A`, transported to `𝟙_{G A}`) to the unit structure of Lemma 3.12. By definition
(`CompanionAdjunction.checkHatCompanion` unfolded through (1)). -/
theorem hatCounitApp_hom_eq_theta (e : F ≅ G) (A : D₀) :
    (hatCounitApp e A).hom =
      Companion.thetaHom
        (((c20 e A).comp (Fibrant.companion (e.hom.app A))).cast (app_inv_hom_id e A))
        (Companion.unit (G.obj A)) :=
  rfl

/-- **(2)** The inverse of the counit is the `θ` in the other direction. By definition. -/
theorem hatCounitApp_inv_eq_theta (e : F ≅ G) (A : D₀) :
    (hatCounitApp e A).inv =
      Companion.thetaHom (Companion.unit (G.obj A))
        (((c20 e A).comp (Fibrant.companion (e.hom.app A))).cast (app_inv_hom_id e A)) :=
  rfl

/-- **(2)** The counit is Shulman's pasting `(ε'_{α_A} ⊙ₘ ε_{α_A})` then `l_{U_{G A}}` (Lemma 3.21,
`Companion.adjCounit`): `Companion.adjCounit_eq_theta` read through `hatCounitApp_hom_eq_theta`. -/
theorem hatCounitApp_hom_eq_adjCounit (e : F ≅ G) (A : D₀) :
    (hatCounitApp e A).hom =
      Companion.adjCounit (Fibrant.companion (e.hom.app A)) (Fibrant.conjoint (e.hom.app A)) :=
  (Companion.adjCounit_eq_theta (appIso e A) (Fibrant.companion (e.hom.app A))
    (Fibrant.conjoint (e.hom.app A))).symm

/-! ### (3) The naturality cell of the check at a companion 1-cell is a `θ` -/

/-- **(3)**, Shulman's direction. For a companion `k` of `f : A ⟶ B` in `D`, the lax 2-cell
`α̌_{f̂} : α̌_A ⊙ F f̂ ⇒ G f̂ ⊙ α̌_B` of the conjoint transformation `α̌` (Theorem 4.6 (ii), lines 1357-1366
read for conjoints) — the inverse of the naturality isomorphism `α̌^{f̂} = ((check e).naturality f̂).hom`
of `check e` — is `θ` from the composite structure `(c20 e A).comp (k.map F)` on `α̌_A ⊙ F f̂` (a companion of
`α_A⁻¹ ≫ F f`) to `((k.map G).comp (c20 e B)).cast _` on `G f̂ ⊙ α̌_B` (a companion of `G f ≫ α_B⁻¹`,
transported along `α⁻¹`'s naturality).

**Proof.** The `hom` is `θ_{X,Y}` with `X = ((k.map G).comp (c20 e B)).cast _`, `Y = (c20 e A).comp (k.map F)`
(`HatNaturality.check_naturality_hom_eq_theta`, Lemma 4.10 at `α := e.inv`, `c := c20 e`); `θ_{X,Y}` then
`θ_{Y,X} = 1` (Lemma 3.11 with 3.10, `Companion.thetaHom_hom_inv_id`), so `θ_{Y,X}` is the inverse. ∎ -/
theorem check_naturality_inv_eq_theta (e : F ≅ G) {A B : D₀} {f : A ⟶ B} (k : Companion f) :
    ((check e).naturality (a := ⟨A⟩) (b := ⟨B⟩) k.hat).inv =
      Companion.thetaHom ((c20 e A).comp (k.map F))
        (((k.map G).comp (c20 e B)).cast (e.inv.naturality f)) :=
  Iso.inv_ext (by
    rw [check_naturality_hom_eq_theta]
    exact Companion.thetaHom_hom_inv_id _ _)

end Transformation

/-! ### (4) Closure: the variations and reversals of `θ`'s are `θ`'s -/

namespace Companion

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]

section CastKit

variable {A B C : D₀}

/-- Transport commutes with composition on the left factor: `(c.cast h).comp d = (c.comp d).cast _`
(the two sides have the same 1-cell and squares differing by identity squares, `Companion.cast_rfl`
after `subst`). Companion of `Companion.cast_cast` (node `lem_hat_cell_kit`), kept here until that
module takes it. -/
theorem cast_comp {f f' : A ⟶ B} {g : B ⟶ C} (h : f = f') (c : Companion f) (d : Companion g) :
    (c.cast h).comp d = (c.comp d).cast (congrArg (fun t => t ≫ g) h) := by
  subst h
  rw [cast_rfl, cast_rfl]

/-- Transport commutes with composition on the right factor: `c.comp (d.cast h) = (c.comp d).cast _`. -/
theorem comp_cast {f : A ⟶ B} {g g' : B ⟶ C} (h : g = g') (c : Companion f) (d : Companion g) :
    c.comp (d.cast h) = (c.comp d).cast (congrArg (fun t => f ≫ t) h) := by
  subst h
  rw [cast_rfl, cast_rfl]

/-- `θ` respects an equality of its target structure, as a `HEq` (the type of the square depends on the
structure through `.hat`, so `congrArg` does not apply; at a use the two types are definitionally equal
and `eq_of_heq` reads the equation off). -/
theorem thetaHom_congr_right {f : A ⟶ B} (c : Companion f) {c₁ c₂ : Companion f} (h : c₁ = c₂) :
    HEq (thetaHom c c₁) (thetaHom c c₂) := by
  subst h; rfl

/-- `θ` respects an equality of its source structure, as a `HEq`. -/
theorem thetaHom_congr_left {f : A ⟶ B} {c₁ c₂ : Companion f} (h : c₁ = c₂) (c : Companion f) :
    HEq (thetaHom c₁ c) (thetaHom c₂ c) := by
  subst h; rfl

/-- The inverse clause of Lemma 3.15, left half: `θ_{U_A ⊙ f̂, f̂} = l_{f̂}` (the `inv` of
`ThetaUnit.theta_unit_left`, `theta`'s inverse being the `θ` in the other direction). -/
theorem thetaHom_unit_left_inv {f : A ⟶ B} (c : Companion f) :
    thetaHom (((Companion.unit A).comp c).cast (Category.id_comp f)) c = (leftUnitor c.hat).hom := by
  have h : thetaHom c (((Companion.unit A).comp c).cast (Category.id_comp f)) =
      (leftUnitor c.hat).inv := theta_unit_left c
  erw [← (leftUnitor c.hat).gcomp_inv_gcomp_hom
      (thetaHom (((Companion.unit A).comp c).cast (Category.id_comp f)) c),
    ← h, thetaHom_hom_inv_id, id_gcomp]

/-- The inverse clause of Lemma 3.15, right half: `θ_{f̂ ⊙ U_B, f̂} = r_{f̂}` (the `inv` of
`ThetaUnit.theta_unit_right`). -/
theorem thetaHom_unit_right_inv {f : A ⟶ B} (c : Companion f) :
    thetaHom ((c.comp (Companion.unit B)).cast (Category.comp_id f)) c = (rightUnitor c.hat).hom := by
  have h : thetaHom c ((c.comp (Companion.unit B)).cast (Category.comp_id f)) =
      (rightUnitor c.hat).inv := theta_unit_right c
  erw [← (rightUnitor c.hat).gcomp_inv_gcomp_hom
      (thetaHom ((c.comp (Companion.unit B)).cast (Category.comp_id f)) c),
    ← h, thetaHom_hom_inv_id, id_gcomp]

end CastKit

section Variations

variable {X Y W : D₀} {fE : X ⟶ Y} {fE' : Y ⟶ X} (cE : Companion fE) (cE' : Companion fE')

omit [DoubleCategory.{w₁, v₁'} D₀] in
/-- `g = fE' ≫ fE ≫ g` when `fE' ≫ fE = 𝟙` (the vertical equation along which (V1) and (V2) cast). -/
theorem eq_comp_comp_of_comp_eq_id (hEE' : fE' ≫ fE = 𝟙 Y) (g : Y ⟶ W) : g = fE' ≫ fE ≫ g := by
  rw [← Category.assoc, hEE', Category.id_comp]

omit [DoubleCategory.{w₁, v₁'} D₀] in
/-- `g = (g ≫ fE) ≫ fE'` when `fE ≫ fE' = 𝟙` (the vertical equation along which (V3) and (V4) cast). -/
theorem eq_comp_comp_of_comp_eq_id' (hEE : fE ≫ fE' = 𝟙 X) (g : W ⟶ X) : g = (g ≫ fE) ≫ fE' := by
  rw [Category.assoc, hEE, Category.comp_id]

/-- **(4), (V1).** Reversing the first factor of the source. Let `e = f̂_E : X → Y` and `e' = f̂_{E'} : Y → X`
be companion 1-cells with `f_{E'} ≫ f_E = 𝟙`, `ε : e' ⊙ e ≅ U_Y` a counit that is the `θ` from the composite
structure (cast to `𝟙 Y`) to the unit structure (for the adjoint equivalence of Lemma 3.21 this is (2);
for an inverse unit it is `hatUnitApp_inv_eq_theta`), `F' = p̂ : Y → W` a companion 1-cell of `g`, `G = q̂`
one of `f_E ≫ g`, and `Γ : e ⊙ F' ≅ G` the `θ` from the composite structure to `q`. Then the variation
`Γ^{[e]} = (l_{F'})⁻¹ · (ε⁻¹ ▷ F') · a · (e' ◁ Γ) : F' ≅ e' ⊙ G` (`Cattrace.varSrcFirst`, Stay lines 666-688)
is `θ` from `p` (cast along `g = f_{E'} ≫ f_E ≫ g`) to the composite structure `cE'.comp q`.

**Proof** (the node's step (4): "composites of `Γ` with units, counits and whiskerings are `θ`'s by
Lemmas 3.11 and 3.14"). `ε⁻¹ = θ_{U_Y, K_c}` with `K_c = (cE'.comp cE).cast _` (Lemma 3.11 with 3.10);
`l_{p̂}⁻¹ = θ_{p, (U.comp p).cast _}` (Lemma 3.15, `theta_unit_left`); `ε⁻¹ ▷ p̂ = θ_{U.comp p, K_c.comp p}`
(Lemma 3.14, `theta_hcomp_idSq`); `a = θ_{((cE'.comp cE).comp p).cast _, cE'.comp (cE.comp p)}`
(`thetaHom_assoc`); `e' ◁ Γ = θ_{cE'.comp (cE.comp p), cE'.comp q}` (`idSq_hcomp_theta`). The casts are
pushed to the source (`thetaHom_cast_cast`, `cast_comp`, `cast_cast`) and the four `θ`'s compose by
Lemma 3.11 (`thetaHom_trans`). ∎ -/
theorem varSrcFirst_hom_eq_theta (hEE' : fE' ≫ fE = 𝟙 Y) {g : Y ⟶ W} (p : Companion g)
    (q : Companion (fE ≫ g)) (ε : cE'.hatH ≫ cE.hatH ≅ 𝟙 (Horizontal.mk Y))
    (hε : ε.hom = thetaHom ((cE'.comp cE).cast hEE') (Companion.unit Y))
    (Γ : cE.hatH ≫ p.hatH ≅ q.hatH) (hΓ : Γ.hom = thetaHom (cE.comp p) q) :
    (varSrcFirst ε Γ).hom =
      thetaHom (p.cast (eq_comp_comp_of_comp_eq_id hEE' g)) (cE'.comp q) := by
  have h : g = fE' ≫ fE ≫ g := eq_comp_comp_of_comp_eq_id hEE' g
  have h₂ : 𝟙 Y ≫ g = fE' ≫ fE ≫ g := (Category.id_comp g).trans h
  have hεinv : ε.inv = thetaHom (Companion.unit Y) ((cE'.comp cE).cast hEE') :=
    Iso.inv_ext (by rw [hε]; exact thetaHom_hom_inv_id _ _)
  have s1 : (leftUnitor p.hat).inv =
      thetaHom p (((Companion.unit Y).comp p).cast (Category.id_comp g)) :=
    (theta_unit_left p).symm
  -- the casts of the second piece pushed onto one structure
  have eK : (((cE'.comp cE).cast hEE').comp p).cast h₂ =
      ((cE'.comp cE).comp p).cast (Category.assoc fE' fE g) := by
    rw [cast_comp, cast_cast]
  have hK : thetaHom (((Companion.unit Y).comp p).cast h₂) ((((cE'.comp cE).cast hEE').comp p).cast h₂) =
      thetaHom (((Companion.unit Y).comp p).cast h₂)
        (((cE'.comp cE).comp p).cast (Category.assoc fE' fE g)) :=
    eq_of_heq (thetaHom_congr_right _ eK)
  have eZ : (((Companion.unit Y).comp p).cast (Category.id_comp g)).cast h =
      ((Companion.unit Y).comp p).cast h₂ := by
    rw [cast_cast]
  have hZ : thetaHom (p.cast h) ((((Companion.unit Y).comp p).cast (Category.id_comp g)).cast h) =
      thetaHom (p.cast h) (((Companion.unit Y).comp p).cast h₂) :=
    eq_of_heq (thetaHom_congr_right _ eZ)
  show gcomp (leftUnitor p.hat).inv
      (gcomp (hcompSq ε.inv (idSq p.hat))
        (gcomp (associator cE'.hat cE.hat p.hat).hom (hcompSq (idSq cE'.hat) Γ.hom))) = _
  erw [hεinv, hΓ, idSq_hcomp_theta, ← thetaHom_assoc cE' cE p, thetaHom_trans, theta_hcomp_idSq, s1,
    ← thetaHom_cast_cast h₂ ((Companion.unit Y).comp p) (((cE'.comp cE).cast hEE').comp p), hK,
    thetaHom_trans,
    ← thetaHom_cast_cast h p (((Companion.unit Y).comp p).cast (Category.id_comp g)), hZ,
    thetaHom_trans]

/-- **(4), (V2).** Reversing the first factor of the target: for `Γ : F ≅ e ⊙ G'` with `F = q̂` a companion
1-cell of `f_E ≫ g` and `G' = p̂` one of `g`, the `θ` from `q` to the composite structure `cE.comp p`, the
variation `(e' ◁ Γ) · a⁻¹ · (ε ▷ G') · l_{G'} : e' ⊙ F ≅ G'` (`Cattrace.varTgtFirst`) is `θ` from the composite
structure `cE'.comp q` (cast along `f_{E'} ≫ f_E ≫ g = g`) to `p`.

**Proof.** As (V1): `e' ◁ Γ = θ_{cE'.comp q, cE'.comp (cE.comp p)}` (Lemma 3.14), `a⁻¹ = θ_{cE'.comp (cE.comp p),
((cE'.comp cE).comp p).cast _}` (`thetaHom_assoc_inv`), `ε ▷ p̂ = θ_{K_c.comp p, U.comp p}` (Lemma 3.14),
`l_{p̂} = θ_{(U.comp p).cast _, p}` (Lemma 3.15, `thetaHom_unit_left_inv`); casts to the source and
Lemma 3.11. ∎ -/
theorem varTgtFirst_hom_eq_theta (hEE' : fE' ≫ fE = 𝟙 Y) {g : Y ⟶ W} (p : Companion g)
    (q : Companion (fE ≫ g)) (ε : cE'.hatH ≫ cE.hatH ≅ 𝟙 (Horizontal.mk Y))
    (hε : ε.hom = thetaHom ((cE'.comp cE).cast hEE') (Companion.unit Y))
    (Γ : q.hatH ≅ cE.hatH ≫ p.hatH) (hΓ : Γ.hom = thetaHom q (cE.comp p)) :
    (varTgtFirst ε Γ).hom =
      thetaHom ((cE'.comp q).cast (eq_comp_comp_of_comp_eq_id hEE' g).symm) p := by
  have h' : fE' ≫ fE ≫ g = g := (eq_comp_comp_of_comp_eq_id hEE' g).symm
  have pf : (fE' ≫ fE) ≫ g = g := (Category.assoc fE' fE g).trans h'
  have s4 : (leftUnitor p.hat).hom =
      thetaHom (((Companion.unit Y).comp p).cast (Category.id_comp g)) p :=
    (thetaHom_unit_left_inv p).symm
  have eK : (((cE'.comp cE).cast hEE').comp p).cast (Category.id_comp g) =
      ((cE'.comp cE).comp p).cast pf := by
    rw [cast_comp, cast_cast]
  have hK : thetaHom ((((cE'.comp cE).cast hEE').comp p).cast (Category.id_comp g)) p =
      thetaHom (((cE'.comp cE).comp p).cast pf) p :=
    eq_of_heq (thetaHom_congr_left eK p)
  have eA : (((cE'.comp cE).comp p).cast (Category.assoc fE' fE g)).cast h' =
      ((cE'.comp cE).comp p).cast pf := by
    rw [cast_cast]
  have hA : thetaHom ((cE'.comp (cE.comp p)).cast h')
        ((((cE'.comp cE).comp p).cast (Category.assoc fE' fE g)).cast h') =
      thetaHom ((cE'.comp (cE.comp p)).cast h') (((cE'.comp cE).comp p).cast pf) :=
    eq_of_heq (thetaHom_congr_right _ eA)
  show gcomp (hcompSq (idSq cE'.hat) Γ.hom)
      (gcomp (associator cE'.hat cE.hat p.hat).inv
        (gcomp (hcompSq ε.hom (idSq p.hat)) (leftUnitor p.hat).hom)) = _
  erw [hΓ, hε, idSq_hcomp_theta, ← thetaHom_assoc_inv cE' cE p, theta_hcomp_idSq, s4,
    ← thetaHom_cast_cast (Category.id_comp g) (((cE'.comp cE).cast hEE').comp p)
      ((Companion.unit Y).comp p),
    thetaHom_trans, hK,
    ← thetaHom_cast_cast h' (cE'.comp (cE.comp p)) (((cE'.comp cE).comp p).cast (Category.assoc fE' fE g)),
    hA, thetaHom_trans,
    ← thetaHom_cast_cast h' (cE'.comp q) (cE'.comp (cE.comp p)), thetaHom_trans]

/-- **(4), (V3).** Reversing the last factor of the source: with `η : U_X ≅ e ⊙ e'` a unit that is the `θ`
from the unit structure to the composite structure `(cE.comp cE').cast _` (for Lemma 3.21's adjoint
equivalence this is (2)), `F' = p̂ : W → X` a companion 1-cell of `g`, `G = q̂` one of `g ≫ f_E` and
`Γ : F' ⊙ e ≅ G` the `θ` from `p.comp cE` to `q`, the variation `(r_{F'})⁻¹ · (F' ◁ η) · a⁻¹ · (Γ ▷ e') :
F' ≅ G ⊙ e'` (`Cattrace.varSrcLast`) is `θ` from `p` (cast along `g = (g ≫ f_E) ≫ f_{E'}`) to `q.comp cE'`.

**Proof.** `r_{p̂}⁻¹ = θ_{p, (p.comp U).cast _}` (Lemma 3.15), `p̂ ◁ η = θ_{p.comp U, p.comp K_c'}`,
`a⁻¹ = θ_{p.comp (cE.comp cE'), ((p.comp cE).comp cE').cast _}`, `Γ ▷ e' = θ_{(p.comp cE).comp cE', q.comp cE'}`;
casts to the source (a cast along `x = x` vanishes, `cast_rfl`) and Lemma 3.11. ∎ -/
theorem varSrcLast_hom_eq_theta (hEE : fE ≫ fE' = 𝟙 X) {g : W ⟶ X} (p : Companion g)
    (q : Companion (g ≫ fE)) (η : 𝟙 (Horizontal.mk X) ≅ cE.hatH ≫ cE'.hatH)
    (hη : η.hom = thetaHom (Companion.unit X) ((cE.comp cE').cast hEE))
    (Γ : p.hatH ≫ cE.hatH ≅ q.hatH) (hΓ : Γ.hom = thetaHom (p.comp cE) q) :
    (varSrcLast η Γ).hom =
      thetaHom (p.cast (eq_comp_comp_of_comp_eq_id' hEE g)) (q.comp cE') := by
  have h : g = (g ≫ fE) ≫ fE' := eq_comp_comp_of_comp_eq_id' hEE g
  have h₃ : g ≫ 𝟙 X = (g ≫ fE) ≫ fE' := (Category.comp_id g).trans h
  have s1 : (rightUnitor p.hat).inv =
      thetaHom p ((p.comp (Companion.unit X)).cast (Category.comp_id g)) :=
    (theta_unit_right p).symm
  have eA : (((p.comp cE).comp cE').cast (Category.assoc g fE fE')).cast (Category.assoc g fE fE').symm =
      (p.comp cE).comp cE' := by
    rw [cast_cast, cast_rfl]
  have hA : thetaHom ((p.comp (cE.comp cE')).cast (Category.assoc g fE fE').symm)
        ((((p.comp cE).comp cE').cast (Category.assoc g fE fE')).cast (Category.assoc g fE fE').symm) =
      thetaHom ((p.comp (cE.comp cE')).cast (Category.assoc g fE fE').symm) ((p.comp cE).comp cE') :=
    eq_of_heq (thetaHom_congr_right _ eA)
  have eK : (p.comp ((cE.comp cE').cast hEE)).cast h₃ =
      (p.comp (cE.comp cE')).cast (Category.assoc g fE fE').symm := by
    rw [comp_cast, cast_cast]
  have hK : thetaHom ((p.comp (Companion.unit X)).cast h₃) ((p.comp ((cE.comp cE').cast hEE)).cast h₃) =
      thetaHom ((p.comp (Companion.unit X)).cast h₃)
        ((p.comp (cE.comp cE')).cast (Category.assoc g fE fE').symm) :=
    eq_of_heq (thetaHom_congr_right _ eK)
  have eZ : ((p.comp (Companion.unit X)).cast (Category.comp_id g)).cast h =
      (p.comp (Companion.unit X)).cast h₃ := by
    rw [cast_cast]
  have hZ : thetaHom (p.cast h) (((p.comp (Companion.unit X)).cast (Category.comp_id g)).cast h) =
      thetaHom (p.cast h) ((p.comp (Companion.unit X)).cast h₃) :=
    eq_of_heq (thetaHom_congr_right _ eZ)
  show gcomp (rightUnitor p.hat).inv
      (gcomp (hcompSq (idSq p.hat) η.hom)
        (gcomp (associator p.hat cE.hat cE'.hat).inv (hcompSq Γ.hom (idSq cE'.hat)))) = _
  erw [hη, hΓ, theta_hcomp_idSq, ← thetaHom_assoc_inv p cE cE', idSq_hcomp_theta, s1,
    ← thetaHom_cast_cast (Category.assoc g fE fE').symm (p.comp (cE.comp cE'))
      (((p.comp cE).comp cE').cast (Category.assoc g fE fE')),
    hA, thetaHom_trans,
    ← thetaHom_cast_cast h₃ (p.comp (Companion.unit X)) (p.comp ((cE.comp cE').cast hEE)), hK,
    thetaHom_trans,
    ← thetaHom_cast_cast h p ((p.comp (Companion.unit X)).cast (Category.comp_id g)), hZ,
    thetaHom_trans]

/-- **(4), (V4).** Reversing the last factor of the target: for `Γ : F ≅ G' ⊙ e` with `F = q̂` a companion
1-cell of `g ≫ f_E` and `G' = p̂` one of `g`, the `θ` from `q` to `p.comp cE`, the variation
`(Γ ▷ e') · a · (G' ◁ η⁻¹) · r_{G'} : F ⊙ e' ≅ G'` (`Cattrace.varTgtLast`) is `θ` from `q.comp cE'` (cast along
`(g ≫ f_E) ≫ f_{E'} = g`) to `p`.

**Proof.** `Γ ▷ e' = θ_{q.comp cE', (p.comp cE).comp cE'}`, `a = θ_{((p.comp cE).comp cE').cast _, p.comp (cE.comp cE')}`
(`thetaHom_assoc`), `p̂ ◁ η⁻¹ = θ_{p.comp K_c', p.comp U}` (Lemma 3.11 for `η⁻¹`, Lemma 3.14), `r_{p̂} =
θ_{(p.comp U).cast _, p}` (`thetaHom_unit_right_inv`); casts to the source and Lemma 3.11. ∎ -/
theorem varTgtLast_hom_eq_theta (hEE : fE ≫ fE' = 𝟙 X) {g : W ⟶ X} (p : Companion g)
    (q : Companion (g ≫ fE)) (η : 𝟙 (Horizontal.mk X) ≅ cE.hatH ≫ cE'.hatH)
    (hη : η.hom = thetaHom (Companion.unit X) ((cE.comp cE').cast hEE))
    (Γ : q.hatH ≅ p.hatH ≫ cE.hatH) (hΓ : Γ.hom = thetaHom q (p.comp cE)) :
    (varTgtLast η Γ).hom =
      thetaHom ((q.comp cE').cast (eq_comp_comp_of_comp_eq_id' hEE g).symm) p := by
  have h' : (g ≫ fE) ≫ fE' = g := (eq_comp_comp_of_comp_eq_id' hEE g).symm
  have h₄ : g ≫ fE ≫ fE' = g := (Category.assoc g fE fE').symm.trans h'
  have hηinv : η.inv = thetaHom ((cE.comp cE').cast hEE) (Companion.unit X) :=
    Iso.inv_ext (by rw [hη]; exact thetaHom_hom_inv_id _ _)
  have s4 : (rightUnitor p.hat).hom =
      thetaHom ((p.comp (Companion.unit X)).cast (Category.comp_id g)) p :=
    (thetaHom_unit_right_inv p).symm
  have eK : (p.comp ((cE.comp cE').cast hEE)).cast (Category.comp_id g) =
      (p.comp (cE.comp cE')).cast h₄ := by
    rw [comp_cast, cast_cast]
  have hK : thetaHom ((p.comp ((cE.comp cE').cast hEE)).cast (Category.comp_id g)) p =
      thetaHom ((p.comp (cE.comp cE')).cast h₄) p :=
    eq_of_heq (thetaHom_congr_left eK p)
  have eA : (((p.comp cE).comp cE').cast (Category.assoc g fE fE')).cast h₄ =
      ((p.comp cE).comp cE').cast h' := by
    rw [cast_cast]
  have hA : thetaHom ((((p.comp cE).comp cE').cast (Category.assoc g fE fE')).cast h₄) p =
      thetaHom (((p.comp cE).comp cE').cast h') p :=
    eq_of_heq (thetaHom_congr_left eA p)
  show gcomp (hcompSq Γ.hom (idSq cE'.hat))
      (gcomp (associator p.hat cE.hat cE'.hat).hom
        (gcomp (hcompSq (idSq p.hat) η.inv) (rightUnitor p.hat).hom)) = _
  erw [hΓ, hηinv, theta_hcomp_idSq, ← thetaHom_assoc p cE cE', idSq_hcomp_theta, s4,
    ← thetaHom_cast_cast (Category.comp_id g) (p.comp ((cE.comp cE').cast hEE))
      (p.comp (Companion.unit X)),
    thetaHom_trans, hK,
    ← thetaHom_cast_cast h₄ (((p.comp cE).comp cE').cast (Category.assoc g fE fE')) (p.comp (cE.comp cE')),
    thetaHom_trans, hA,
    ← thetaHom_cast_cast h' (q.comp cE') ((p.comp cE).comp cE'), thetaHom_trans]

end Variations

section Composites

variable {a b c : D₀} {f₁ : a ⟶ b} {f₁' : b ⟶ a} {f₂ : b ⟶ c} {f₂' : c ⟶ b}
  (c₁ : Companion f₁) (d₁ : Companion f₁') (c₂ : Companion f₂) (d₂ : Companion f₂')

omit [DoubleCategory.{w₁, v₁'} D₀] in
/-- The vertical equation of a composite unit: `(f₁ ≫ f₂) ≫ (f₂' ≫ f₁') = 𝟙` from `f₁ ≫ f₁' = 𝟙`, `f₂ ≫ f₂' = 𝟙`. -/
theorem comp_comp_comp_eq_id (h₁ : f₁ ≫ f₁' = 𝟙 a) (h₂ : f₂ ≫ f₂' = 𝟙 b) :
    (f₁ ≫ f₂) ≫ (f₂' ≫ f₁') = 𝟙 a := by
  rw [Category.assoc, ← Category.assoc f₂, h₂, Category.id_comp, h₁]

omit [DoubleCategory.{w₁, v₁'} D₀] in
/-- The vertical equation of a composite counit: `(f₂' ≫ f₁') ≫ (f₁ ≫ f₂) = 𝟙` from `f₁' ≫ f₁ = 𝟙`,
`f₂' ≫ f₂ = 𝟙`. -/
theorem comp_comp_comp_eq_id' (h₁ : f₁' ≫ f₁ = 𝟙 b) (h₂ : f₂' ≫ f₂ = 𝟙 c) :
    (f₂' ≫ f₁') ≫ (f₁ ≫ f₂) = 𝟙 c := by
  rw [Category.assoc, ← Category.assoc f₁', h₁, Category.id_comp, h₂]

/-- **(4), composite units.** For two adjoint equivalences `s₁ = ĉ₁ : a → b`, `s₂ = ĉ₂ : b → c` with
inverses `t₁ = d̂₁`, `t₂ = d̂₂` and units `η₁ : U_a ≅ s₁ ⊙ t₁`, `η₂ : U_b ≅ s₂ ⊙ t₂` that are `θ`'s from the unit
structures to the composite structures (cast to identities), the composite unit
`η₁ · (s₁ ◁ (l⁻¹ · (η₂ ▷ t₁) · a)) · a⁻¹ : U_a ≅ (s₁ ⊙ s₂) ⊙ (t₂ ⊙ t₁)` (`Cattrace.compUnit₂`, the node's "composite
units and counits") is the `θ` from the unit structure to `((c₁.comp c₂).comp (d₂.comp d₁)).cast _`.

**Proof.** Inside the whiskering: `l⁻¹ = θ_{d₁, (U.comp d₁).cast _}`, `η₂ ▷ t₁ = θ_{U.comp d₁, K₂.comp d₁}`,
`a = θ_{((c₂.comp d₂).comp d₁).cast _, c₂.comp (d₂.comp d₁)}`, composing (casts to the source) to
`θ_{d₁.cast _, c₂.comp (d₂.comp d₁)}`; whiskered by `s₁` it is `θ_{c₁.comp (d₁.cast _), c₁.comp (c₂.comp (d₂.comp d₁))}`
(Lemma 3.14); then `a⁻¹ = θ_{…, ((c₁.comp c₂).comp (d₂.comp d₁)).cast _}` and `η₁ = θ_{U, (c₁.comp d₁).cast _}`
compose by Lemma 3.11, the cast of `c₁.comp (d₁.cast _)` moving out by `comp_cast`. ∎ -/
theorem compUnit₂_hom_eq_theta (h₁ : f₁ ≫ f₁' = 𝟙 a) (h₂ : f₂ ≫ f₂' = 𝟙 b)
    (η₁ : 𝟙 (Horizontal.mk a) ≅ c₁.hatH ≫ d₁.hatH)
    (hη₁ : η₁.hom = thetaHom (Companion.unit a) ((c₁.comp d₁).cast h₁))
    (η₂ : 𝟙 (Horizontal.mk b) ≅ c₂.hatH ≫ d₂.hatH)
    (hη₂ : η₂.hom = thetaHom (Companion.unit b) ((c₂.comp d₂).cast h₂)) :
    (compUnit₂ η₁ η₂).hom =
      thetaHom (Companion.unit a)
        (((c₁.comp c₂).comp (d₂.comp d₁)).cast (comp_comp_comp_eq_id h₁ h₂)) := by
  have h := comp_comp_comp_eq_id h₁ h₂
  have h₆ : f₁' = f₂ ≫ f₂' ≫ f₁' := eq_comp_comp_of_comp_eq_id h₂ f₁'
  have h₅ : 𝟙 b ≫ f₁' = f₂ ≫ f₂' ≫ f₁' := (Category.id_comp f₁').trans h₆
  have h₇ : f₁ ≫ f₂ ≫ f₂' ≫ f₁' = 𝟙 a := by rw [← h₆, h₁]
  have s1 : (leftUnitor d₁.hat).inv =
      thetaHom d₁ (((Companion.unit b).comp d₁).cast (Category.id_comp f₁')) :=
    (theta_unit_left d₁).symm
  have eK : (((c₂.comp d₂).cast h₂).comp d₁).cast h₅ =
      ((c₂.comp d₂).comp d₁).cast (Category.assoc f₂ f₂' f₁') := by
    rw [cast_comp, cast_cast]
  have hK : thetaHom (((Companion.unit b).comp d₁).cast h₅) ((((c₂.comp d₂).cast h₂).comp d₁).cast h₅) =
      thetaHom (((Companion.unit b).comp d₁).cast h₅)
        (((c₂.comp d₂).comp d₁).cast (Category.assoc f₂ f₂' f₁')) :=
    eq_of_heq (thetaHom_congr_right _ eK)
  have eZ : (((Companion.unit b).comp d₁).cast (Category.id_comp f₁')).cast h₆ =
      ((Companion.unit b).comp d₁).cast h₅ := by
    rw [cast_cast]
  have hZ : thetaHom (d₁.cast h₆) ((((Companion.unit b).comp d₁).cast (Category.id_comp f₁')).cast h₆) =
      thetaHom (d₁.cast h₆) (((Companion.unit b).comp d₁).cast h₅) :=
    eq_of_heq (thetaHom_congr_right _ eZ)
  have eL : (c₁.comp (d₁.cast h₆)).cast h₇ = (c₁.comp d₁).cast h₁ := by
    rw [comp_cast, cast_cast]
  have hL : thetaHom ((c₁.comp (d₁.cast h₆)).cast h₇)
        ((((c₁.comp c₂).comp (d₂.comp d₁)).cast (Category.assoc f₁ f₂ (f₂' ≫ f₁'))).cast h₇) =
      thetaHom ((c₁.comp d₁).cast h₁)
        ((((c₁.comp c₂).comp (d₂.comp d₁)).cast (Category.assoc f₁ f₂ (f₂' ≫ f₁'))).cast h₇) :=
    eq_of_heq (thetaHom_congr_left eL _)
  have eR : (((c₁.comp c₂).comp (d₂.comp d₁)).cast (Category.assoc f₁ f₂ (f₂' ≫ f₁'))).cast h₇ =
      ((c₁.comp c₂).comp (d₂.comp d₁)).cast h := by
    rw [cast_cast]
  have hR : thetaHom ((c₁.comp d₁).cast h₁)
        ((((c₁.comp c₂).comp (d₂.comp d₁)).cast (Category.assoc f₁ f₂ (f₂' ≫ f₁'))).cast h₇) =
      thetaHom ((c₁.comp d₁).cast h₁) (((c₁.comp c₂).comp (d₂.comp d₁)).cast h) :=
    eq_of_heq (thetaHom_congr_right _ eR)
  show gcomp η₁.hom
      (gcomp (hcompSq (idSq c₁.hat)
          (gcomp (leftUnitor d₁.hat).inv
            (gcomp (hcompSq η₂.hom (idSq d₁.hat)) (associator c₂.hat d₂.hat d₁.hat).hom)))
        (associator c₁.hat c₂.hat (d₂.hat ⊙ d₁.hat)).inv) = _
  erw [hη₁, hη₂, theta_hcomp_idSq, ← thetaHom_assoc c₂ d₂ d₁, s1,
    ← thetaHom_cast_cast h₅ ((Companion.unit b).comp d₁) (((c₂.comp d₂).cast h₂).comp d₁), hK,
    thetaHom_trans,
    ← thetaHom_cast_cast h₆ d₁ (((Companion.unit b).comp d₁).cast (Category.id_comp f₁')), hZ,
    thetaHom_trans, idSq_hcomp_theta, ← thetaHom_assoc_inv c₁ c₂ (d₂.comp d₁), thetaHom_trans,
    ← thetaHom_cast_cast h₇ (c₁.comp (d₁.cast h₆))
      (((c₁.comp c₂).comp (d₂.comp d₁)).cast (Category.assoc f₁ f₂ (f₂' ≫ f₁'))),
    hL, hR, thetaHom_trans]

/-- **(4), composite counits.** For `s₁ = ĉ₁ : a → b`, `s₂ = ĉ₂ : b → c` with inverses `t₁ = d̂₁`, `t₂ = d̂₂` and
counits `ε₁ : t₁ ⊙ s₁ ≅ U_b`, `ε₂ : t₂ ⊙ s₂ ≅ U_c` that are `θ`'s from the composite structures (cast to
identities) to the unit structures, the composite counit `a · (t₂ ◁ (a⁻¹ · (ε₁ ▷ s₂) · l)) · ε₂ :
(t₂ ⊙ t₁) ⊙ (s₁ ⊙ s₂) ≅ U_c` (`Cattrace.compCounit₂`) is the `θ` from `((d₂.comp d₁).comp (c₁.comp c₂)).cast _` to
the unit structure. **Proof.** Dual to `compUnit₂_hom_eq_theta`, the same chain read from the other end. ∎ -/
theorem compCounit₂_hom_eq_theta (h₁ : f₁' ≫ f₁ = 𝟙 b) (h₂ : f₂' ≫ f₂ = 𝟙 c)
    (ε₁ : d₁.hatH ≫ c₁.hatH ≅ 𝟙 (Horizontal.mk b))
    (hε₁ : ε₁.hom = thetaHom ((d₁.comp c₁).cast h₁) (Companion.unit b))
    (ε₂ : d₂.hatH ≫ c₂.hatH ≅ 𝟙 (Horizontal.mk c))
    (hε₂ : ε₂.hom = thetaHom ((d₂.comp c₂).cast h₂) (Companion.unit c)) :
    (compCounit₂ ε₁ ε₂).hom =
      thetaHom (((d₂.comp d₁).comp (c₁.comp c₂)).cast (comp_comp_comp_eq_id' h₁ h₂))
        (Companion.unit c) := by
  have h := comp_comp_comp_eq_id' h₁ h₂
  have h₈ : f₁' ≫ f₁ ≫ f₂ = f₂ := (eq_comp_comp_of_comp_eq_id h₁ f₂).symm
  have pf : (f₁' ≫ f₁) ≫ f₂ = f₂ := (Category.assoc f₁' f₁ f₂).trans h₈
  have h₉ : f₂' ≫ f₁' ≫ f₁ ≫ f₂ = 𝟙 c := by rw [h₈, h₂]
  have s4 : (leftUnitor c₂.hat).hom =
      thetaHom (((Companion.unit b).comp c₂).cast (Category.id_comp f₂)) c₂ :=
    (thetaHom_unit_left_inv c₂).symm
  have eK : (((d₁.comp c₁).cast h₁).comp c₂).cast (Category.id_comp f₂) =
      ((d₁.comp c₁).comp c₂).cast pf := by
    rw [cast_comp, cast_cast]
  have hK : thetaHom ((((d₁.comp c₁).cast h₁).comp c₂).cast (Category.id_comp f₂)) c₂ =
      thetaHom (((d₁.comp c₁).comp c₂).cast pf) c₂ :=
    eq_of_heq (thetaHom_congr_left eK _)
  have eA : (((d₁.comp c₁).comp c₂).cast (Category.assoc f₁' f₁ f₂)).cast h₈ =
      ((d₁.comp c₁).comp c₂).cast pf := by
    rw [cast_cast]
  have hA : thetaHom ((d₁.comp (c₁.comp c₂)).cast h₈)
        ((((d₁.comp c₁).comp c₂).cast (Category.assoc f₁' f₁ f₂)).cast h₈) =
      thetaHom ((d₁.comp (c₁.comp c₂)).cast h₈) (((d₁.comp c₁).comp c₂).cast pf) :=
    eq_of_heq (thetaHom_congr_right _ eA)
  have eL : (d₂.comp ((d₁.comp (c₁.comp c₂)).cast h₈)).cast h₂ =
      (d₂.comp (d₁.comp (c₁.comp c₂))).cast h₉ := by
    rw [comp_cast, cast_cast]
  have hL : thetaHom ((d₂.comp ((d₁.comp (c₁.comp c₂)).cast h₈)).cast h₂) (Companion.unit c) =
      thetaHom ((d₂.comp (d₁.comp (c₁.comp c₂))).cast h₉) (Companion.unit c) :=
    eq_of_heq (thetaHom_congr_left eL _)
  have eR : (((d₂.comp d₁).comp (c₁.comp c₂)).cast (Category.assoc f₂' f₁' (f₁ ≫ f₂))).cast h₉ =
      ((d₂.comp d₁).comp (c₁.comp c₂)).cast h := by
    rw [cast_cast]
  have hR : thetaHom ((((d₂.comp d₁).comp (c₁.comp c₂)).cast (Category.assoc f₂' f₁' (f₁ ≫ f₂))).cast h₉)
        ((d₂.comp (d₁.comp (c₁.comp c₂))).cast h₉) =
      thetaHom (((d₂.comp d₁).comp (c₁.comp c₂)).cast h) ((d₂.comp (d₁.comp (c₁.comp c₂))).cast h₉) :=
    eq_of_heq (thetaHom_congr_left eR _)
  show gcomp (associator d₂.hat d₁.hat (c₁.hat ⊙ c₂.hat)).hom
      (gcomp (hcompSq (idSq d₂.hat)
          (gcomp (associator d₁.hat c₁.hat c₂.hat).inv
            (gcomp (hcompSq ε₁.hom (idSq c₂.hat)) (leftUnitor c₂.hat).hom)))
        ε₂.hom) = _
  erw [hε₁, hε₂, theta_hcomp_idSq, ← thetaHom_assoc_inv d₁ c₁ c₂, s4,
    ← thetaHom_cast_cast (Category.id_comp f₂) (((d₁.comp c₁).cast h₁).comp c₂) ((Companion.unit b).comp c₂),
    thetaHom_trans, hK,
    ← thetaHom_cast_cast h₈ (d₁.comp (c₁.comp c₂)) (((d₁.comp c₁).comp c₂).cast (Category.assoc f₁' f₁ f₂)),
    hA, thetaHom_trans, idSq_hcomp_theta,
    ← thetaHom_cast_cast h₂ (d₂.comp ((d₁.comp (c₁.comp c₂)).cast h₈)) (d₂.comp c₂), thetaHom_trans, hL,
    ← thetaHom_assoc d₂ d₁ (c₁.comp c₂),
    ← thetaHom_cast_cast h₉ (((d₂.comp d₁).comp (c₁.comp c₂)).cast (Category.assoc f₂' f₁' (f₁ ≫ f₂)))
      (d₂.comp (d₁.comp (c₁.comp c₂))),
    hR, thetaHom_trans]

end Composites

section FullReversal

variable {X Y : D₀} {fF fG : X ⟶ Y} {fF' fG' : Y ⟶ X}
  (cF : Companion fF) (cG : Companion fG) (cF' : Companion fF') (cG' : Companion fG')

omit [DoubleCategory.{w₁, v₁'} D₀] in
/-- Two adjoint inverses of equal morphisms are equal: `fF' = fG'` from `fF' ≫ fF = 𝟙`, `fG ≫ fG' = 𝟙`,
`fF = fG` (the vertical equation along which the full reversal casts). -/
theorem inv_eq_inv_of_eq (hF : fF' ≫ fF = 𝟙 Y) (hG : fG ≫ fG' = 𝟙 X) (hFG : fF = fG) : fF' = fG' := by
  rw [← Category.comp_id fF', ← hG, ← Category.assoc, ← hFG, hF, Category.id_comp]

/-- **(4), the full reversal.** For `Γ : F ≅ G` between companion 1-cells `F = ĉ_F`, `G = ĉ_G` of equal vertical
morphisms, the `θ` from `cF` (cast) to `cG`, with adjoint inverses `F' = ĉ_{F'}`, `G' = ĉ_{G'}`, a counit
`ε_F : F' ⊙ F ≅ U_Y` and a unit `η_G : U_X ≅ G ⊙ G'` that are `θ`'s, the full reversal
`Γ^• = r⁻¹ · (F' ◁ η_G) · a⁻¹ · ((F' ◁ Γ⁻¹) ▷ G') · (ε_F ▷ G') · l : F' ≅ G'` (`Cattrace.fullMate`; Stay's `π^•`,
`R^•`, `S^•`, the node's "full reversal") is `θ` from `cF'` (cast along `f_{F'} = f_{G'}`) to `cG'`.

**Proof.** `r⁻¹ = θ_{cF', (cF'.comp U).cast _}` (Lemma 3.15); `F' ◁ η_G = θ_{cF'.comp U, cF'.comp K_G}`;
`a⁻¹ = θ_{cF'.comp (cG.comp cG'), ((cF'.comp cG).comp cG').cast _}`; `Γ⁻¹ = θ_{cG, cF.cast _}` (Lemma 3.11 with 3.10),
so `(F' ◁ Γ⁻¹) ▷ G' = θ_{(cF'.comp cG).comp cG', (cF'.comp (cF.cast _)).comp cG'}` (Lemma 3.14 twice);
`ε_F ▷ G' = θ_{K_F.comp cG', U.comp cG'}`; `l = θ_{(U.comp cG').cast _, cG'}`; all casts to the source (the
cast inside `cF'.comp (cF.cast _)` moves out by `comp_cast`) and six applications of Lemma 3.11. ∎ -/
theorem fullMate_hom_eq_theta (hF : fF' ≫ fF = 𝟙 Y) (hG : fG ≫ fG' = 𝟙 X) (hFG : fF = fG)
    (εF : cF'.hatH ≫ cF.hatH ≅ 𝟙 (Horizontal.mk Y))
    (hε : εF.hom = thetaHom ((cF'.comp cF).cast hF) (Companion.unit Y))
    (ηG : 𝟙 (Horizontal.mk X) ≅ cG.hatH ≫ cG'.hatH)
    (hη : ηG.hom = thetaHom (Companion.unit X) ((cG.comp cG').cast hG))
    (Γ : cF.hatH ≅ cG.hatH) (hΓ : Γ.hom = thetaHom (cF.cast hFG) cG) :
    (fullMate εF ηG Γ).hom = thetaHom (cF'.cast (inv_eq_inv_of_eq hF hG hFG)) cG' := by
  have h : fF' = fG' := inv_eq_inv_of_eq hF hG hFG
  have h₇ : fF' ≫ 𝟙 X = fG' := (Category.comp_id fF').trans h
  have h₆ : fF' ≫ fG ≫ fG' = fG' := by rw [← Category.assoc, ← hFG, hF, Category.id_comp]
  have h₅ : (fF' ≫ fG) ≫ fG' = fG' := (Category.assoc fF' fG fG').trans h₆
  have pf5 : (fF' ≫ fF) ≫ fG' = fG' := by rw [hF, Category.id_comp]
  have hΓinv : Γ.inv = thetaHom cG (cF.cast hFG) :=
    Iso.inv_ext (by rw [hΓ]; exact thetaHom_hom_inv_id _ _)
  have s1 : (rightUnitor cF'.hat).inv =
      thetaHom cF' ((cF'.comp (Companion.unit X)).cast (Category.comp_id fF')) :=
    (theta_unit_right cF').symm
  have s6 : (leftUnitor cG'.hat).hom =
      thetaHom (((Companion.unit Y).comp cG').cast (Category.id_comp fG')) cG' :=
    (thetaHom_unit_left_inv cG').symm
  have eK5 : (((cF'.comp cF).cast hF).comp cG').cast (Category.id_comp fG') =
      ((cF'.comp cF).comp cG').cast pf5 := by
    rw [cast_comp, cast_cast]
  have hK5 : thetaHom ((((cF'.comp cF).cast hF).comp cG').cast (Category.id_comp fG')) cG' =
      thetaHom (((cF'.comp cF).comp cG').cast pf5) cG' :=
    eq_of_heq (thetaHom_congr_left eK5 _)
  have eK4 : ((cF'.comp (cF.cast hFG)).comp cG').cast h₅ = ((cF'.comp cF).comp cG').cast pf5 := by
    rw [comp_cast, cast_comp, cast_cast]
  have hK4 : thetaHom (((cF'.comp cG).comp cG').cast h₅) (((cF'.comp (cF.cast hFG)).comp cG').cast h₅) =
      thetaHom (((cF'.comp cG).comp cG').cast h₅) (((cF'.comp cF).comp cG').cast pf5) :=
    eq_of_heq (thetaHom_congr_right _ eK4)
  have eA : (((cF'.comp cG).comp cG').cast (Category.assoc fF' fG fG')).cast h₆ =
      ((cF'.comp cG).comp cG').cast h₅ := by
    rw [cast_cast]
  have hA : thetaHom ((cF'.comp (cG.comp cG')).cast h₆)
        ((((cF'.comp cG).comp cG').cast (Category.assoc fF' fG fG')).cast h₆) =
      thetaHom ((cF'.comp (cG.comp cG')).cast h₆) (((cF'.comp cG).comp cG').cast h₅) :=
    eq_of_heq (thetaHom_congr_right _ eA)
  have eK2 : (cF'.comp ((cG.comp cG').cast hG)).cast h₇ = (cF'.comp (cG.comp cG')).cast h₆ := by
    rw [comp_cast, cast_cast]
  have hK2 : thetaHom ((cF'.comp (Companion.unit X)).cast h₇) ((cF'.comp ((cG.comp cG').cast hG)).cast h₇) =
      thetaHom ((cF'.comp (Companion.unit X)).cast h₇) ((cF'.comp (cG.comp cG')).cast h₆) :=
    eq_of_heq (thetaHom_congr_right _ eK2)
  have eZ : ((cF'.comp (Companion.unit X)).cast (Category.comp_id fF')).cast h =
      (cF'.comp (Companion.unit X)).cast h₇ := by
    rw [cast_cast]
  have hZ : thetaHom (cF'.cast h) (((cF'.comp (Companion.unit X)).cast (Category.comp_id fF')).cast h) =
      thetaHom (cF'.cast h) ((cF'.comp (Companion.unit X)).cast h₇) :=
    eq_of_heq (thetaHom_congr_right _ eZ)
  show gcomp (rightUnitor cF'.hat).inv
      (gcomp (hcompSq (idSq cF'.hat) ηG.hom)
        (gcomp (associator cF'.hat cG.hat cG'.hat).inv
          (gcomp (hcompSq (hcompSq (idSq cF'.hat) Γ.inv) (idSq cG'.hat))
            (gcomp (hcompSq εF.hom (idSq cG'.hat)) (leftUnitor cG'.hat).hom)))) = _
  erw [hη, hΓinv, hε, idSq_hcomp_theta, idSq_hcomp_theta, theta_hcomp_idSq, theta_hcomp_idSq,
    ← thetaHom_assoc_inv cF' cG cG', s1, s6,
    ← thetaHom_cast_cast (Category.id_comp fG') (((cF'.comp cF).cast hF).comp cG') ((Companion.unit Y).comp cG'),
    thetaHom_trans, hK5,
    ← thetaHom_cast_cast h₅ ((cF'.comp cG).comp cG') ((cF'.comp (cF.cast hFG)).comp cG'), hK4, thetaHom_trans,
    ← thetaHom_cast_cast h₆ (cF'.comp (cG.comp cG')) (((cF'.comp cG).comp cG').cast (Category.assoc fF' fG fG')),
    hA, thetaHom_trans,
    ← thetaHom_cast_cast h₇ (cF'.comp (Companion.unit X)) (cF'.comp ((cG.comp cG').cast hG)), hK2,
    thetaHom_trans,
    ← thetaHom_cast_cast h cF' ((cF'.comp (Companion.unit X)).cast (Category.comp_id fF')), hZ, thetaHom_trans]

end FullReversal

end Companion

end Cattrace.DoubleCategory
