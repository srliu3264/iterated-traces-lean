import Cattrace.DoubleCategory.HatChangeOfCompanions
import Cattrace.DoubleCategory.HorizontalMap
import Cattrace.DoubleCategory.CompanionUnit
import Cattrace.DoubleCategory.Fibrant
import Cattrace.DoubleCategory.Theta
import Cattrace.DoubleCategory.CompanionTransportFunctorial
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# The cast bookkeeping of hat cells and companion structures

DAG node `lem_hat_cell_kit`: the five facts written inline in the proofs of
`Cattrace.DoubleCategory.Hat` (Shulman's Theorem 4.6, stage 3, 2026-11-12: `h2`, `hc`, `hcast`, `eθ`
of `hatId_naturality`, `hatUnit_naturality`, `hatCounit_naturality`, `hatComp_id_left/right`,
`hatComp_assoc`) and the cast-along-`rfl` step of `HatWhisker.chi_assoc`, lifted to named lemmas in one
module, for `lem_hat_coherence` (ii), the θ-chains and modification axioms of `shulman_symmetric_5_1`
(G3's analysis `lean/.sandbox/G3/stage3_hat/G4_5_1_ANSWERS.md` §3), and for `Hat.lean` itself, which may
import this module and drop its inline copies. The module stays below `Hat` in the import order: it
imports `HatChangeOfCompanions` for `Transformation.hatCell`, not `Hat`.

Let `D`, `E` be double categories, `F G : D → E` double functors, `α β : F ⇒ G` transformations, and
`hatCell α c M` the hat cell of `α` at `M : A ⇸ B` in a family `c` of companion structures on its
components (`lem_hat_change_of_companions`).

1. `Transformation.hatCell_id_unit`: the naturality 2-cell of the identity pseudonatural
   transformation `1_{H(F)}` at `M`, `r_{F M}` then `l_{F M}⁻¹` (Mathlib's `StrongTrans.id`), is the
   hat cell of the identity transformation `1_F` in the unit structures `(U_{F A}, 1, 1)` of Lemma
   3.12 (`Companion.unit`).
2. `Transformation.hatCell_cast`: for `h : α = β`, the hat cell of `β` in the family `c` transported
   along the components of `h` (`Companion.cast`) is the hat cell of `α` in `c`.
3. `Companion.thetaHom_cast_cast`: `θ_{c.cast p, c'.cast p} = θ_{c, c'}` (Lemma 3.8) for `p : f = g`.
4. `Companion.eqToHom_hat_app'`/`eqToHom_hat_app`: for a dependent family `c : ∀ k : X ⟶ Y, Companion k`
   (the chosen companions of a fibrant `E` in the unprimed form) and `p : f = g`, the transport
   `eqToHom : (c f).hat ⟶ (c g).hat` of `H(E)` is `θ_{(c f).cast p, c g}`.
5. `Companion.cast_cast`, `Companion.cast_rfl`: `(c.cast p).cast q = c.cast (p.trans q)` and
   `c.cast rfl = c` (`Companion.cast` is defined without `Eq.rec`, so the two sides differ as terms and
   agree as structures: `Companion.ext` of `lem_companion_transport_functorial`).

All proofs are by `subst` on the equation and `vcomp_id` on the identity squares that `Companion.cast`
inserts, plus `thetaHom_self` (Lemma 3.10) for (4) and the naturality of `l` for (1). Fibrancy is used
only in the unprimed form of (4). Conventions as in `Basic`, `Companion`, `Theta`, `Hat`: inside
`namespace Companion` the horizontal unit is written `DoubleCategoryStruct.unit` (`Companion.unit` is
Lemma 3.12's structure); inside `namespace Transformation` the vertical composite of squares is
`DoubleCategoryStruct.vcomp`.
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

namespace Companion

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]

/-- **(5)** Casting twice is casting once: `(c.cast p).cast q = c.cast (p.trans q)` (node
`lem_hat_cell_kit` (5)); the squares of the two sides are `ε` then `1` then `1` and `ε` then `1`
(`Companion.ext`, `vcomp_id`). The cast-along-`rfl` step of `HatWhisker.chi_assoc`. -/
theorem cast_cast {A B : D₀} {f g h : A ⟶ B} (p : f = g) (q : g = h) (c : Companion f) :
    (c.cast p).cast q = c.cast (p.trans q) := by
  subst p q
  refine Companion.ext rfl (heq_of_eq ?_) (heq_of_eq ?_)
  · show vcomp (vcomp c.ε (idSq (DoubleCategoryStruct.unit B)) _ _) (idSq (DoubleCategoryStruct.unit B))
        _ _ = vcomp c.ε (idSq (DoubleCategoryStruct.unit B)) _ _
    rw [DoubleCategory.vcomp_id (vcomp c.ε (idSq (DoubleCategoryStruct.unit B)) _ _)]
  · show vcomp (vcomp c.η (idSq c.hat) _ _) (idSq c.hat) _ _ = vcomp c.η (idSq c.hat) _ _
    rw [DoubleCategory.vcomp_id (vcomp c.η (idSq c.hat) _ _)]

/-- **(5)** Casting along `rfl` is the identity: `c.cast rfl = c` (node `lem_hat_cell_kit` (5)):
`ε` then `1 = ε`, `η` then `1 = η` (`Companion.ext`, `vcomp_id`). -/
theorem cast_rfl {A B : D₀} {f : A ⟶ B} (c : Companion f) : c.cast rfl = c :=
  Companion.ext rfl (heq_of_eq (DoubleCategory.vcomp_id c.ε)) (heq_of_eq (DoubleCategory.vcomp_id c.η))

/-- **(3)** `θ` is invariant under the transport of both structures along one equation:
`θ_{c.cast p, c'.cast p} = θ_{c, c'}` (node `lem_hat_cell_kit` (3); the `hcast` of
`Hat.hatComp_id_left/right`, `hatComp_assoc`). After `subst`, Lemma 3.8's formula reads
`l⁻¹` then `((η'` then `1) ⊙ₘ (ε` then `1))` then `r`, and `vcomp_id` twice gives `θ_{c,c'}`. -/
theorem thetaHom_cast_cast {A B : D₀} {f g : A ⟶ B} (p : f = g) (c c' : Companion f) :
    thetaHom (c.cast p) (c'.cast p) = thetaHom c c' := by
  subst p
  show gcomp (gcomp (leftUnitor c.hat).inv
      (hcompSq (DoubleCategoryStruct.vcomp c'.η (idSq c'.hat) _ _)
        (DoubleCategoryStruct.vcomp c.ε (idSq (DoubleCategoryStruct.unit B)) _ _)))
      (rightUnitor c'.hat).hom =
    gcomp (gcomp (leftUnitor c.hat).inv (hcompSq c'.η c.ε)) (rightUnitor c'.hat).hom
  rw [DoubleCategory.vcomp_id, DoubleCategory.vcomp_id]

/-- **(4), dependent-family form.** For a family `c : ∀ k : X ⟶ Y, Companion k` and `p : f = g`, the
transport `eqToHom : (c f).hat ⟶ (c g).hat` along the equal 1-cells, in `H(D)`, is the canonical
isomorphism `θ_{(c f).cast p, c g}` (node `lem_hat_cell_kit` (4); the `eθ` of `Hat.hatComp_id_left/right`,
`hatComp_assoc`). After `subst`, `eqToHom rfl = 𝟙 = 1_{ĉ}` and `θ_{c.cast rfl, c} = θ_{c,c} = 1` (`vcomp_id`,
`thetaHom_self`, Lemma 3.10). -/
theorem eqToHom_hat_app' {X Y : D₀} (c : ∀ k : X ⟶ Y, Companion k) (f g : X ⟶ Y) (p : f = g) :
    (eqToHom (congrArg (fun k : X ⟶ Y => (c k).hat) p) :
        ((c f).hat : (⟨X⟩ : Horizontal D₀) ⟶ ⟨Y⟩) ⟶ (c g).hat) =
      thetaHom ((c f).cast p) (c g) := by
  subst p
  show idSq (c f).hat =
    gcomp (gcomp (leftUnitor (c f).hat).inv (hcompSq (c f).η
      (DoubleCategoryStruct.vcomp (c f).ε (idSq (DoubleCategoryStruct.unit Y)) _ _)))
      (rightUnitor (c f).hat).hom
  rw [DoubleCategory.vcomp_id]
  exact (thetaHom_self (c f)).symm

/-- **(4)** In a fibrant double category with chosen companions, for `p : f = g` the transport
`eqToHom : (chosen f).hat ⟶ (chosen g).hat` of `H(D)` is `θ_{(chosen f).cast p, chosen g}`
(node `lem_hat_cell_kit` (4)); `eqToHom_hat_app'` at the chosen companions. -/
theorem eqToHom_hat_app [Fibrant.{w₁, v₁', v₁, u₁} D₀] {X Y : D₀} (f g : X ⟶ Y) (p : f = g) :
    (eqToHom (congrArg (fun k : X ⟶ Y => (Fibrant.companion k).hat) p) :
        ((Fibrant.companion f).hat : (⟨X⟩ : Horizontal D₀) ⟶ ⟨Y⟩) ⟶ (Fibrant.companion g).hat) =
      thetaHom ((Fibrant.companion f).cast p) (Fibrant.companion g) :=
  eqToHom_hat_app' (fun k => Fibrant.companion k) f g p

end Companion

namespace Transformation

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]

/-- **(1)** The naturality 2-cell of the identity pseudonatural transformation `1_{H(F)}` at `M`,
`r_{F M}` then `l_{F M}⁻¹ : F M ⊙ U_{F B} ⇒ U_{F A} ⊙ F M` (Mathlib's `StrongTrans.id`), is the hat cell of
the identity transformation `1_F` in the unit structures `(U_{F A}, 1, 1)` of Lemma 3.12 (node
`lem_hat_cell_kit` (1); the `h2` of `Hat.hatId_naturality`, `hatUnit_naturality`,
`hatCounit_naturality`). The hat cell unfolds to `l⁻¹` then `(U_{1} ⊙ₘ (1_{F M} ⊙ₘ U_{1}))` then
`(1 ⊙ₘ r)`, the unit squares of the identity transformation are identity squares (`unitSq_id`,
`hcompSq_id`, `id_gcomp`), and `r` then `l⁻¹ = l⁻¹` then `(U ◁ r)` is the naturality of `l` at `r`
(`Bicategory.leftUnitor_inv_naturality` in `H(E)`). -/
theorem hatCell_id_unit (F : DoubleFunctor D₀ E₀) {A B : D₀} (M : Hor A B) :
    ((Pseudofunctor.StrongTrans.id (Horizontal.map F)).naturality (a := ⟨A⟩) (b := ⟨B⟩) M).hom =
      (𝟙 F : Transformation F F).hatCell (fun A => Companion.unit (F.obj A)) M := by
  show (Bicategory.rightUnitor (B := Horizontal E₀) (a := ⟨F.obj A⟩) (b := ⟨F.obj B⟩)
        (F.mapHor M)).hom ≫
      (Bicategory.leftUnitor (B := Horizontal E₀) (a := ⟨F.obj A⟩) (b := ⟨F.obj B⟩)
        (F.mapHor M)).inv =
    gcomp (leftUnitor (F.mapHor M ⊙ DoubleCategoryStruct.unit (F.obj B))).inv
      (gcomp (hcompSq (unitSq (𝟙 (F.obj A)))
          (hcompSq (idSq (F.mapHor M)) (unitSq (𝟙 (F.obj B)))))
        (hcompSq (idSq (DoubleCategoryStruct.unit (F.obj A))) (rightUnitor (F.mapHor M)).hom))
  rw [DoubleCategory.unitSq_id, DoubleCategory.unitSq_id, DoubleCategory.hcompSq_id,
    DoubleCategory.hcompSq_id, id_gcomp]
  exact Bicategory.leftUnitor_inv_naturality
    (Bicategory.rightUnitor (B := Horizontal E₀) (a := ⟨F.obj A⟩) (b := ⟨F.obj B⟩) (F.mapHor M)).hom

/-- **(2)** The hat cell transported along an equation of transformations: for `h : α = β` and a family
`c` on the components of `α`, the hat cell of `β` in the family `A ↦ (c A).cast h_A` (`h_A` the
component of `h`) is the hat cell of `α` in `c` (node `lem_hat_cell_kit` (2); the `hc` of
`Hat.hatUnit_naturality`/`hatCounit_naturality`, there with `β = 𝟙 F`). After `subst`, the squares of
the cast family are `η` then `1` and `ε` then `1` (`Companion.cast`), removed by `vcomp_id`. -/
theorem hatCell_cast {F G : DoubleFunctor D₀ E₀} (α β : Transformation F G) (h : α = β)
    (c : ∀ A, Companion (α.app A)) {A B : D₀} (M : Hor A B) :
    β.hatCell (fun A => (c A).cast (congrArg (fun t : Transformation F G => t.app A) h)) M =
      α.hatCell c M := by
  subst h
  show gcomp _ (gcomp (hcompSq (DoubleCategoryStruct.vcomp (c A).η (idSq _) _ _)
    (hcompSq _ (DoubleCategoryStruct.vcomp (c B).ε (idSq _) _ _))) _) = _
  rw [DoubleCategory.vcomp_id, DoubleCategory.vcomp_id]
  rfl

end Transformation

end Cattrace.DoubleCategory
