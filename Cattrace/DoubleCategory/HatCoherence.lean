import Cattrace.DoubleCategory.HatIndependence
import Cattrace.DoubleCategory.HatWhisker
import Cattrace.DoubleCategory.HatNaturality
import Cattrace.DoubleCategory.ThetaConjoint
import Cattrace.DoubleCategory.ProdCompanion
import Cattrace.DoubleCategory.ProdTheta
import Cattrace.DoubleCategory.ThetaFunctorConstraints
import Cattrace.DoubleCategory.CompanionTransportFunctorial
import Cattrace.DoubleCategory.ThetaTensor
import Cattrace.DoubleCategory.ThetaMap
import Cattrace.Bicategory.NaturalTransformation.Prod

/-!
# The coherence lemma behind Theorem 5.1: hats of syntactic companion families, the θ-modification
# along an equation of transformations, and its uniqueness

DAG node `lem_hat_coherence`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), the argument of
the proof of Theorem 5.1, lines 1692-1737 ("both sides of this pentagon in `H(D)` are companions of the
corresponding sides of the pentagon in `D₀` … we have an isomorphism `θ` between the two sides … That
`π` is in fact a modification follows from Lemma 4.8 … every 2-cell in these diagrams is a `θ`
isomorphism … each pasting diagram is also a `θ` isomorphism … The uniqueness of `θ` then implies that
the three equations hold") and 1775-1778, 1795-1822, stated as a lemma, componentwise, for ARBITRARY
families of companion structures (the node, restated 2026-11-13 on G3 DS's analysis
`lean/.sandbox/G3/stage3_hat/G4_5_1_ANSWERS.md`).

Let `D` be a double category, `E` a fibrant double category with chosen companions and conjoints
(`Cattrace.DoubleCategory.Fibrant`), `F, G : D → E` double functors, `H(F) : H(D) → H(E)` the
pseudofunctor of Theorem 4.1 (`Horizontal.map F`), and `hatOf e c : H(F) ⇒ H(G)` the hat of Theorem 4.6
(i) of an invertible transformation `e : F ≅ G` formed with ANY family `c` of companion structures on
the components `e_A` (`Cattrace.DoubleCategory.Hat`): components `(c A).hat`, naturality 2-cells the
hat cells `hatCell e.hom c M` of Lemma 4.8 (`Cattrace.DoubleCategory.HatChangeOfCompanions`).

## The node's two clauses and what is stated here

**Syntactic families and hat-expressible transformations** (the node's grammar: chosen | c20 | unit |
comp | map | reindex | prod, and hat | vcomp | id | post | pre | prod) are not an inductive type here (the
node's route (D), step 7): Theorem 5.1 instantiates finitely many of them, each a named structure. The
universal part of the node — what holds for EVERY pair of families — is what this module states.

**(i) Identification, componentwise.** Every hat-expressible `P` has literally the components and the
naturality 2-cells of `hatOf p (syn P)`. Per constructor this is a landed `rfl` or cell lemma, cited:
(hat) `hatOf_app`, `hatOf_naturality_hom` (`Hat`); (vcomp) `hatCell_vcomp'` (`HatComp`,
`lem_hat_comp_structures`), restated at the level of `hatOf` as `vcomp_hatOf_app` and
`vcomp_hatOf_naturality_hom` below; (id) `hatCell_id_unit` of `lem_hat_cell_kit`
(`Cattrace.DoubleCategory.HatCellKit`, G3, not yet landed); (post) `hatCell_whiskerRight`,
`postcomp_hat_app`, `postcomp_hat_naturality_hom` (`HatWhisker`, Theorem 4.9 (a)), restated for an
arbitrary family as `postcomp_hatOf_app`, `postcomp_hatOf_naturality_hom` below; (pre)
`hatCell_whiskerLeft`, `precomp_hat_app`, `precomp_hatOf_naturality_hom` (`HatWhisker`, 4.9 (b));
(prod) NEW here, the `rfl` lemma the library did not name: `hatCell_pair` (the hat cell of the paired
transformation `(α ∘ π₁, β ∘ π₂)` in the pair family `Companion.prod` is the pair of the hat cells),
`hatOf_prodIso_app`, `hatOf_prodIso_naturality_hom` (through `ofProd : H(D') × H(D'') → H(D' × D'')` of
`Prod.lean`, Theorem 4.1 (P1)), and `prod_hatOf_app`, `prod_hatOf_naturality_hom` (the product of
pseudonatural transformations `StrongTrans.prod` of `def_pseudonatural_transformation_prod` against
them, through `toProd`). The pseudofunctors are not identified (`Horizontal.map_prod` does not enter):
the equalities are between 1-cells and 2-cells of `H(E)` at each object and each 1-cell.

**(ii) The θ clause, componentwise.** For `e₁ e₂ : F ≅ G`, `h : e₁ = e₂` (the pentagon, a unit law, a
hexagon or `s^{sw}` then `s = 1` of `D`, as an equation of invertible transformations) and ARBITRARY
families `c₁` on `e₁`, `c₂` on `e₂`:
* `hatThetaModificationCast h c₁ c₂ : hatOf e₁ c₁ ≅ hatOf e₂ c₂`, the invertible modification `Θ` with
  components `Θ_A = θ_{(c₁ A).cast h_A, c₂ A}` (`hatThetaModificationCast_hom_app`, `rfl`), the canonical
  `θ` of Lemma 3.8 between the two structures with THE CAST ON THE SOURCE (the convention of every
  landed θ-statement: `theta_cast_eq`, `thetaHom_assoc`, `hat_naturality_eq_theta`); its modification
  axiom at a GENERAL 1-cell `M`, companion or not, is `hatThetaModificationCast_naturality` ((ii-b):
  `hatCell_cast` of `lem_hat_cell_kit`, then `hat_theta_modification_eq'` of Lemma 4.8 (A) at the cast
  family — two applications of (C1), no Lemma 4.10, no companion 1-cells). At `h = rfl` it is the
  landed `hatThetaModification` (`hatThetaModificationCast_rfl`).
* (ii-a) In a fibrant `E`: the transport `eqToHom (congrArg hat h) : ê₁ ⇒ ê₂` has components
  `θ_{(chosen e₁_A).cast h_A, chosen e₂_A}` (`hat_eqToHom_app`; `eqToHom_hat_app` of `lem_hat_cell_kit`),
  and `κ_{P₁}` then the transport then `κ_{P₂}⁻¹` — with `κ_P = hatThetaModification p (syn P) chosen`
  of Lemma 4.8 (A), components `θ_{syn P A, chosen}` (`hatThetaModification_hom_app`) — has components
  `Θ_A` (`hatThetaModification_eqToHom_app`: `thetaHom_cast_cast` of the kit and `thetaHom_trans`,
  Lemma 3.11, twice), so that `Θ = κ₁ ≪≫ eqToIso ≪≫ κ₂⁻¹` (`hatThetaModificationCast_eq_trans`).
* (ii-c) Closure and uniqueness: a 2-cell `Γ : hatOf e₁ c₁ ⟶ hatOf e₂ c₂` whose components are the
  `θ`'s is `Θ` (`hatThetaModificationCast_hom_ext`, `Modification.ext`), and so is one whose components
  satisfy Shulman's characterization (3.9) of `θ` (`hatThetaModificationCast_hom_unique`,
  `thetaHom_unique` of Lemma 3.8). That every generating 2-cell of the node has θ-components is, per
  generator: the κ's (`hatThetaModification_hom_app`, landed) and transports (`hat_eqToHom_app`, here);
  the unit and counit of the hat adjoint equivalence `ê ⊣ ě` of Theorem 4.6 (iii) (`hatUnit_hom_app`,
  `hatCounit_hom_app`, here, `rfl` from `Companion.adjEquiv`'s unit and counit, which Lemma 3.21
  identifies with Shulman's by `adjUnit_eq_theta`, `adjCounit_eq_theta`; there the cast sits on the
  composite structure, `hatCheckCompanion`, as `CompanionAdjunction` states it); the functoriality
  constraints of 4.6 (iv) (`hatComp_hom_app`, `hatId_hom_app`, here, `rfl` from `hatCompApp`,
  `hatIdApp`); the whiskering constraints of Theorem 4.9 (`chi_hom_app`, `chiPostOf_hom_app`,
  `chiPost_hom_app`, `chiTensor_hom_app`, `chi_unit_left`, `chi_unit_right`, landed in `HatWhisker`).
  Closure under vertical composition is `thetaHom_trans` once the casts are pushed to the source
  (`Companion.cast_cast`, `thetaHom_cast_cast` of the kit), under inversion `thetaHom_hom_inv_id`, under
  whiskering by hats Lemma 3.14 (`theta_hcomp_idSq`, `idSq_hcomp_theta`), under the associators and
  unitors of the composition of transformations `thetaHom_assoc` (`lem_theta_assoc_associator`) and
  `theta_unit_left/right` (Lemma 3.15): these are the landed lemmas and are not restated. The same
  closure for the 2-cells of `H(E)` at companion 1-cells, which the twelve coherence axioms of Theorem
  5.1 paste together, is `lem_theta_assoc` (B), with `hat_naturality_hom_eq_theta` (Lemma 4.10) and
  `CompanionTransportFunctorial.map_tensor*` supplying the cells of hats at companions.

## Conventions

As in `Cattrace.DoubleCategory.Hat`: an invertible transformation is an isomorphism `e : F ≅ G` of
`DoubleFunctor D₀ E₀`; `h : e₁ = e₂` is an equation of such isomorphisms (from `Iso.ext` for an equation
of their `hom`s), with components `hom_app_congr h A : e₁.hom.app A = e₂.hom.app A`; `Companion.cast p c`
transports a structure along `p : f = g` (`Cattrace.DoubleCategory.Companion`); the bicategory of
pseudofunctors is Mathlib's scoped instance (`open scoped Pseudofunctor.StrongTrans`), a modification
`m : η ⟶ θ` has components `m.as.app a`, and `homCategory.ext` is `Modification.ext`. Diagrammatic
order and Mathlib's directions throughout. Inside `namespace Transformation` the vertical composite of
squares is written `DoubleCategoryStruct.vcomp` and the horizontal unit `DoubleCategoryStruct.unit`.

## The kit

The three facts of `lem_hat_cell_kit` this module uses — `hatCell_cast` (transport of the hat cell
along `h`), `eqToHom_hat_app` (the component of the transport is a `θ` with the cast on the source) and
`thetaHom_cast_cast` (`θ_{c.cast p, c'.cast p} = θ_{c, c'}`) — are proved in G3's sandbox
(`Cattrace.DoubleCategory.HatCellKit`) and not yet landed, so they are re-proved inline here as `have`s
(the pattern of `Hat.hatUnit_naturality`'s `hc` and `hatComp_assoc`'s `eθ`, `hcast`: `subst`, then
`vcomp_id` on the identity squares `Companion.cast` inserts), named in the proofs after the kit lemma
each stands for; when the kit has landed, each `have` is one `exact` of the kit lemma. The module has
no `sorry`.
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂ w₃ v₃' v₃ u₃ w₄ v₄' v₄ u₄

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

namespace Transformation

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]
  {F G K : DoubleFunctor D₀ E₀}

/-! ### (ii) The θ-modification along an equation of transformations, for arbitrary families -/

section Cast

/-- The component at `A` of an equation `h : e₁ = e₂` of invertible transformations:
`h_A : e₁_A = e₂_A`, the equation along which the node's casts are taken (`(c₁ A).cast h_A`). -/
theorem hom_app_congr {e₁ e₂ : F ≅ G} (h : e₁ = e₂) (A : D₀) : e₁.hom.app A = e₂.hom.app A :=
  congrArg (fun e : F ≅ G => e.hom.app A) h

variable {e₁ e₂ : F ≅ G} (h : e₁ = e₂) (c₁ : ∀ A, Companion (e₁.hom.app A))
  (c₂ : ∀ A, Companion (e₂.hom.app A))

/-- **(ii-b), the modification axiom at a general 1-cell `M`** (the node's step 4). For `h : e₁ = e₂`
and ARBITRARY families `c₁` on `e₁`, `c₂` on `e₂`, the family `Θ_A := θ_{(c₁ A).cast h_A, c₂ A}` (Lemma
3.8, the cast on the source) satisfies Mathlib's `Modification.naturality` between `hatOf e₁ c₁` and
`hatOf e₂ c₂` at every 1-cell `M : a ⟶ b` of `H(D)`, companion or not:
`F M ◁ Θ_b` then `(hatOf e₂ c₂)_M = (hatOf e₁ c₁)_M` then `Θ_a ▷ G M`.

**Proof.** The naturality 2-cell of `hatOf e₁ c₁` at `M` is the hat cell `hatCell e₁ c₁ M`, which is the
hat cell of `e₂` in the transported family `A ↦ (c₁ A).cast h_A` (`hatCell_cast` of `lem_hat_cell_kit`:
`subst h`, then the identity squares of the casts cancel by `vcomp_id`); so the equation is Lemma 4.8
(A) for the ONE transformation `e₂` and the two families `(c₁ _).cast h_ _` and `c₂`,
`hat_theta_modification_eq'` of `lem_hat_change_of_companions`: two applications of (C1), at `a` and at
`b`. No Lemma 4.10 and no companion 1-cells are used. -/
theorem hatThetaModificationCast_naturality {a b : Horizontal D₀} (M : a ⟶ b) :
    (Horizontal.map F).map M ◁
          Companion.thetaHom ((c₁ b.as).cast (hom_app_congr h b.as)) (c₂ b.as) ≫
        ((hatOf e₂ c₂).naturality M).hom =
      ((hatOf e₁ c₁).naturality M).hom ≫
        Companion.thetaHom ((c₁ a.as).cast (hom_app_congr h a.as)) (c₂ a.as) ▷
          (Horizontal.map G).map M := by
  -- `hatCell_cast` (lem_hat_cell_kit (2)), for an equation of isomorphisms
  have hatCell_cast : e₂.hom.hatCell (fun A => (c₁ A).cast (hom_app_congr h A)) M =
      e₁.hom.hatCell c₁ M := by
    subst h
    show gcomp _ (gcomp (hcompSq (DoubleCategoryStruct.vcomp (c₁ a.as).η (idSq _) _ _)
      (hcompSq _ (DoubleCategoryStruct.vcomp (c₁ b.as).ε (idSq _) _ _))) _) = _
    rw [DoubleCategory.vcomp_id, DoubleCategory.vcomp_id]
    rfl
  rw [hatOf_naturality_hom, hatOf_naturality_hom, ← hatCell_cast]
  exact e₂.hom.hat_theta_modification_eq' (fun A => (c₁ A).cast (hom_app_congr h A)) c₂ M

/-- **The θ-modification along `h : e₁ = e₂`, for arbitrary families** (the node's (ii), the universal
part of its route (D), step 7). The invertible modification `Θ : hatOf e₁ c₁ ≅ hatOf e₂ c₂` (an
isomorphism of the hom-category of the bicategory of pseudofunctors, `Pseudofunctor.StrongTrans.isoMk`)
whose component at `A` is the canonical isomorphism `θ_{(c₁ A).cast h_A, c₂ A}` of Lemma 3.8
(`Companion.theta`) between the two companion structures of the one vertical morphism `e₂_A`, with the
cast on the source, and whose modification axiom is `hatThetaModificationCast_naturality`. For Theorem
5.1 it is `π, λ, μ, ρ, R, S, ν` with `c₁, c₂` the syntactic structures of the two sides and `h` the
pentagon, the unit equations, the hexagons and `s^{sw}` then `s = 1` of `D` (the node's last paragraph);
`hatThetaModification e c c'` of Lemma 4.8 (A) is the case `h = rfl` (`hatThetaModificationCast_rfl`). -/
def hatThetaModificationCast : hatOf e₁ c₁ ≅ hatOf e₂ c₂ :=
  Pseudofunctor.StrongTrans.isoMk
    (fun a => (Companion.theta ((c₁ a.as).cast (hom_app_congr h a.as)) (c₂ a.as)).toIso)
    (fun M => hatThetaModificationCast_naturality h c₁ c₂ M)

/-- (ii-a): `Θ_A = θ_{(c₁ A).cast h_A, c₂ A}`, the cast on the source. -/
theorem hatThetaModificationCast_hom_app (a : Horizontal D₀) :
    (hatThetaModificationCast h c₁ c₂).hom.as.app a =
      Companion.thetaHom ((c₁ a.as).cast (hom_app_congr h a.as)) (c₂ a.as) :=
  rfl

/-- The inverse of `Θ` has components `θ_{c₂ A, (c₁ A).cast h_A}` (Lemma 3.11, the inverse of a `θ` is
the `θ` in the other direction). -/
theorem hatThetaModificationCast_inv_app (a : Horizontal D₀) :
    (hatThetaModificationCast h c₁ c₂).inv.as.app a =
      Companion.thetaHom (c₂ a.as) ((c₁ a.as).cast (hom_app_congr h a.as)) :=
  rfl

/-- Edge case `h = rfl`: the θ-modification along `rfl` is Lemma 4.8 (A)'s `hatThetaModification`
(componentwise `θ_{c.cast rfl, c'} = θ_{c, c'}`: the cast along `rfl` inserts an identity square into
`ε`, removed by `vcomp_id` — `Companion.cast_rfl` of `lem_hat_cell_kit` at the level of `θ`). -/
theorem hatThetaModificationCast_rfl (e : F ≅ G) (c c' : ∀ A, Companion (e.hom.app A)) :
    hatThetaModificationCast rfl c c' = hatThetaModification e c c' := by
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro a
  show gcomp (gcomp (leftUnitor (c a.as).hat).inv (hcompSq (c' a.as).η
      (DoubleCategoryStruct.vcomp (c a.as).ε (idSq (DoubleCategoryStruct.unit (G.obj a.as))) _ _)))
      (rightUnitor (c' a.as).hat).hom =
    gcomp (gcomp (leftUnitor (c a.as).hat).inv (hcompSq (c' a.as).η (c a.as).ε))
      (rightUnitor (c' a.as).hat).hom
  rw [DoubleCategory.vcomp_id]

/-- **(ii-c), uniqueness in the form `Modification.ext`** (the node's step 5, last sentence): a 2-cell
`Γ : hatOf e₁ c₁ ⟶ hatOf e₂ c₂` of the bicategory of pseudofunctors whose components are the `θ`'s
`θ_{(c₁ A).cast h_A, c₂ A}` is `Θ`. A modification is determined by its components
(`Pseudofunctor.StrongTrans.homCategory.ext`). With `hatThetaModificationCast_hom_app`: any two
modifications `hatOf e₁ c₁ ⟶ hatOf e₂ c₂` with θ-components are equal. -/
theorem hatThetaModificationCast_hom_ext (Γ : hatOf e₁ c₁ ⟶ hatOf e₂ c₂)
    (hΓ : ∀ a : Horizontal D₀,
      Γ.as.app a = Companion.thetaHom ((c₁ a.as).cast (hom_app_congr h a.as)) (c₂ a.as)) :
    Γ = (hatThetaModificationCast h c₁ c₂).hom :=
  Pseudofunctor.StrongTrans.homCategory.ext hΓ

/-- **(ii-c), uniqueness in Shulman's form** ("The uniqueness of `θ` then implies that the three
equations hold", line 1736): a 2-cell `Γ : hatOf e₁ c₁ ⟶ hatOf e₂ c₂` each of whose components
satisfies the characterization (3.9) of `θ_{(c₁ A).cast h_A, c₂ A}` — `η` then `Γ_A` then `ε' = U_{e₂_A}`,
the hypothesis of `Companion.thetaHom_unique` (Lemma 3.8) — is `Θ`. Every pasting of generating 2-cells
with θ-components has θ-components (Lemmas 3.11, 3.14, 3.15, `thetaHom_assoc`; the module docstring),
so this closes each equation of modifications of Theorem 5.1. -/
theorem hatThetaModificationCast_hom_unique (Γ : hatOf e₁ c₁ ⟶ hatOf e₂ c₂)
    (hΓ : ∀ A : D₀,
      DoubleCategoryStruct.vcomp
        (DoubleCategoryStruct.vcomp ((c₁ A).cast (hom_app_congr h A)).η (Γ.as.app ⟨A⟩)
          (Category.id_comp (𝟙 (F.obj A))) (Category.comp_id (e₂.hom.app A)))
        (c₂ A).ε (Category.id_comp (e₂.hom.app A)) (Category.comp_id (e₂.hom.app A)) =
      unitSq (e₂.hom.app A)) :
    Γ = (hatThetaModificationCast h c₁ c₂).hom :=
  hatThetaModificationCast_hom_ext h c₁ c₂ Γ
    (fun a => Companion.thetaHom_unique ((c₁ a.as).cast (hom_app_congr h a.as)) (c₂ a.as)
      (Γ.as.app a) (hΓ a.as))

end Cast

/-! ### (ii-a) The transport along `h` and `κ₁ ; transport ; κ₂⁻¹`, in a fibrant `E` -/

section Fibrant

variable [Fibrant.{w₂, v₂', v₂, u₂} E₀]

/-- **(ii-a), the transport** (the node's step 3): for `h : e₁ = e₂`, the component at `A` of the
transport `eqToHom (congrArg hat h) : ê₁ ⇒ ê₂` between the hats of Theorem 4.6 with the chosen companions
is `θ_{(chosen e₁_A).cast h_A, chosen e₂_A}`, the cast on the source (`eqToHom_hat_app` of
`lem_hat_cell_kit`, at the level of modifications).

**Proof.** `subst h`: the transport along `rfl` is the identity modification, whose component is
`1_{ê_A}`, and `θ_{(chosen e_A).cast rfl, chosen e_A}` is `θ_{ĉ, ĉ}` up to the identity square the cast
inserts (`vcomp_id`), which is `1_{ĉ}` by Lemma 3.10 (`Companion.thetaHom_self`). -/
theorem hat_eqToHom_app {e₁ e₂ : F ≅ G} (h : e₁ = e₂) (a : Horizontal D₀) :
    (eqToHom (congrArg (hat (F := F) (G := G)) h)).as.app a =
      Companion.thetaHom ((Fibrant.companion (e₁.hom.app a.as)).cast (hom_app_congr h a.as))
        (Fibrant.companion (e₂.hom.app a.as)) := by
  subst h
  show idSq (Fibrant.companion (e₁.hom.app a.as)).hat =
    gcomp (gcomp (leftUnitor (Fibrant.companion (e₁.hom.app a.as)).hat).inv
      (hcompSq (Fibrant.companion (e₁.hom.app a.as)).η
        (DoubleCategoryStruct.vcomp (Fibrant.companion (e₁.hom.app a.as)).ε
          (idSq (DoubleCategoryStruct.unit (G.obj a.as))) _ _)))
      (rightUnitor (Fibrant.companion (e₁.hom.app a.as)).hat).hom
  rw [DoubleCategory.vcomp_id]
  exact (Companion.thetaHom_self (Fibrant.companion (e₁.hom.app a.as))).symm

variable {e₁ e₂ : F ≅ G} (h : e₁ = e₂) (c₁ : ∀ A, Companion (e₁.hom.app A))
  (c₂ : ∀ A, Companion (e₂.hom.app A))

/-- **(ii-a), the composite** (the node's step 3): `κ_{P₁}` then the transport along `h` then
`κ_{P₂}⁻¹`, with `κ_P = hatThetaModification p (syn P) chosen` the θ-modification of Lemma 4.8 (A) from
`hatOf p (syn P)` to `p̂` (components `θ_{syn P A, chosen p_A}`, `hatThetaModification_hom_app`), has at
`A` the component `Θ_A = θ_{(c₁ A).cast h_A, c₂ A}`.

**Proof.** The three factors are `θ_{c₁ A, chosen e₁_A}`, `θ_{(chosen e₁_A).cast h_A, chosen e₂_A}`
(`hat_eqToHom_app`) and `θ_{chosen e₂_A, c₂ A}`. The first is `θ_{(c₁ A).cast h_A, (chosen e₁_A).cast h_A}`
(`thetaHom_cast_cast` of `lem_hat_cell_kit`: `subst`, `vcomp_id` twice), so all three are `θ`'s between
companions of the one vertical morphism `e₂_A`, and Lemma 3.11 (`Companion.thetaHom_trans`) twice gives
`θ_{(c₁ A).cast h_A, c₂ A}`. -/
theorem hatThetaModification_eqToHom_app (a : Horizontal D₀) :
    ((hatThetaModification e₁ c₁ (fun A => Fibrant.companion (e₁.hom.app A))).hom ≫
        eqToHom (congrArg (hat (F := F) (G := G)) h) ≫
        (hatThetaModification e₂ c₂ (fun A => Fibrant.companion (e₂.hom.app A))).inv).as.app a =
      Companion.thetaHom ((c₁ a.as).cast (hom_app_congr h a.as)) (c₂ a.as) := by
  -- after `subst h` every θ sits over the one morphism `e₁_A`; the component of the composite is the
  -- composite of the components, the transport along `rfl` is `1`, and the cast along `rfl` is an
  -- identity square (`thetaHom_cast_cast` and `eqToHom_hat_app` of lem_hat_cell_kit at `rfl`)
  subst h
  show gcomp (Companion.thetaHom (c₁ a.as) (Fibrant.companion (e₁.hom.app a.as)))
      (gcomp (idSq (Fibrant.companion (e₁.hom.app a.as)).hat)
        (Companion.thetaHom (Fibrant.companion (e₁.hom.app a.as)) (c₂ a.as))) =
    gcomp (gcomp (leftUnitor (c₁ a.as).hat).inv (hcompSq (c₂ a.as).η
      (DoubleCategoryStruct.vcomp (c₁ a.as).ε (idSq (DoubleCategoryStruct.unit (G.obj a.as))) _ _)))
      (rightUnitor (c₂ a.as).hat).hom
  rw [id_gcomp, Companion.thetaHom_trans, DoubleCategory.vcomp_id]
  rfl

/-- (ii-a) as an equation of invertible modifications: `Θ = κ₁ ≪≫ (transport along h) ≪≫ κ₂⁻¹`
(`Iso.ext`, `homCategory.ext`, `hatThetaModification_eqToHom_app`). -/
theorem hatThetaModificationCast_eq_trans :
    hatThetaModificationCast h c₁ c₂ =
      hatThetaModification e₁ c₁ (fun A => Fibrant.companion (e₁.hom.app A)) ≪≫
        eqToIso (congrArg (hat (F := F) (G := G)) h) ≪≫
        (hatThetaModification e₂ c₂ (fun A => Fibrant.companion (e₂.hom.app A))).symm := by
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro a
  exact (hatThetaModification_eqToHom_app h c₁ c₂ a).symm

/-! ### (ii-c) The generating 2-cells of Theorem 4.6 (iii)-(iv) have θ-components -/

/-- The unit `u : 1_{H(F)} ≅ ê ⊙ ě` of the hat adjoint equivalence (Theorem 4.6 (iii), `hatUnit`) has
components `θ_{U_{F A}, ê_A ⊙ ě_A}`: the `θ` of Lemma 3.8 from the unit structure of Lemma 3.12 to the
composite structure of `ê_A` and the `c20` structure on `ě_A`, cast to a companion of `𝟙_{F A}`
(`CompanionAdjunction.hatCheckCompanion`; the cast sits on the composite there, as Lemma 3.21 states
it, `adjUnit_eq_theta`). By definition of `Companion.adjEquiv`. -/
theorem hatUnit_hom_app (e : F ≅ G) (a : Horizontal D₀) :
    (hatUnit e).hom.as.app a =
      Companion.thetaHom (Companion.unit (F.obj a.as))
        (Companion.hatCheckCompanion (appIso e a.as) (Fibrant.companion (e.hom.app a.as))
          (Fibrant.conjoint (e.hom.app a.as))) :=
  rfl

/-- The counit `c : ě ⊙ ê ≅ 1_{H(G)}` of the hat adjoint equivalence (Theorem 4.6 (iii), `hatCounit`)
has components `θ_{ě_A ⊙ ê_A, U_{G A}}` (`CompanionAdjunction.checkHatCompanion`, Lemma 3.21,
`adjCounit_eq_theta`). By definition of `Companion.adjEquiv`. -/
theorem hatCounit_hom_app (e : F ≅ G) (a : Horizontal D₀) :
    (hatCounit e).hom.as.app a =
      Companion.thetaHom
        (Companion.checkHatCompanion (appIso e a.as) (Fibrant.companion (e.hom.app a.as))
          (Fibrant.conjoint (e.hom.app a.as)))
        (Companion.unit (G.obj a.as)) :=
  rfl

/-- The composition constraint `m^{e,e'} : (e ≪≫ e')^ ≅ ê ⊙ ê'` of Theorem 4.6 (iv) (`hatComp`) has
components `θ_{chosen (e' e)_A, ê_A ⊙ ê'_A}` (`hatCompApp`), from the chosen companion of the composite
to the composite structure of Lemma 3.13. -/
theorem hatComp_hom_app (e : F ≅ G) (e' : G ≅ K) (a : Horizontal D₀) :
    (hatComp e e').hom.as.app a =
      Companion.thetaHom (Fibrant.companion ((e ≪≫ e').hom.app a.as))
        ((Fibrant.companion (e.hom.app a.as)).comp (Fibrant.companion (e'.hom.app a.as))) :=
  rfl

/-- The unit constraint `i^F : (1_F)^ ≅ 1_{H(F)}` of Theorem 4.6 (iv) (`hatId`) has components
`θ_{chosen 1_{F A}, U_{F A}}` (`hatIdApp`), from the chosen companion of the identity to the unit
structure of Lemma 3.12. -/
theorem hatId_hom_app (F : DoubleFunctor D₀ E₀) (a : Horizontal D₀) :
    (hatId F).hom.as.app a =
      Companion.thetaHom (Fibrant.companion ((Iso.refl F).hom.app a.as))
        (Companion.unit (F.obj a.as)) :=
  rfl

end Fibrant

/-! ### (i) The identification, the cases the library states at the level of cells only -/

section Identification

/-- (i), (vcomp), components: `(hatOf e c ≫ hatOf e' c')_A = ĉ_A ⊙ ĉ'_A = (c_A ⊙ c'_A).hat`, the
component of the hat of `e ≪≫ e'` in the composite structures of Lemma 3.13 (`comp_hat`, by
definition). -/
theorem vcomp_hatOf_app (e : F ≅ G) (e' : G ≅ K) (c : ∀ A, Companion (e.hom.app A))
    (c' : ∀ A, Companion (e'.hom.app A)) (a : Horizontal D₀) :
    (hatOf e c ≫ hatOf e' c').app a = (hatOf (e ≪≫ e') (fun A => (c A).comp (c' A))).app a :=
  rfl

/-- (i), (vcomp), cells: the naturality 2-cell of `hatOf e c ≫ hatOf e' c'` at `M` — the pasting
`a⁻¹` then `(α̂_M ▷ ĉ'_B)` then `a` then `(ĉ_A ◁ α̂'_M)` then `a⁻¹` of `StrongTrans.vcomp` — is the hat cell of
`e ≪≫ e'` in the composite structures, `hatCell_vcomp'` of `lem_hat_comp_structures`
(`Cattrace.DoubleCategory.HatComp`). -/
theorem vcomp_hatOf_naturality_hom (e : F ≅ G) (e' : G ≅ K) (c : ∀ A, Companion (e.hom.app A))
    (c' : ∀ A, Companion (e'.hom.app A)) {a b : Horizontal D₀} (M : a ⟶ b) :
    ((hatOf e c ≫ hatOf e' c').naturality M).hom =
      ((hatOf (e ≪≫ e') (fun A => (c A).comp (c' A))).naturality M).hom :=
  hatCell_vcomp' e.hom e'.hom c c' M

variable {K₀ : Type u₃} [Category.{v₃} K₀] [DoubleCategory.{w₃, v₃'} K₀]

/-- (i), (post), components, for an arbitrary family: `(H(L) ∘ hatOf e c)_A = L(ĉ_A) = (L_* c_A).hat`
(Lemma 3.16, `Companion.map`; `postcomp_hat_app` of Theorem 4.9 (a) at the chosen companions). By
definition. -/
theorem postcomp_hatOf_app (e : F ≅ G) (c : ∀ A, Companion (e.hom.app A)) (L : DoubleFunctor E₀ K₀)
    (a : Horizontal D₀) :
    (Cattrace.Pseudofunctor.StrongTrans.postcomp (hatOf e c) (Horizontal.map L)).app a =
      (hatOf (whiskerRightIso e L) (fun A => (c A).map L)).app a :=
  rfl

/-- (i), (post), cells, for an arbitrary family: the naturality 2-cell of `H(L) ∘ hatOf e c` at `M` —
`L_⊙` then `L(α̂_M)` then `L_⊙⁻¹` — is the hat cell of `L ∘ e` in the transported structures `L_* c_A`
(`hatCell_whiskerRight` of Theorem 4.9 (a), `Cattrace.DoubleCategory.HatWhisker`). -/
theorem postcomp_hatOf_naturality_hom (e : F ≅ G) (c : ∀ A, Companion (e.hom.app A))
    (L : DoubleFunctor E₀ K₀) {a b : Horizontal D₀} (M : a ⟶ b) :
    ((Cattrace.Pseudofunctor.StrongTrans.postcomp (hatOf e c) (Horizontal.map L)).naturality M).hom =
      ((hatOf (whiskerRightIso e L) (fun A => (c A).map L)).naturality M).hom :=
  e.hom.hatCell_whiskerRight c L M

end Identification

/-! ### (i), the prod case: the hat of a pair is the pair of the hats, on the nose -/

section Pair

variable {K₀ : Type u₃} [Category.{v₃} K₀] [DoubleCategory.{w₃, v₃'} K₀]
  {F₁ G₁ : DoubleFunctor K₀ D₀} {F₂ G₂ : DoubleFunctor K₀ E₀}

/-- (i), (prod), at the level of cells — the `rfl` lemma the node's step 2 names, for the library's
primitive pairing (a common source): for transformations `α : F₁ ⇒ G₁ : K → D` and `β : F₂ ⇒ G₂ : K → E`,
the hat cell of the paired transformation `(α, β) : (F₁, F₂) ⇒ (G₁, G₂) : K → D × E`
(`Transformation.pair`, `Cattrace.DoubleCategory.MonoidalPseudomonoid`) at `M : X ⇸ Y`, in the pair
family `X ↦ (c_X, c'_X)` of `lem_double_category_prod_companion` (`Companion.prod`), is the pair of the
hat cells of `α` and of `β` at `M`: the squares, units, composites and unitors of `D × E` are the pairs
of those of `D` and `E` (`def_double_category_prod`, `Cattrace.DoubleCategory.Prod`), and the vertical
boundary witnesses are irrelevant. The product transformation `α × β : F × F' ⇒ G × G'` of `D × D'` is
the case `(α ∘ π₁, β ∘ π₂)` (`prodIso` below); `prodIdIso e` of `HatWhisker` is the case `(e ∘ π₁, 1_{π₂})`. -/
theorem hatCell_pair (α : F₁ ⟶ G₁) (β : F₂ ⟶ G₂) (c : ∀ X, Companion (α.app X))
    (c' : ∀ X, Companion (β.app X)) {X Y : K₀} (M : Hor X Y) :
    (pair α β).hatCell (fun X => Companion.prod (g := (pair α β).app X) (c X) (c' X)) M =
      (α.hatCell c M, β.hatCell c' M) :=
  rfl

/-- The pair family for the pairing `(e, e') : (F₁, F₂) ≅ (G₁, G₂)` of two invertible transformations
with a common source (`pairIso` of `HatWhisker`): at `X` the pair structure `(c X, c' X)` of
`lem_double_category_prod_companion` on the component `(e_X, e'_X)`. -/
def pairFamily {e : F₁ ≅ G₁} {e' : F₂ ≅ G₂} (c : ∀ X, Companion (e.hom.app X))
    (c' : ∀ X, Companion (e'.hom.app X)) (X : K₀) : Companion ((pairIso e e').hom.app X) :=
  Companion.prod (g := (pairIso e e').hom.app X) (c X) (c' X)

@[simp] theorem pairFamily_hat {e : F₁ ≅ G₁} {e' : F₂ ≅ G₂} (c : ∀ X, Companion (e.hom.app X))
    (c' : ∀ X, Companion (e'.hom.app X)) (X : K₀) :
    (pairFamily c c' X).hat = ((c X).hat, (c' X).hat) :=
  rfl

variable {e : F₁ ≅ G₁} {e' : F₂ ≅ G₂} (c : ∀ X, Companion (e.hom.app X))
  (c' : ∀ X, Companion (e'.hom.app X))

/-- (i), (prod), components, common source: the component of the hat of `(e, e')` in the pair family
at `x` is the pair `(ĉ_x, ĉ'_x)` of the components of the two hats. By definition. -/
theorem hatOf_pairIso_app (x : Horizontal K₀) :
    (hatOf (pairIso e e') (pairFamily c c')).app x = ((hatOf e c).app x, (hatOf e' c').app x) :=
  rfl

/-- (i), (prod), cells, common source: the naturality 2-cell of the hat of `(e, e')` in the pair
family at `M` is the pair of the naturality 2-cells of the two hats at `M` (`hatCell_pair`). By
definition. -/
theorem hatOf_pairIso_naturality_hom {x y : Horizontal K₀} (M : x ⟶ y) :
    ((hatOf (pairIso e e') (pairFamily c c')).naturality M).hom =
      (((hatOf e c).naturality M).hom, ((hatOf e' c').naturality M).hom) :=
  rfl

end Pair

section Prod

variable {D₀' : Type u₃} [Category.{v₃} D₀'] [DoubleCategory.{w₃, v₃'} D₀']
  {E₀' : Type u₄} [Category.{v₄} E₀'] [DoubleCategory.{w₄, v₄'} E₀']
  {F' G' : DoubleFunctor D₀' E₀'}

/-- The product `e × e' = (e ∘ π₁, e' ∘ π₂) : F × F' ≅ G × G'` of two invertible transformations
`e : F ≅ G : D → E` and `e' : F' ≅ G' : D' → E'`, an isomorphism of `DoubleFunctor (D₀ × D₀') (E₀ × E₀')`
(`pairIso`, `whiskerLeftIso` of `HatWhisker`; `DoubleFunctor.pair`, `fst`, `snd` of `Prod.lean`, as in
`Horizontal.map_prod`). The node's constructor (prod) of transformations. -/
def prodIso (e : F ≅ G) (e' : F' ≅ G') :
    DoubleFunctor.pair ((DoubleFunctor.fst D₀ D₀').comp F) ((DoubleFunctor.snd D₀ D₀').comp F') ≅
      DoubleFunctor.pair ((DoubleFunctor.fst D₀ D₀').comp G) ((DoubleFunctor.snd D₀ D₀').comp G') :=
  pairIso (whiskerLeftIso (DoubleFunctor.fst D₀ D₀') e) (whiskerLeftIso (DoubleFunctor.snd D₀ D₀') e')

theorem prodIso_hom_app (e : F ≅ G) (e' : F' ≅ G') (P : D₀ × D₀') :
    (prodIso e e').hom.app P = (e.hom.app P.1, e'.hom.app P.2) :=
  rfl

/-- The pair family on `e × e'` (the node's constructor (prod) of syntactic families): at `(A, A')`
the pair structure `(c A, c' A')` of `lem_double_category_prod_companion` on the component
`(e_A, e'_{A'})`; `pairFamily` of the two reindexed families (the node's (reindex)). -/
def prodFamily {e : F ≅ G} {e' : F' ≅ G'} (c : ∀ A, Companion (e.hom.app A))
    (c' : ∀ A, Companion (e'.hom.app A)) (P : D₀ × D₀') : Companion ((prodIso e e').hom.app P) :=
  pairFamily (e := whiskerLeftIso (DoubleFunctor.fst D₀ D₀') e)
    (e' := whiskerLeftIso (DoubleFunctor.snd D₀ D₀') e') (fun P => c P.1) (fun P => c' P.2) P

@[simp] theorem prodFamily_hat {e : F ≅ G} {e' : F' ≅ G'} (c : ∀ A, Companion (e.hom.app A))
    (c' : ∀ A, Companion (e'.hom.app A)) (P : D₀ × D₀') :
    (prodFamily c c' P).hat = ((c P.1).hat, (c' P.2).hat) :=
  rfl

variable {e : F ≅ G} {e' : F' ≅ G'} (c : ∀ A, Companion (e.hom.app A))
  (c' : ∀ A, Companion (e'.hom.app A))

/-- (i), (prod), components: through the identification `ofProd : H(D) × H(D') → H(D × D')` of
Theorem 4.1 (P1) (`Cattrace.DoubleCategory.Prod`), the component of the hat of `e × e'` in the pair
family at `(x, y)` is the pair of the components of the two hats, `(ĉ_x, ĉ'_y)`. By definition. -/
theorem hatOf_prodIso_app (x : Horizontal D₀) (y : Horizontal D₀') :
    (hatOf (prodIso e e') (prodFamily c c')).app ((Horizontal.ofProd D₀ D₀').obj (x, y)) =
      ((hatOf e c).app x, (hatOf e' c').app y) :=
  rfl

/-- (i), (prod), cells: through `ofProd`, the naturality 2-cell of the hat of `e × e'` in the pair
family at `(M, N)` is the pair of the naturality 2-cells of the two hats at `M` and at `N`
(`hatCell_pair` at `(e ∘ π₁, e' ∘ π₂)`, with `hatCell_whiskerLeft`). By definition. -/
theorem hatOf_prodIso_naturality_hom {x x' : Horizontal D₀} {y y' : Horizontal D₀'} (M : x ⟶ x')
    (N : y ⟶ y') :
    ((hatOf (prodIso e e') (prodFamily c c')).naturality
        ((Horizontal.ofProd D₀ D₀').map ((M, N) : (x, y) ⟶ (x', y')))).hom =
      (((hatOf e c).naturality M).hom, ((hatOf e' c').naturality N).hom) :=
  rfl

/-- (i), (prod), the product of pseudonatural transformations: the component at `(x, y)` of
`hatOf e c × hatOf e' c'` (`StrongTrans.prod`, `def_pseudonatural_transformation_prod`, the pair
`(σ_x, τ_y)`) is the component of the hat of `e × e'` in the pair family, read through
`toProd : H(E × E') → H(E) × H(E')` and `ofProd`. By definition on both sides. -/
theorem prod_hatOf_app (x : Horizontal D₀) (y : Horizontal D₀') :
    ((hatOf e c).prod (hatOf e' c')).app (x, y) =
      (Horizontal.toProd E₀ E₀').map
        ((hatOf (prodIso e e') (prodFamily c c')).app ((Horizontal.ofProd D₀ D₀').obj (x, y))) :=
  rfl

/-- (i), (prod), the product of pseudonatural transformations, cells: the naturality 2-cell of
`hatOf e c × hatOf e' c'` at `(M, N)` (`prod_naturality`, the pair `(σ_M, τ_N)`) is the naturality
2-cell of the hat of `e × e'` in the pair family, read through `toProd` and `ofProd`. By definition on
both sides: this is the identity the node's step 2 calls "a `rfl` lemma that the library does not yet
name". -/
theorem prod_hatOf_naturality_hom {x x' : Horizontal D₀} {y y' : Horizontal D₀'} (M : x ⟶ x')
    (N : y ⟶ y') :
    (((hatOf e c).prod (hatOf e' c')).naturality ((M, N) : (x, y) ⟶ (x', y'))).hom =
      (Horizontal.toProd E₀ E₀').map₂
        ((hatOf (prodIso e e') (prodFamily c c')).naturality
          ((Horizontal.ofProd D₀ D₀').map ((M, N) : (x, y) ⟶ (x', y')))).hom :=
  rfl

end Prod

end Transformation

end Cattrace.DoubleCategory
