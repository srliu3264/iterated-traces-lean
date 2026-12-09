import Cattrace.DoubleCategory.HatChangeOfCompanions
import Cattrace.DoubleCategory.CompanionComp
import Cattrace.DoubleCategory.CompanionMap
import Cattrace.DoubleCategory.ConjointTheta
import Cattrace.DoubleCategory.Hat

/-!
# The naturality 2-cell of a hat at a companion 1-cell is a θ (Shulman, Lemma 4.10)

DAG node `shulman_symmetric_4_10`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Lemma 4.10
(`thm:theta-nat`, statement lines 1619-1628, proof lines 1629-1641): "Suppose `F, G : D → E` are
functors, `α : F → G` is a transformation, and that `f : A → B` has a companion `f̂` in `D`. Then the
oplax comparison 2-cell for `α̂` [at `f̂`] is equal to `θ_{α̂_B ⊙ F(f̂), G(f̂) ⊙ α̂_A}` (and in particular
is an isomorphism)." The oplax 2-cell is (eq:oplax-2cell), lines 1357-1366, in the proof of Theorem
4.6; (eq:comp-iso) is line 709 in Lemma 3.8.

## What is stated

Let `F, G : D → E` be double functors, `α : F ⇒ G` a transformation
(`Cattrace.DoubleCategory.Transformation`; NOT assumed invertible), `c : ∀ A, Companion (α.app A)` a
family of companion structures on its vertical components (the chosen companions `α̂_A`, or any
other), and `k : Companion f` a companion `(f̂, ε_f, η_f)` of a vertical 1-morphism `f : A ⟶ B` of `D`.
The three landed constructions give two companion structures of the same vertical 1-morphism
`φ : F A ⟶ G B` of `E`:

* `X := (k.map F).comp (c B) : Companion (F.map f ≫ α.app B)`, on the 1-cell `F f̂ ⊙ α̂_B` (diagrammatic
  order; Shulman's `α̂_B ⊙ F(f̂)`): the composite of Lemma 3.13 (`Companion.comp`, module
  `CompanionComp`) of the transported structure of Lemma 3.16 (`Companion.map`, module
  `CompanionMap`, `ε^F = F(ε_f)` then `F_U⁻¹`, `η^F = F_U` then `F(η_f)`) with the structure `c B`;
* `Y := (c A).comp (k.map G) : Companion (α.app A ≫ G.map f)`, on `α̂_A ⊙ G f̂` (Shulman's
  `G(f̂) ⊙ α̂_A`), likewise;

and `α.naturality f : F.map f ≫ α.app B = α.app A ≫ G.map f` (the naturality of `α₀`) identifies the
two vertical 1-morphisms, so `X.cast (α.naturality f)` and `Y` are two companions of `φ := α_A ≫ G f`
and `θ_{X,Y} := Companion.thetaHom (X.cast _) Y` (Lemma 3.8, module `Theta`) is the unique globular
isomorphism `F f̂ ⊙ α̂_B ≅ α̂_A ⊙ G f̂` with `η_X` then `θ` then `ε_Y = U_φ`. The cast sits on the `X`
side, as in `Companion.theta_mapComp` (module `ThetaFunctorConstraints`): `Companion.cast` changes
no 1-cell (`cast_hat` is `rfl`), so both sides of the theorem have the type of the hat cell.

The oplax 2-cell `α̂_{f̂}` of the hat at the 1-cell `f̂` is `Transformation.hatCell α c k.hat` (module
`HatChangeOfCompanions`): Shulman's (eq:oplax-2cell), `l⁻¹` then `(η_{α_A} ⊙ₘ (α_{f̂} ⊙ₘ ε_{α_B}))` then
`(1 ⊙ₘ r)`, a globular square `F f̂ ⊙ α̂_B → α̂_A ⊙ G f̂`; for an invertible `e : F ≅ G` it is the `hom`
of the naturality isomorphism of the strong transformation `hatOf e c` (and of `hat e`, the hat in
the chosen companions, Theorem 4.6 (i), module `Hat`) at `f̂`.

**Main theorem** (`Transformation.hat_naturality_eq_theta`, the node's CLAIM):

`hatCell α c k.hat = Companion.thetaHom (((k.map F).comp (c B)).cast (α.naturality f)) ((c A).comp (k.map G))`.

Consequences stated and proved from it: the inverse laws `hatCell_gcomp_theta`, `theta_gcomp_hatCell`
(`α̂_{f̂}` is invertible with inverse `θ_{Y,X}`, whether or not `α` is), the globular isomorphism
`hatCellIso`, and the instances for the Lean hats of Theorem 4.6: `hatOf_naturality_hom_eq_theta`,
`hat_naturality_hom_eq_theta` (the naturality 2-cell of `hat e` at `f̂`, with the chosen companions)
and `check_naturality_hom_eq_theta` — the naturality 2-cell of the check `α̌ = check e` of 4.6 (ii) at a
companion 1-cell `f̂`, which is `hatCell e.inv (c20 e) f̂` (the hat of `e.symm` in the companion
structures `c20` of Lemma 3.20 on the chosen conjoints), is the `θ` between the composite structures
`(F f̂-transport).comp (c20 e B)` and `(c20 e A).comp (G f̂-transport)`, companions of
`F f ≫ α_B⁻¹ = α_A⁻¹ ≫ G f`: this is what the node `lem_theta_conjoint_cells` (3) invokes, and it is
an instance of the main theorem at `α := e.inv`, `c := c20 e`, not of the dual below.

**Dual** (the node's DUAL clause, Shulman line 702: every lemma of Section 3 has a dual for
conjoints; Lemma 4.10 read in `D^{hop}`, `E^{hop}`). The library has the lax 2-cell of the conjoint
transformation `α̌ : H(G) ⇒ H(F)` of Theorem 4.6 (ii) only for an invertible `e` (`check e`, a hat of
companion structures), so the cell for a general `α` is defined here: `Transformation.checkCell α k M`,
for a family `k : ∀ A, Conjoint (α.app A)`, is the hop-dual pasting `r⁻¹` then
`((ε'_{α_A} ⊙ₘ α_M) ⊙ₘ η'_{α_B})` then `(l ⊙ₘ 1)`, a globular square `α̌_A ⊙ F M → G M ⊙ α̌_B` (1-cells
`G A ⇸ F B`), the 2-cell of 4.6 (ii) at the cell level. For a conjoint `k' : Conjoint f` of `f : A ⟶ B`
(`f̌ : B ⇸ A`), the dual theorem `check_naturality_eq_theta` says `checkCell α k k'.check` is the
conjoint-θ (`Conjoint.thetaHom`, module `ConjointTheta`) from
`X' := (k'.map F).comp (k B) : Conjoint (F.map f ≫ α.app B)` (1-cell `α̌_B ⊙ F f̌`), cast along
`α.naturality f`, to `Y' := (k A).comp (k'.map G) : Conjoint (α.app A ≫ G.map f)` (1-cell
`G f̌ ⊙ α̌_A`); with the inverse laws and `checkCellIso` as on the companion side. For an invertible `e`
the naturality cell of `check e` is NOT this pasting (it is `hatCell e.inv (c20 e) M`, built from the
squares of `e.inv`, not of `e.hom`), so no instance lemma relates them; the two are the two readings
of 4.6 (ii), and the companion-side instance above is the one the DAG uses.

**Application** (the node's APPLICATION clause, steps 11-12) is not a declaration of this module: for
`D` a fibrant monoidal, braided or symmetric monoidal double category and `α` one of `a, l, r, s`, the
pseudonaturality 2-cell of `â, L̂, R̂, b̂` at a tuple of companion 1-cells is the main theorem at the
six functors of `CompanionTransportFunctorial`, whose `map_tensorLeftAssoc`, `map_tensorRightAssoc`,
`map_tensorUnitLeft`, `map_tensorUnitRight`, `map_tensorSwap`, `map_id` turn the Lemma 3.16 structures
`k.map F` into the syntactic ones on the nose (equalities, no cast); the induction over expressions
in `⊗`, `1`, `c_I`, pairings and projections is not formalized (as that module records).

## The proof (the node's steps 1-10, in the docstring of the main theorem)

Uniqueness of `θ` (`Companion.thetaHom_unique`): `α̂_{f̂}` is globular, so it is `θ_{X,Y}` as soon as
`η_X` then `α̂_{f̂}` then `ε_Y = U_φ`; that composite is computed by the interchange law, the naturality
of the unitors in squares, (C1) for `α̂_A`, `α̂_B` and `G f̂`, the naturality of `α₁` at the square `η_f` and
(T2), and `l_U = r_U`. The dual proof is the same computation with `ε'`, `η'` and
`Conjoint.thetaHom_unique`.

Conventions are those of `Cattrace.DoubleCategory.Basic`: `vcomp α β hf hg` is "`α` then `β`" over the
boundary named by the proofs `hf`, `hg`; `gcomp` the same for globular squares; `α ⊙ₘ β` the horizontal
composite of squares and `M ⊙ N` of 1-cells, both in diagrammatic order (Shulman's `β ⊙ α`, `N ⊙ M`).
Inside `namespace Transformation` the double category's `vcomp` is `DoubleCategoryStruct.vcomp`.
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]

/-! ### The proof of the claim (the node's steps 1-10), as private lemmas

Outside `namespace Transformation`, so that `vcomp` is the double category's. The strategy: by the
uniqueness clause of Lemma 3.8 (`Companion.thetaHom_unique`) it suffices to show
`η_{X.cast} then hatCell then ε_Y = U_φ`; and in fact `η_X then hatCell = η_Y` (`compEta_vcomp_hatCell`,
the composite over `(𝟙, φ)` through `α.naturality f`), after which (C1) for `Y` finishes. The identity
`η_X then hatCell = η_Y` is steps 4-9: the two rows of `η_X` collapse to `η^F ⊙ₘ κ` (interchange), the
left unitor of `hatCell` moves outward by its naturality (`vcomp_leftUnitor_inv_eq`), the interchange
law splits the middle into the three columns `1 then η_{α_A}`, `η^F then α_{f̂}`, `κ then ε_{α_B}`
(`middle_block`), which are `η_{α_A}`, `U_{α_A} then η^G` (`mapEta_vcomp_sq`: naturality of `α₁` at `η_f`
and (T2)) and `U_φ` (`unitSq_vcomp_η_vcomp_ε`: (C1) for `α̂_B`); the right unitor of `hatCell` is absorbed
by its naturality at `U_{α_A} then η^G` (`right_block`), leaving the structural residue
`l_{U⊙U}⁻¹ then (1_U ⊙ₘ r_U) = 1` (`unit_block`, coherence of `H(E)`), and the remaining square is `η_Y`. -/

section NaturalityProof

variable {F G : DoubleFunctor D₀ E₀} (α : Transformation F G) (c : ∀ A, Companion (α.app A))

/-- An identity square padding the first factor of a vertical composite is absorbed, whatever the
boundary witnesses (`vcomp_assoc` and `id_vcomp`); this removes the padding `Companion.cast` and
`Conjoint.cast` add to `η`. -/
private theorem vcomp_idSq_vcomp {A B C D E E' : D₀} {f : A ⟶ C} {g : B ⟶ D} {f' : C ⟶ E}
    {g' : D ⟶ E'} {f₁ : A ⟶ C} {g₁ : B ⟶ D} {f'' : A ⟶ E} {g'' : B ⟶ E'} {M : Hor A B} {N : Hor C D}
    {P : Hor E E'} (α : Sq f g M N) (β : Sq f' g' N P) (h₁ : f ≫ 𝟙 C = f₁) (k₁ : g ≫ 𝟙 D = g₁)
    (h : f₁ ≫ f' = f'') (k : g₁ ≫ g' = g'') (h' : f ≫ f' = f'') (k' : g ≫ g' = g'') :
    vcomp (vcomp α (idSq N) h₁ k₁) β h k = vcomp α β h' k' := by
  rw [vcomp_assoc α (idSq N) β h₁ k₁ (Category.id_comp f') (Category.id_comp g') h k h' k', id_vcomp]

/-- Coherence in any bicategory: `1_a ◁ ρ_{1_a} = λ_{1_a ≫ 1_a}` (both structural). -/
private theorem whiskerLeft_rightUnitor_unit {𝔹 : Type u₂} [Bicategory.{w₂, v₂'} 𝔹] (a : 𝔹) :
    𝟙 a ◁ (ρ_ (𝟙 a)).hom = (λ_ (𝟙 a ≫ 𝟙 a)).hom := by
  bicategory_coherence

/-- The structural residue of step 9: `l_{U ⊙ U}⁻¹` then `(1_U ⊙ₘ r_U)` is the identity of `U ⊙ U`
(coherence of `H(E)` transported along the `rfl` definitions of `Horizontal`). -/
private theorem unit_block (A' : E₀) :
    vcomp (leftUnitor (unit A' ⊙ unit A')).inv (hcompSq (idSq (unit A')) (rightUnitor (unit A')).hom)
        (Category.comp_id (𝟙 A')) (Category.comp_id (𝟙 A')) =
      idSq (unit A' ⊙ unit A') := by
  rw [show hcompSq (idSq (unit A')) (rightUnitor (unit A')).hom =
      (leftUnitor (unit A' ⊙ unit A')).hom from
    whiskerLeft_rightUnitor_unit (𝔹 := Horizontal E₀) ⟨A'⟩]
  exact (leftUnitor (unit A' ⊙ unit A')).inv_hom_id

/-- The naturality of `l` at a square `β : M → N` over `(𝟙, g)`, solved for `β then l_N⁻¹`:
`β then l_N⁻¹ = l_M⁻¹ then (1_U ⊙ₘ β)` (step 5). -/
private theorem vcomp_leftUnitor_inv_eq {A B B' : D₀} {g : B ⟶ B'} {M : Hor A B} {N : Hor A B'}
    (β : Sq (𝟙 A) g M N) :
    vcomp β (leftUnitor N).inv (Category.comp_id (𝟙 A)) (Category.comp_id g) =
      vcomp (leftUnitor M).inv (hcompSq (idSq (unit A)) β) (Category.id_comp (𝟙 A))
        (Category.id_comp g) := by
  rw [← unitSq_id]
  exact ((leftUnitor M).inv_vcomp_eq_vcomp_inv (leftUnitor N) (leftUnitor_naturality β)).symm

/-- Step 8, the middle column: `η^F then α_{f̂} = U_{α_A} then η^G`, squares `U_{F A} → G f̂` over
`(α_A, φ)`: `F_U then F(η_f) then α_{f̂} = F_U then α_{U_A} then G(η_f)` (`sq_naturality'` at `η_f`)
`= U_{α_A} then G_U then G(η_f)` (`sq_unit`). -/
private theorem mapEta_vcomp_sq {A B : D₀} {f : A ⟶ B} (k : Companion f) :
    vcomp (k.mapEta F) (α.sq k.hat) (Category.id_comp (α.app A)) (α.naturality f) =
      vcomp (unitSq (α.app A)) (k.mapEta G) (Category.comp_id (α.app A)) rfl := by
  unfold Companion.mapEta
  rw [vcomp_assoc (F.mapUnit A).hom (F.mapSq k.η (F.map_id A) rfl) (α.sq k.hat)
      (Category.id_comp (𝟙 (F.obj A))) (Category.id_comp (F.map f)) (Category.id_comp (α.app A))
      (α.naturality f) (Category.id_comp (α.app A)) (α.naturality f) (Category.id_comp (α.app A))
      (Category.id_comp (α.app A ≫ G.map f)),
    α.sq_naturality' k.η (F.map_id A) rfl (G.map_id A) rfl (Category.id_comp (α.app A))
      (α.naturality f) (Category.comp_id (α.app A)) rfl,
    ← vcomp_assoc (F.mapUnit A).hom (α.sq (unit A)) (G.mapSq k.η (G.map_id A) rfl)
      (Category.id_comp (α.app A)) (Category.id_comp (α.app A)) (Category.comp_id (α.app A)) rfl
      (Category.comp_id (α.app A)) rfl (Category.id_comp (α.app A))
      (Category.id_comp (α.app A ≫ G.map f)),
    α.sq_unit A,
    vcomp_assoc (unitSq (α.app A)) (G.mapUnit A).hom (G.mapSq k.η (G.map_id A) rfl)
      (Category.comp_id (α.app A)) (Category.comp_id (α.app A)) (Category.id_comp (𝟙 (G.obj A)))
      (Category.id_comp (G.map f)) (Category.comp_id (α.app A)) rfl (Category.comp_id (α.app A)) rfl]

/-- Step 7, the right column: `(U_{F f} then η_{α_B}) then ε_{α_B} = U_{F f} then U_{α_B} = U_φ`
((C1) for `α̂_B`, `unitSq_comp` through `α.naturality f`). -/
private theorem unitSq_vcomp_η_vcomp_ε {A B : D₀} {f : A ⟶ B} :
    vcomp (vcomp (unitSq (F.map f)) (c B).η (Category.comp_id (F.map f)) rfl) (c B).ε
        (α.naturality f) ((Category.comp_id _).trans (α.naturality f)) =
      unitSq (α.app A ≫ G.map f) := by
  rw [vcomp_assoc (unitSq (F.map f)) (c B).η (c B).ε (Category.comp_id (F.map f)) rfl
      (Category.id_comp (α.app B)) (Category.comp_id (α.app B)) (α.naturality f)
      ((Category.comp_id _).trans (α.naturality f)) (α.naturality f) (α.naturality f),
    (c B).vcomp_eq, ← unitSq_comp (α.naturality f)]

/-- Steps 6-8, the middle block: `(1_U ⊙ₘ (η^F ⊙ₘ κ)) then (η_{α_A} ⊙ₘ (α_{f̂} ⊙ₘ ε_{α_B}))` is
`η_{α_A} ⊙ₘ ((U_{α_A} then η^G) ⊙ₘ U_φ)` (the interchange law column by column, then
`mapEta_vcomp_sq` and `unitSq_vcomp_η_vcomp_ε`). -/
private theorem middle_block {A B : D₀} {f : A ⟶ B} (k : Companion f) :
    vcomp (hcompSq (idSq (unit (F.obj A))) (hcompSq (k.mapEta F)
          (vcomp (unitSq (F.map f)) (c B).η (Category.comp_id (F.map f)) rfl)))
        (hcompSq (c A).η (hcompSq (α.sq k.hat) (c B).ε))
        (Category.id_comp (𝟙 (F.obj A))) ((Category.comp_id _).trans (α.naturality f)) =
      hcompSq (c A).η (hcompSq (vcomp (unitSq (α.app A)) (k.mapEta G) (Category.comp_id (α.app A)) rfl)
        (unitSq (α.app A ≫ G.map f))) := by
  rw [← hcompSq_vcomp (idSq (unit (F.obj A)))
      (hcompSq (k.mapEta F) (vcomp (unitSq (F.map f)) (c B).η (Category.comp_id (F.map f)) rfl))
      (c A).η (hcompSq (α.sq k.hat) (c B).ε) (Category.id_comp (𝟙 (F.obj A)))
      (Category.id_comp (α.app A)) ((Category.comp_id _).trans (α.naturality f)),
    id_vcomp,
    ← hcompSq_vcomp (k.mapEta F) (vcomp (unitSq (F.map f)) (c B).η (Category.comp_id (F.map f)) rfl)
      (α.sq k.hat) (c B).ε (Category.id_comp (α.app A)) (α.naturality f)
      ((Category.comp_id _).trans (α.naturality f)),
    mapEta_vcomp_sq α k, unitSq_vcomp_η_vcomp_ε α c]

/-- Step 9, the right unitor: `(η_{α_A} ⊙ₘ ((U_{α_A} then η^G) ⊙ₘ U_φ)) then (1 ⊙ₘ r_{G f̂})` is
`(1_U ⊙ₘ r_U) then (η_{α_A} ⊙ₘ (U_{α_A} then η^G))` (the interchange law and the naturality of `r` at
`U_{α_A} then η^G`). -/
private theorem right_block {A B : D₀} {f : A ⟶ B} (k : Companion f) :
    vcomp (hcompSq (c A).η (hcompSq
          (vcomp (unitSq (α.app A)) (k.mapEta G) (Category.comp_id (α.app A)) rfl)
          (unitSq (α.app A ≫ G.map f))))
        (hcompSq (idSq (c A).hat) (rightUnitor (G.mapHor k.hat)).hom)
        (Category.id_comp (𝟙 (F.obj A))) (Category.comp_id (α.app A ≫ G.map f)) =
      vcomp (hcompSq (idSq (unit (F.obj A))) (rightUnitor (unit (F.obj A))).hom)
        (hcompSq (c A).η (vcomp (unitSq (α.app A)) (k.mapEta G) (Category.comp_id (α.app A)) rfl))
        (Category.id_comp (𝟙 (F.obj A))) (Category.id_comp (α.app A ≫ G.map f)) := by
  rw [← hcompSq_vcomp (c A).η
      (hcompSq (vcomp (unitSq (α.app A)) (k.mapEta G) (Category.comp_id (α.app A)) rfl)
        (unitSq (α.app A ≫ G.map f)))
      (idSq (c A).hat) (rightUnitor (G.mapHor k.hat)).hom (Category.id_comp (𝟙 (F.obj A)))
      (Category.comp_id (α.app A)) (Category.comp_id (α.app A ≫ G.map f)),
    vcomp_id, rightUnitor_naturality]
  conv_lhs => rw [← id_vcomp (c A).η]
  rw [hcompSq_vcomp (idSq (unit (F.obj A))) (rightUnitor (unit (F.obj A))).hom (c A).η
      (vcomp (unitSq (α.app A)) (k.mapEta G) (Category.comp_id (α.app A)) rfl)
      (Category.id_comp (𝟙 (F.obj A))) (Category.id_comp (α.app A))
      (Category.id_comp (α.app A ≫ G.map f))]

/-- Steps 4-9 assembled: `η_X then hatCell α c f̂ = η_Y`, squares `U_{F A} → α̂_A ⊙ G f̂` over `(𝟙, φ)`,
where the composite is formed through `α.naturality f : F f ≫ α_B = φ`. -/
private theorem compEta_vcomp_hatCell {A B : D₀} {f : A ⟶ B} (k : Companion f) :
    vcomp ((k.map F).compEta (c B)) (α.hatCell c k.hat) (Category.id_comp (𝟙 (F.obj A)))
        ((Category.comp_id _).trans (α.naturality f)) =
      (c A).compEta (k.map G) := by
  show vcomp (vcomp (leftUnitor (unit (F.obj A))).inv
      (vcomp (hcompSq (k.mapEta F) (unitSq (F.map f))) (hcompSq (idSq (F.mapHor k.hat)) (c B).η)
        (Category.id_comp (𝟙 (F.obj A))) rfl)
      (Category.id_comp (𝟙 (F.obj A))) (Category.id_comp (F.map f ≫ α.app B)))
    (vcomp (leftUnitor (F.mapHor k.hat ⊙ (c B).hat)).inv
      (vcomp (hcompSq (c A).η (hcompSq (α.sq k.hat) (c B).ε))
        (hcompSq (idSq (c A).hat) (rightUnitor (G.mapHor k.hat)).hom)
        (Category.comp_id (𝟙 (F.obj A))) (Category.comp_id (𝟙 (G.obj B))))
      (Category.comp_id (𝟙 (F.obj A))) (Category.comp_id (𝟙 (G.obj B))))
    (Category.id_comp (𝟙 (F.obj A))) ((Category.comp_id _).trans (α.naturality f)) =
    vcomp (leftUnitor (unit (F.obj A))).inv
      (vcomp (hcompSq (c A).η (unitSq (α.app A))) (hcompSq (idSq (c A).hat) (k.mapEta G))
        (Category.id_comp (𝟙 (F.obj A))) rfl)
      (Category.id_comp (𝟙 (F.obj A))) (Category.id_comp (α.app A ≫ G.map f))
  -- step 4: the two rows of `η_X` collapse to `η^F ⊙ₘ κ`
  rw [← hcompSq_vcomp (k.mapEta F) (unitSq (F.map f)) (idSq (F.mapHor k.hat)) (c B).η
      (Category.id_comp (𝟙 (F.obj A))) (Category.comp_id (F.map f)) rfl, vcomp_id]
  -- `l⁻¹ then ((η^F ⊙ₘ κ) then hatCell)`
  rw [vcomp_assoc (leftUnitor (unit (F.obj A))).inv
      (hcompSq (k.mapEta F) (vcomp (unitSq (F.map f)) (c B).η (Category.comp_id (F.map f)) rfl)) _
      (Category.id_comp (𝟙 (F.obj A))) (Category.id_comp (F.map f ≫ α.app B))
      (Category.id_comp (𝟙 (F.obj A))) ((Category.comp_id _).trans (α.naturality f))
      (Category.id_comp (𝟙 (F.obj A))) ((Category.comp_id _).trans (α.naturality f))
      (Category.id_comp (𝟙 (F.obj A))) (Category.id_comp (α.app A ≫ G.map f))]
  refine congrArg (fun (Z : Sq (𝟙 (F.obj A)) (α.app A ≫ G.map f) (unit (F.obj A) ⊙ unit (F.obj A))
      ((c A).hat ⊙ G.mapHor k.hat)) => vcomp (leftUnitor (unit (F.obj A))).inv Z
        (Category.id_comp (𝟙 (F.obj A))) (Category.id_comp (α.app A ≫ G.map f))) ?_
  -- step 5: `((η^F ⊙ₘ κ) then l⁻¹) then (middle then right)`, and the naturality of `l`
  rw [← vcomp_assoc
      (hcompSq (k.mapEta F) (vcomp (unitSq (F.map f)) (c B).η (Category.comp_id (F.map f)) rfl))
      (leftUnitor (F.mapHor k.hat ⊙ (c B).hat)).inv
      (vcomp (hcompSq (c A).η (hcompSq (α.sq k.hat) (c B).ε))
        (hcompSq (idSq (c A).hat) (rightUnitor (G.mapHor k.hat)).hom)
        (Category.comp_id (𝟙 (F.obj A))) (Category.comp_id (𝟙 (G.obj B))))
      (Category.comp_id (𝟙 (F.obj A))) (Category.comp_id (F.map f ≫ α.app B))
      (Category.comp_id (𝟙 (F.obj A))) (Category.comp_id (𝟙 (G.obj B)))
      (Category.id_comp (𝟙 (F.obj A))) ((Category.comp_id _).trans (α.naturality f))
      (Category.id_comp (𝟙 (F.obj A))) ((Category.comp_id _).trans (α.naturality f)),
    vcomp_leftUnitor_inv_eq]
  -- `l⁻¹ then (((1 ⊙ₘ (η^F ⊙ₘ κ)) then middle) then right)`
  rw [vcomp_assoc (leftUnitor (unit (F.obj A) ⊙ unit (F.obj A))).inv
      (hcompSq (idSq (unit (F.obj A))) (hcompSq (k.mapEta F)
        (vcomp (unitSq (F.map f)) (c B).η (Category.comp_id (F.map f)) rfl))) _
      (Category.id_comp (𝟙 (F.obj A))) (Category.id_comp (F.map f ≫ α.app B))
      (Category.id_comp (𝟙 (F.obj A))) ((Category.comp_id _).trans (α.naturality f))
      (Category.id_comp (𝟙 (F.obj A))) ((Category.comp_id _).trans (α.naturality f))
      (Category.id_comp (𝟙 (F.obj A))) (Category.id_comp (α.app A ≫ G.map f)),
    ← vcomp_assoc
      (hcompSq (idSq (unit (F.obj A))) (hcompSq (k.mapEta F)
        (vcomp (unitSq (F.map f)) (c B).η (Category.comp_id (F.map f)) rfl)))
      (hcompSq (c A).η (hcompSq (α.sq k.hat) (c B).ε))
      (hcompSq (idSq (c A).hat) (rightUnitor (G.mapHor k.hat)).hom)
      (Category.id_comp (𝟙 (F.obj A))) ((Category.comp_id _).trans (α.naturality f))
      (Category.comp_id (𝟙 (F.obj A))) (Category.comp_id (𝟙 (G.obj B)))
      (Category.id_comp (𝟙 (F.obj A))) (Category.comp_id (α.app A ≫ G.map f))
      (Category.id_comp (𝟙 (F.obj A))) ((Category.comp_id _).trans (α.naturality f)),
    -- steps 6-9
    middle_block α c k, right_block α c k,
    ← vcomp_assoc (leftUnitor (unit (F.obj A) ⊙ unit (F.obj A))).inv
      (hcompSq (idSq (unit (F.obj A))) (rightUnitor (unit (F.obj A))).hom)
      (hcompSq (c A).η (vcomp (unitSq (α.app A)) (k.mapEta G) (Category.comp_id (α.app A)) rfl))
      (Category.comp_id (𝟙 (F.obj A))) (Category.comp_id (𝟙 (F.obj A)))
      (Category.id_comp (𝟙 (F.obj A))) (Category.id_comp (α.app A ≫ G.map f))
      (Category.id_comp (𝟙 (F.obj A))) (Category.id_comp (α.app A ≫ G.map f))
      (Category.id_comp (𝟙 (F.obj A))) (Category.id_comp (α.app A ≫ G.map f)),
    unit_block, id_vcomp,
    -- the right-hand side is `η_Y`'s two rows, collapsed the same way
    ← hcompSq_vcomp (c A).η (unitSq (α.app A)) (idSq (c A).hat) (k.mapEta G)
      (Category.id_comp (𝟙 (F.obj A))) (Category.comp_id (α.app A)) rfl, vcomp_id]

/-- Step 3 with the cast removed: `η_{X.cast} then hatCell = η_Y` (the cast pads `η_X` with an identity
square, `Companion.cast`; `vcomp_assoc` and `id_vcomp` remove it). -/
private theorem cast_η_vcomp_hatCell {A B : D₀} {f : A ⟶ B} (k : Companion f) :
    vcomp (((k.map F).comp (c B)).cast (α.naturality f)).η (α.hatCell c k.hat)
        (Category.id_comp (𝟙 (F.obj A))) (Category.comp_id (α.app A ≫ G.map f)) =
      ((c A).comp (k.map G)).η :=
  (vcomp_idSq_vcomp _ _ _ _ _ _ _ _).trans (compEta_vcomp_hatCell α c k)

/-- (3.9) for the pair `(X.cast, Y)` and the hat cell: `η_{X.cast} then hatCell then ε_Y = U_φ`
(`cast_η_vcomp_hatCell`, then (C1) for `Y`, `Companion.comp_vcomp_eq`). -/
private theorem cast_η_vcomp_hatCell_vcomp_ε {A B : D₀} {f : A ⟶ B} (k : Companion f) :
    vcomp (vcomp (((k.map F).comp (c B)).cast (α.naturality f)).η (α.hatCell c k.hat)
        (Category.id_comp (𝟙 (F.obj A))) (Category.comp_id (α.app A ≫ G.map f)))
      ((c A).comp (k.map G)).ε (Category.id_comp (α.app A ≫ G.map f))
      (Category.comp_id (α.app A ≫ G.map f)) =
      unitSq (α.app A ≫ G.map f) := by
  rw [cast_η_vcomp_hatCell α c k]
  exact Companion.comp_vcomp_eq (c A) (k.map G)

end NaturalityProof

namespace Transformation

variable {F G : DoubleFunctor D₀ E₀}

/-! ### The claim: the hat cell at a companion 1-cell is `θ` -/

section Companions

variable (α : Transformation F G) (c : ∀ A, Companion (α.app A))

/-- **Shulman, Lemma 4.10** (`thm:theta-nat`, lines 1619-1641; DAG node `shulman_symmetric_4_10`,
the CLAIM). For a transformation `α : F ⇒ G` (not assumed invertible), a family `c` of companion
structures on its components and a companion `k = (f̂, ε_f, η_f)` of `f : A ⟶ B` in `D`, the oplax 2-cell
`α̂_{f̂} = hatCell α c f̂ : F f̂ ⊙ α̂_B → α̂_A ⊙ G f̂` of the hat equals `θ_{X,Y}`, where
`X = (k.map F).comp (c B)` is the composite structure (3.13) of the transported structure (3.16) on
`F f̂` with `c B`, a companion of `F f ≫ α_B`, cast along `α.naturality f : F f ≫ α_B = α_A ≫ G f`, and
`Y = (c A).comp (k.map G)` the composite of `c A` with the transport on `G f̂`, a companion of
`α_A ≫ G f`. Write `φ := α_A ≫ G f`.

Proof (the node's steps 1-10).
1. *Setup.* `ε_{α_A} : α̂_A → U_{G A}` over `(α_A, 1)`, `η_{α_A} : U_{F A} → α̂_A` over `(1, α_A)`, likewise at `B`
   (the family `c`). `ε^F := F(ε_f)` then `F_U⁻¹`, `η^F := F_U` then `F(η_f)` (`Companion.mapEps`,
   `mapEta`), likewise `ε^G`, `η^G`. By `Companion.comp`, `ε_X = (ε^F ⊙ₘ 1_{α̂_B})` then `(U_{α_B} ⊙ₘ ε_{α_B})`
   then `l_{U_{G B}}` and `η_X = l_{U_{F A}}⁻¹` then `(η^F ⊙ₘ U_{F f})` then `(1_{F f̂} ⊙ₘ η_{α_B})`;
   `ε_Y = (ε_{α_A} ⊙ₘ 1_{G f̂})` then `(U_{G f} ⊙ₘ ε^G)` then `l_{U_{G B}}` and `η_Y = l_{U_{F A}}⁻¹` then
   `(η_{α_A} ⊙ₘ U_{α_A})` then `(1_{α̂_A} ⊙ₘ η^G)`. The cast changes neither the 1-cell nor, up to the
   boundary witnesses, the squares (`Companion.cast`: `ε`, `η` composed with identity squares), so by
   `theta_cast_eq`'s pattern (`vcomp_cast_left`, `id_vcomp`/`vcomp_id`) the (3.9) composite for
   `(X.cast _, Y)` is `η_X` then `α̂_{f̂}` then `ε_Y` with the witnesses carrying `α.naturality f`.
2. *The cell.* `hatCell α c f̂ = l_{F f̂ ⊙ α̂_B}⁻¹` then `(η_{α_A} ⊙ₘ (α_{f̂} ⊙ₘ ε_{α_B}))` then `(1_{α̂_A} ⊙ₘ r_{G f̂})`,
   where `α_{f̂} = α.sq f̂ : F f̂ → G f̂` over `(α_A, α_B)`; globular. (Shulman's bracketing
   `(η ⊙ α_{f̂}) ⊙ ε` differs from the library's `η ⊙ (α_{f̂} ⊙ ε)` by an associator; coherence of
   `H(E)`, so the choice does not matter.)
3. *Strategy.* By `Companion.thetaHom_unique (X.cast _) Y (hatCell α c f̂)` it suffices to show
   `η_X` then `hatCell α c f̂` then `ε_Y = U_φ` (Shulman: "substituting (eq:oplax-2cell) for `θ` in
   (eq:comp-iso)").
4. *Collapse `η_X`, `ε_Y`* by the interchange law (`hcompSq_vcomp`): `(η^F ⊙ₘ U_{F f})` then
   `(1_{F f̂} ⊙ₘ η_{α_B}) = η^F ⊙ₘ κ` with `κ := U_{F f}` then `η_{α_B} : U_{F A} → α̂_B` over `(F f, F f ≫ α_B)`;
   `(ε_{α_A} ⊙ₘ 1_{G f̂})` then `(U_{G f} ⊙ₘ ε^G) = λ ⊙ₘ ε^G` with `λ := ε_{α_A}` then `U_{G f} : α̂_A → U_{G B}` over
   `(α_A ≫ G f, 1)`. So `η_X = l⁻¹` then `(η^F ⊙ₘ κ)` and `ε_Y = (λ ⊙ₘ ε^G)` then `l`.
5. *Unitors outward* by their naturality in squares (`leftUnitor_naturality`, `rightUnitor_naturality`,
   `hcompSq_vcomp` with `κ = 1_{U_{F A}}` then `κ`): `(η^F ⊙ₘ κ)` then `l_{F f̂ ⊙ α̂_B}⁻¹`
   `= (l_{U_{F A}}⁻¹ ⊙ₘ 1_{U_{F A}})` then `((1_{U_{F A}} ⊙ₘ η^F) ⊙ₘ κ)` (with the associator of `H(E)` between the
   two bracketings), and `(1_{α̂_A} ⊙ₘ r_{G f̂})` then `(λ ⊙ₘ ε^G) = ((λ ⊙ₘ ε^G) ⊙ₘ 1_{U_{G B}})` then
   `r_{U_{G B} ⊙ U_{G B}}`. Hence `η_X` then `α̂_{f̂}` then `ε_Y = l⁻¹` then `(l⁻¹ ⊙ₘ 1)` then `Π` then `r` then `l`,
   with `Π := ((1 ⊙ₘ η^F) ⊙ₘ κ)` then `((η_{α_A} ⊙ₘ α_{f̂}) ⊙ₘ ε_{α_B})` then `((λ ⊙ₘ ε^G) ⊙ₘ 1)`, rows
   `(U ⊙ U) ⊙ U → (U_{F A} ⊙ F f̂) ⊙ α̂_B → (α̂_A ⊙ G f̂) ⊙ U_{G B} → (U ⊙ U) ⊙ U`.
6. *Interchange column by column* (`hcompSq_vcomp` twice): `Π = (C₁ ⊙ₘ C₂) ⊙ₘ C₃` with
   `C₁ = 1_{U_{F A}}` then `η_{α_A}` then `λ`, `C₂ = η^F` then `α_{f̂}` then `ε^G`, `C₃ = κ` then `ε_{α_B}` then `1_{U_{G B}}`;
   the vertical boundaries match column by column.
7. *Outer columns* by (C1) (`Companion.vcomp_eq`) for `c A`, `c B` and `unitSq_comp`:
   `C₁ = (η_{α_A}` then `ε_{α_A})` then `U_{G f} = U_{α_A}` then `U_{G f} = U_φ`;
   `C₃ = U_{F f}` then `(η_{α_B}` then `ε_{α_B}) = U_{F f}` then `U_{α_B} = U_{F f ≫ α_B} = U_φ` (by `α.naturality f`).
8. *Middle column* by the naturality of `α₁` at the square `η_f` and (T2): `η^F` then `α_{f̂}`
   `= F_U` then `F(η_f)` then `α_{f̂} = F_U` then `α_{U_A}` then `G(η_f)` (`sq_naturality` at `η_f`)
   `= U_{α_A}` then `G_U` then `G(η_f)` (`sq_unit` at `A`) `= U_{α_A}` then `η^G`; so
   `C₂ = U_{α_A}` then `(η^G` then `ε^G) = U_{α_A}` then `U_{G f}` ((C1) for `k.map G`, `Companion.map_vcomp_eq`)
   `= U_φ`.
9. *Assemble.* `Π = (U_φ ⊙ₘ U_φ) ⊙ₘ U_φ`; by the naturality of `r` at `U_φ ⊙ₘ U_φ`, of `l` at `U_φ`, and of `r`
   at the globular `l_{U_{F A}}⁻¹`, the whole composite is `l⁻¹` then `r` then `l⁻¹` then `l` then `U_φ`
   `= l_{U_{F A}}⁻¹` then `r_{U_{F A}}` then `U_φ = U_φ`, since `l_{U} = r_{U}` on a unit 1-cell
   (`leftUnitor_unit_eq_rightUnitor_unit`, Mathlib's `unitors_equal` in `H(E)`).
10. *Conclusion.* By step 3, `hatCell α c f̂ = θ_{X,Y}`; in particular it is invertible with inverse
    `θ_{Y,X}` (`hatCell_gcomp_theta`, `theta_gcomp_hatCell`, `hatCellIso` below; Lemma 3.11 with 3.10),
    for every `α`. For an invertible `e` this inverse is the `inv` of `(hatOf e c).naturality f̂`
    (`hatCellInv`), both being inverses of one 2-cell. -/
theorem hat_naturality_eq_theta {A B : D₀} {f : A ⟶ B} (k : Companion f) :
    α.hatCell c k.hat =
      Companion.thetaHom (((k.map F).comp (c B)).cast (α.naturality f)) ((c A).comp (k.map G)) :=
  Companion.thetaHom_unique (((k.map F).comp (c B)).cast (α.naturality f)) ((c A).comp (k.map G))
    (α.hatCell c k.hat) (cast_η_vcomp_hatCell_vcomp_ε α c k)

/-- `α̂_{f̂}` then `θ_{Y,X}` is the identity of `F f̂ ⊙ α̂_B` (the node's step 10, "in particular `α̂_{f̂}` is
invertible, with inverse `θ_{Y,X}`"): by `hat_naturality_eq_theta` and `Companion.thetaHom_hom_inv_id`. -/
theorem hatCell_gcomp_theta {A B : D₀} {f : A ⟶ B} (k : Companion f) :
    gcomp (α.hatCell c k.hat)
        (Companion.thetaHom ((c A).comp (k.map G)) (((k.map F).comp (c B)).cast (α.naturality f))) =
      idSq (F.mapHor k.hat ⊙ (c B).hat) := by
  rw [hat_naturality_eq_theta]
  exact Companion.thetaHom_hom_inv_id _ _

/-- `θ_{Y,X}` then `α̂_{f̂}` is the identity of `α̂_A ⊙ G f̂` (the node's step 10): by
`hat_naturality_eq_theta` and `Companion.thetaHom_hom_inv_id`. -/
theorem theta_gcomp_hatCell {A B : D₀} {f : A ⟶ B} (k : Companion f) :
    gcomp (Companion.thetaHom ((c A).comp (k.map G)) (((k.map F).comp (c B)).cast (α.naturality f)))
        (α.hatCell c k.hat) =
      idSq ((c A).hat ⊙ G.mapHor k.hat) := by
  rw [hat_naturality_eq_theta]
  exact Companion.thetaHom_hom_inv_id _ _

/-- The hat cell at a companion 1-cell as a globular isomorphism `F f̂ ⊙ α̂_B ≅ α̂_A ⊙ G f̂`, with
`hom = α̂_{f̂}` and `inv = θ_{Y,X}` (the node's step 10, for any `α`, invertible or not). -/
def hatCellIso {A B : D₀} {f : A ⟶ B} (k : Companion f) :
    GlobularIso (F.mapHor k.hat ⊙ (c B).hat) ((c A).hat ⊙ G.mapHor k.hat) where
  hom := α.hatCell c k.hat
  inv := Companion.thetaHom ((c A).comp (k.map G)) (((k.map F).comp (c B)).cast (α.naturality f))
  hom_inv_id := hatCell_gcomp_theta α c k
  inv_hom_id := theta_gcomp_hatCell α c k

@[simp] theorem hatCellIso_hom {A B : D₀} {f : A ⟶ B} (k : Companion f) :
    (hatCellIso α c k).hom = α.hatCell c k.hat := rfl

end Companions

/-! ### Instances for the hats of Theorem 4.6 -/

section Hats

/-- Lemma 4.10 for the strong transformation `hatOf e c : H(F) ⟶ H(G)` of an invertible `e : F ≅ G`
in any family `c` (Theorem 4.6 (i), module `Hat`): its naturality 2-cell at the 1-cell `f̂` of `H(D)`
is `θ_{X,Y}`. The naturality `hom` is `e.hom.hatCell c f̂` by definition (`hatOf_naturality_hom`), so
this is `hat_naturality_eq_theta` at `α := e.hom`. -/
theorem hatOf_naturality_hom_eq_theta (e : F ≅ G) (c : ∀ A, Companion (e.hom.app A))
    {A B : D₀} {f : A ⟶ B} (k : Companion f) :
    ((hatOf e c).naturality (a := ⟨A⟩) (b := ⟨B⟩) k.hat).hom =
      Companion.thetaHom (((k.map F).comp (c B)).cast (e.hom.naturality f))
        ((c A).comp (k.map G)) :=
  hat_naturality_eq_theta e.hom c k

variable [Fibrant.{w₂, v₂', v₂, u₂} E₀]

/-- Lemma 4.10 for the hat `hat e = α̂` in the chosen companions (Theorem 4.6 (i)): the
pseudonaturality 2-cell of `α̂` at a companion 1-cell `f̂` is the `θ` between the composite companion
structures `X = (F f̂, 3.16).comp (α̂_B, chosen)` and `Y = (α̂_A, chosen).comp (G f̂, 3.16)` of
`α_A ≫ G f = F f ≫ α_B` — the form `shulman_symmetric_5_1` (steps 6, 7, 10, 11) and the closure clause
of `lem_theta_assoc` use. -/
theorem hat_naturality_hom_eq_theta (e : F ≅ G) {A B : D₀} {f : A ⟶ B} (k : Companion f) :
    ((hat e).naturality (a := ⟨A⟩) (b := ⟨B⟩) k.hat).hom =
      Companion.thetaHom
        (((k.map F).comp (Fibrant.companion (e.hom.app B))).cast (e.hom.naturality f))
        ((Fibrant.companion (e.hom.app A)).comp (k.map G)) :=
  hatOf_naturality_hom_eq_theta e _ k

/-- Lemma 4.10 for the check `check e = α̌ : H(G) ⟶ H(F)` of Theorem 4.6 (ii) at a COMPANION 1-cell `f̂`
(the form the node `lem_theta_conjoint_cells` (3) invokes): `check e` is the hat of `e.symm` in the
companion structures `c20 e A` of `α_A⁻¹` carried by the chosen conjoints `α̌_A` (Lemma 3.20), so its
naturality 2-cell at `f̂`, `hatCell e.inv (c20 e) f̂ : G f̂ ⊙ α̌_B → α̌_A ⊙ F f̂`, is the `θ` between
`(k.map G).comp (c20 e B)` and `(c20 e A).comp (k.map F)`, companions of `G f ≫ α_B⁻¹ = α_A⁻¹ ≫ F f`:
`hat_naturality_eq_theta` at `α := e.inv`, `c := c20 e`. No dual is needed for this. -/
theorem check_naturality_hom_eq_theta (e : F ≅ G) {A B : D₀} {f : A ⟶ B} (k : Companion f) :
    ((check e).naturality (a := ⟨A⟩) (b := ⟨B⟩) k.hat).hom =
      Companion.thetaHom (((k.map G).comp (c20 e B)).cast (e.inv.naturality f))
        ((c20 e A).comp (k.map F)) :=
  hat_naturality_eq_theta e.inv (c20 e) k

end Hats

/-! ### The dual: the lax cell of the conjoint transformation at a conjoint 1-cell is a conjoint-θ -/

section Conjoints

variable (α : Transformation F G) (k : ∀ A, Conjoint (α.app A))

/-- The **check cell** of a transformation `α : F ⇒ G` at a horizontal 1-cell `M : A ⇸ B`, for a
family `k` of conjoint structures on the components `α_A`: the hop-dual of `hatCell` (Shulman's
(eq:oplax-2cell) read in `E^{hop}`), the 2-cell of the lax conjoint transformation `α̌ : H(G) ⇒ H(F)`
of Theorem 4.6 (ii) at the cell level, for a general `α` (not assumed invertible):
`r⁻¹` then `((ε'_{α_A} ⊙ₘ α_M) ⊙ₘ η'_{α_B})` then `(l_{G M} ⊙ₘ 1_{α̌_B})`, a globular square
`α̌_A ⊙ F M → G M ⊙ α̌_B` (1-cells `G A ⇸ F B`), where `ε'_{α_A} : α̌_A → U_{G A}` is over `(𝟙, α_A)`,
`α_M : F M → G M` over `(α_A, α_B)` and `η'_{α_B} : U_{F B} → α̌_B` over `(α_B, 𝟙)`, so their horizontal
composite is a globular square `(α̌_A ⊙ F M) ⊙ U_{F B} → (U_{G A} ⊙ G M) ⊙ α̌_B`, which the right unitor
of `α̌_A ⊙ F M` and the left unitor of `G M` (whiskered by `α̌_B`) bring to the stated boundary.
For an invertible `e`, the check `check e` of module `Hat` is the hat of `e.symm` in the companion
structures `c20 e` (Lemma 3.20) and its naturality cell is `hatCell e.inv (c20 e) M`, built from the
squares of `e.inv`; it is not this pasting (which uses the squares of `e.hom`), and the main theorem
applies to it directly (`check_naturality_hom_eq_theta`). -/
def checkCell {A B : D₀} (M : Hor A B) :
    Sq (𝟙 (G.obj A)) (𝟙 (F.obj B)) ((k A).check ⊙ F.mapHor M) (G.mapHor M ⊙ (k B).check) :=
  gcomp (rightUnitor ((k A).check ⊙ F.mapHor M)).inv
    (gcomp (hcompSq (hcompSq (k A).ε' (α.sq M)) (k B).η')
      (hcompSq (leftUnitor (G.mapHor M)).hom (idSq (k B).check)))

end Conjoints

end Transformation

/-! ### The proof of the dual (the node's step 13), as private lemmas: the computation of
`compEta_vcomp_hatCell` read in `E^{hop}`, i.e. with `ε'`, `η'`, the two vertical boundaries
exchanged and `l ↔ r`; outside `namespace Transformation` for the same reason as above. -/

section NaturalityProofDual

variable {F G : DoubleFunctor D₀ E₀} (α : Transformation F G) (k : ∀ A, Conjoint (α.app A))

/-! #### The dual, read in `E^{hop}`: the same computation with `ε'`, `η'`, the roles of the two
vertical boundaries exchanged, `l ↔ r`. -/

/-- Coherence in any bicategory: `λ_{1_a} ▷ 1_a = ρ_{1_a ≫ 1_a}` (both structural). -/
private theorem whiskerRight_leftUnitor_unit {𝔹 : Type u₂} [Bicategory.{w₂, v₂'} 𝔹] (a : 𝔹) :
    (λ_ (𝟙 a)).hom ▷ 𝟙 a = (ρ_ (𝟙 a ≫ 𝟙 a)).hom := by
  bicategory_coherence

/-- The structural residue of the dual: `r_{U ⊙ U}⁻¹` then `(l_U ⊙ₘ 1_U)` is the identity of `U ⊙ U`. -/
private theorem unit_block' (A' : E₀) :
    vcomp (rightUnitor (unit A' ⊙ unit A')).inv (hcompSq (leftUnitor (unit A')).hom (idSq (unit A')))
        (Category.comp_id (𝟙 A')) (Category.comp_id (𝟙 A')) =
      idSq (unit A' ⊙ unit A') := by
  rw [show hcompSq (leftUnitor (unit A')).hom (idSq (unit A')) =
      (rightUnitor (unit A' ⊙ unit A')).hom from
    whiskerRight_leftUnitor_unit (𝔹 := Horizontal E₀) ⟨A'⟩]
  exact (rightUnitor (unit A' ⊙ unit A')).inv_hom_id

/-- The naturality of `r` at a square `β : M → N` over `(g, 𝟙)`, solved for `β then r_N⁻¹`:
`β then r_N⁻¹ = r_M⁻¹ then (β ⊙ₘ 1_U)`. -/
private theorem vcomp_rightUnitor_inv_eq {A A' B : D₀} {g : A ⟶ A'} {M : Hor A B} {N : Hor A' B}
    (β : Sq g (𝟙 B) M N) :
    vcomp β (rightUnitor N).inv (Category.comp_id g) (Category.comp_id (𝟙 B)) =
      vcomp (rightUnitor M).inv (hcompSq β (idSq (unit B))) (Category.id_comp g)
        (Category.id_comp (𝟙 B)) := by
  rw [← unitSq_id]
  exact ((rightUnitor M).inv_vcomp_eq_vcomp_inv (rightUnitor N) (rightUnitor_naturality β)).symm

/-- The dual of step 8: `η'^F then α_{f̌} = U_{α_A} then η'^G`, squares `U_{F A} → G f̌` over `(φ, α_A)`
(`sq_naturality'` at `η'_f`, then `sq_unit`). -/
private theorem mapEta_vcomp_sq' {A B : D₀} {f : A ⟶ B} (k' : Conjoint f) :
    vcomp (k'.mapEta F) (α.sq k'.check) (α.naturality f) (Category.id_comp (α.app A)) =
      vcomp (unitSq (α.app A)) (k'.mapEta G) rfl (Category.comp_id (α.app A)) := by
  unfold Conjoint.mapEta
  rw [vcomp_assoc (F.mapUnit A).hom (F.mapSq k'.η' rfl (F.map_id A)) (α.sq k'.check)
      (Category.id_comp (F.map f)) (Category.id_comp (𝟙 (F.obj A))) (α.naturality f)
      (Category.id_comp (α.app A)) (α.naturality f) (Category.id_comp (α.app A))
      (Category.id_comp (α.app A ≫ G.map f)) (Category.id_comp (α.app A)),
    α.sq_naturality' k'.η' rfl (F.map_id A) rfl (G.map_id A) (α.naturality f)
      (Category.id_comp (α.app A)) rfl (Category.comp_id (α.app A)),
    ← vcomp_assoc (F.mapUnit A).hom (α.sq (unit A)) (G.mapSq k'.η' rfl (G.map_id A))
      (Category.id_comp (α.app A)) (Category.id_comp (α.app A)) rfl (Category.comp_id (α.app A))
      rfl (Category.comp_id (α.app A)) (Category.id_comp (α.app A ≫ G.map f))
      (Category.id_comp (α.app A)),
    α.sq_unit A,
    vcomp_assoc (unitSq (α.app A)) (G.mapUnit A).hom (G.mapSq k'.η' rfl (G.map_id A))
      (Category.comp_id (α.app A)) (Category.comp_id (α.app A)) (Category.id_comp (G.map f))
      (Category.id_comp (𝟙 (G.obj A))) rfl (Category.comp_id (α.app A)) rfl
      (Category.comp_id (α.app A))]

/-- The dual of step 7: `(U_{F f} then η'_{α_B}) then ε'_{α_B} = U_{F f} then U_{α_B} = U_φ`
((C1') for `α̌_B`). -/
private theorem unitSq_vcomp_η'_vcomp_ε' {A B : D₀} {f : A ⟶ B} :
    vcomp (vcomp (unitSq (F.map f)) (k B).η' rfl (Category.comp_id (F.map f))) (k B).ε'
        ((Category.comp_id _).trans (α.naturality f)) (α.naturality f) =
      unitSq (α.app A ≫ G.map f) := by
  rw [vcomp_assoc (unitSq (F.map f)) (k B).η' (k B).ε' rfl (Category.comp_id (F.map f))
      (Category.comp_id (α.app B)) (Category.id_comp (α.app B))
      ((Category.comp_id _).trans (α.naturality f)) (α.naturality f) (α.naturality f)
      (α.naturality f),
    (k B).vcomp_eq, ← unitSq_comp (α.naturality f)]

/-- The dual of steps 6-8: `((κ' ⊙ₘ η'^F) ⊙ₘ 1_U) then ((ε'_{α_A} ⊙ₘ α_{f̌}) ⊙ₘ η'_{α_A})` is
`(U_φ ⊙ₘ (U_{α_A} then η'^G)) ⊙ₘ η'_{α_A}`. -/
private theorem middle_block' {A B : D₀} {f : A ⟶ B} (k' : Conjoint f) :
    vcomp (hcompSq (hcompSq (vcomp (unitSq (F.map f)) (k B).η' rfl (Category.comp_id (F.map f)))
          (k'.mapEta F)) (idSq (unit (F.obj A))))
        (hcompSq (hcompSq (k B).ε' (α.sq k'.check)) (k A).η')
        ((Category.comp_id _).trans (α.naturality f)) (Category.id_comp (𝟙 (F.obj A))) =
      hcompSq (hcompSq (unitSq (α.app A ≫ G.map f))
        (vcomp (unitSq (α.app A)) (k'.mapEta G) rfl (Category.comp_id (α.app A)))) (k A).η' := by
  rw [← hcompSq_vcomp
      (hcompSq (vcomp (unitSq (F.map f)) (k B).η' rfl (Category.comp_id (F.map f))) (k'.mapEta F))
      (idSq (unit (F.obj A))) (hcompSq (k B).ε' (α.sq k'.check)) (k A).η'
      ((Category.comp_id _).trans (α.naturality f)) (Category.id_comp (α.app A))
      (Category.id_comp (𝟙 (F.obj A))),
    id_vcomp,
    ← hcompSq_vcomp (vcomp (unitSq (F.map f)) (k B).η' rfl (Category.comp_id (F.map f)))
      (k'.mapEta F) (k B).ε' (α.sq k'.check) ((Category.comp_id _).trans (α.naturality f))
      (α.naturality f) (Category.id_comp (α.app A)),
    unitSq_vcomp_η'_vcomp_ε' α k, mapEta_vcomp_sq' α k']

/-- The dual of step 9: `((U_φ ⊙ₘ (U_{α_A} then η'^G)) ⊙ₘ η'_{α_A}) then (l_{G f̌} ⊙ₘ 1)` is
`(l_U ⊙ₘ 1_U) then ((U_{α_A} then η'^G) ⊙ₘ η'_{α_A})`. -/
private theorem right_block' {A B : D₀} {f : A ⟶ B} (k' : Conjoint f) :
    vcomp (hcompSq (hcompSq (unitSq (α.app A ≫ G.map f))
          (vcomp (unitSq (α.app A)) (k'.mapEta G) rfl (Category.comp_id (α.app A)))) (k A).η')
        (hcompSq (leftUnitor (G.mapHor k'.check)).hom (idSq (k A).check))
        (Category.comp_id (α.app A ≫ G.map f)) (Category.id_comp (𝟙 (F.obj A))) =
      vcomp (hcompSq (leftUnitor (unit (F.obj A))).hom (idSq (unit (F.obj A))))
        (hcompSq (vcomp (unitSq (α.app A)) (k'.mapEta G) rfl (Category.comp_id (α.app A))) (k A).η')
        (Category.id_comp (α.app A ≫ G.map f)) (Category.id_comp (𝟙 (F.obj A))) := by
  rw [← hcompSq_vcomp
      (hcompSq (unitSq (α.app A ≫ G.map f))
        (vcomp (unitSq (α.app A)) (k'.mapEta G) rfl (Category.comp_id (α.app A))))
      (k A).η' (leftUnitor (G.mapHor k'.check)).hom (idSq (k A).check)
      (Category.comp_id (α.app A ≫ G.map f)) (Category.comp_id (α.app A))
      (Category.id_comp (𝟙 (F.obj A))),
    vcomp_id, leftUnitor_naturality]
  conv_lhs => rw [← id_vcomp (k A).η']
  rw [hcompSq_vcomp (leftUnitor (unit (F.obj A))).hom (idSq (unit (F.obj A)))
      (vcomp (unitSq (α.app A)) (k'.mapEta G) rfl (Category.comp_id (α.app A))) (k A).η'
      (Category.id_comp (α.app A ≫ G.map f)) (Category.id_comp (α.app A))
      (Category.id_comp (𝟙 (F.obj A)))]

/-- The dual of steps 4-9 assembled: `η'_{X'} then checkCell α k f̌ = η'_{Y'}`, squares
`U_{F A} → G f̌ ⊙ α̌_A` over `(φ, 𝟙)`. -/
private theorem compEta_vcomp_checkCell {A B : D₀} {f : A ⟶ B} (k' : Conjoint f) :
    vcomp ((k'.map F).compEta (k B)) (α.checkCell k k'.check)
        ((Category.comp_id _).trans (α.naturality f)) (Category.id_comp (𝟙 (F.obj A))) =
      (k A).compEta (k'.map G) := by
  show vcomp (vcomp (rightUnitor (unit (F.obj A))).inv
      (vcomp (hcompSq (unitSq (F.map f)) (k'.mapEta F)) (hcompSq (k B).η' (idSq (F.mapHor k'.check)))
        rfl (Category.id_comp (𝟙 (F.obj A))))
      (Category.id_comp (F.map f ≫ α.app B)) (Category.id_comp (𝟙 (F.obj A))))
    (vcomp (rightUnitor ((k B).check ⊙ F.mapHor k'.check)).inv
      (vcomp (hcompSq (hcompSq (k B).ε' (α.sq k'.check)) (k A).η')
        (hcompSq (leftUnitor (G.mapHor k'.check)).hom (idSq (k A).check))
        (Category.comp_id (𝟙 (G.obj B))) (Category.comp_id (𝟙 (F.obj A))))
      (Category.comp_id (𝟙 (G.obj B))) (Category.comp_id (𝟙 (F.obj A))))
    ((Category.comp_id _).trans (α.naturality f)) (Category.id_comp (𝟙 (F.obj A))) =
    vcomp (rightUnitor (unit (F.obj A))).inv
      (vcomp (hcompSq (unitSq (α.app A)) (k A).η') (hcompSq (k'.mapEta G) (idSq (k A).check))
        rfl (Category.id_comp (𝟙 (F.obj A))))
      (Category.id_comp (α.app A ≫ G.map f)) (Category.id_comp (𝟙 (F.obj A)))
  -- the two rows of `η'_{X'}` collapse to `κ' ⊙ₘ η'^F`
  rw [← hcompSq_vcomp (unitSq (F.map f)) (k'.mapEta F) (k B).η' (idSq (F.mapHor k'.check)) rfl
      (Category.comp_id (F.map f)) (Category.id_comp (𝟙 (F.obj A))), vcomp_id]
  -- `r⁻¹ then ((κ' ⊙ₘ η'^F) then checkCell)`
  rw [vcomp_assoc (rightUnitor (unit (F.obj A))).inv
      (hcompSq (vcomp (unitSq (F.map f)) (k B).η' rfl (Category.comp_id (F.map f))) (k'.mapEta F)) _
      (Category.id_comp (F.map f ≫ α.app B)) (Category.id_comp (𝟙 (F.obj A)))
      ((Category.comp_id _).trans (α.naturality f)) (Category.id_comp (𝟙 (F.obj A)))
      ((Category.comp_id _).trans (α.naturality f)) (Category.id_comp (𝟙 (F.obj A)))
      (Category.id_comp (α.app A ≫ G.map f)) (Category.id_comp (𝟙 (F.obj A)))]
  refine congrArg (fun (Z : Sq (α.app A ≫ G.map f) (𝟙 (F.obj A)) (unit (F.obj A) ⊙ unit (F.obj A))
      (G.mapHor k'.check ⊙ (k A).check)) => vcomp (rightUnitor (unit (F.obj A))).inv Z
        (Category.id_comp (α.app A ≫ G.map f)) (Category.id_comp (𝟙 (F.obj A)))) ?_
  -- `((κ' ⊙ₘ η'^F) then r⁻¹) then (middle then right)`, and the naturality of `r`
  rw [← vcomp_assoc
      (hcompSq (vcomp (unitSq (F.map f)) (k B).η' rfl (Category.comp_id (F.map f))) (k'.mapEta F))
      (rightUnitor ((k B).check ⊙ F.mapHor k'.check)).inv
      (vcomp (hcompSq (hcompSq (k B).ε' (α.sq k'.check)) (k A).η')
        (hcompSq (leftUnitor (G.mapHor k'.check)).hom (idSq (k A).check))
        (Category.comp_id (𝟙 (G.obj B))) (Category.comp_id (𝟙 (F.obj A))))
      (Category.comp_id (F.map f ≫ α.app B)) (Category.comp_id (𝟙 (F.obj A)))
      (Category.comp_id (𝟙 (G.obj B))) (Category.comp_id (𝟙 (F.obj A)))
      ((Category.comp_id _).trans (α.naturality f)) (Category.id_comp (𝟙 (F.obj A)))
      ((Category.comp_id _).trans (α.naturality f)) (Category.id_comp (𝟙 (F.obj A))),
    vcomp_rightUnitor_inv_eq]
  -- `r⁻¹ then ((((κ' ⊙ₘ η'^F) ⊙ₘ 1) then middle) then right)`
  rw [vcomp_assoc (rightUnitor (unit (F.obj A) ⊙ unit (F.obj A))).inv
      (hcompSq (hcompSq (vcomp (unitSq (F.map f)) (k B).η' rfl (Category.comp_id (F.map f)))
        (k'.mapEta F)) (idSq (unit (F.obj A)))) _
      (Category.id_comp (F.map f ≫ α.app B)) (Category.id_comp (𝟙 (F.obj A)))
      ((Category.comp_id _).trans (α.naturality f)) (Category.id_comp (𝟙 (F.obj A)))
      ((Category.comp_id _).trans (α.naturality f)) (Category.id_comp (𝟙 (F.obj A)))
      (Category.id_comp (α.app A ≫ G.map f)) (Category.id_comp (𝟙 (F.obj A))),
    ← vcomp_assoc
      (hcompSq (hcompSq (vcomp (unitSq (F.map f)) (k B).η' rfl (Category.comp_id (F.map f)))
        (k'.mapEta F)) (idSq (unit (F.obj A))))
      (hcompSq (hcompSq (k B).ε' (α.sq k'.check)) (k A).η')
      (hcompSq (leftUnitor (G.mapHor k'.check)).hom (idSq (k A).check))
      ((Category.comp_id _).trans (α.naturality f)) (Category.id_comp (𝟙 (F.obj A)))
      (Category.comp_id (𝟙 (G.obj B))) (Category.comp_id (𝟙 (F.obj A)))
      (Category.comp_id (α.app A ≫ G.map f)) (Category.id_comp (𝟙 (F.obj A)))
      ((Category.comp_id _).trans (α.naturality f)) (Category.id_comp (𝟙 (F.obj A))),
    middle_block' α k k', right_block' α k k',
    ← vcomp_assoc (rightUnitor (unit (F.obj A) ⊙ unit (F.obj A))).inv
      (hcompSq (leftUnitor (unit (F.obj A))).hom (idSq (unit (F.obj A))))
      (hcompSq (vcomp (unitSq (α.app A)) (k'.mapEta G) rfl (Category.comp_id (α.app A))) (k A).η')
      (Category.comp_id (𝟙 (F.obj A))) (Category.comp_id (𝟙 (F.obj A)))
      (Category.id_comp (α.app A ≫ G.map f)) (Category.id_comp (𝟙 (F.obj A)))
      (Category.id_comp (α.app A ≫ G.map f)) (Category.id_comp (𝟙 (F.obj A)))
      (Category.id_comp (α.app A ≫ G.map f)) (Category.id_comp (𝟙 (F.obj A))),
    unit_block', id_vcomp,
    ← hcompSq_vcomp (unitSq (α.app A)) (k A).η' (k'.mapEta G) (idSq (k A).check) rfl
      (Category.comp_id (α.app A)) (Category.id_comp (𝟙 (F.obj A))), vcomp_id]

/-- The dual of step 3 with the cast removed: `η'_{X'.cast} then checkCell = η'_{Y'}`. -/
private theorem cast_η'_vcomp_checkCell {A B : D₀} {f : A ⟶ B} (k' : Conjoint f) :
    vcomp (((k'.map F).comp (k B)).cast (α.naturality f)).η' (α.checkCell k k'.check)
        (Category.comp_id (α.app A ≫ G.map f)) (Category.id_comp (𝟙 (F.obj A))) =
      ((k A).comp (k'.map G)).η' :=
  (vcomp_idSq_vcomp _ _ _ _ _ _ _ _).trans (compEta_vcomp_checkCell α k k')

/-- (3.9) in `E^{hop}` for the pair `(X'.cast, Y')` and the check cell:
`η'_{X'.cast} then checkCell then ε'_{Y'} = U_φ` (then (C1') for `Y'`, `Conjoint.comp_vcomp_eq`). -/
private theorem cast_η'_vcomp_checkCell_vcomp_ε' {A B : D₀} {f : A ⟶ B} (k' : Conjoint f) :
    vcomp (vcomp (((k'.map F).comp (k B)).cast (α.naturality f)).η' (α.checkCell k k'.check)
        (Category.comp_id (α.app A ≫ G.map f)) (Category.id_comp (𝟙 (F.obj A))))
      ((k A).comp (k'.map G)).ε' (Category.comp_id (α.app A ≫ G.map f))
      (Category.id_comp (α.app A ≫ G.map f)) =
      unitSq (α.app A ≫ G.map f) := by
  rw [cast_η'_vcomp_checkCell α k k']
  exact Conjoint.comp_vcomp_eq (k A) (k'.map G)

end NaturalityProofDual

namespace Transformation

variable {F G : DoubleFunctor D₀ E₀}

section Conjoints

variable (α : Transformation F G) (k : ∀ A, Conjoint (α.app A))

/-- **Shulman, Lemma 4.10, the dual for conjoints** (DAG node `shulman_symmetric_4_10`, the DUAL
clause; Shulman line 702, "all have dual versions for conjoints"). For a transformation `α : F ⇒ G`,
a family `k` of conjoint structures on its components and a conjoint `k' = (f̌, ε'_f, η'_f)` of
`f : A ⟶ B` in `D` (`f̌ : B ⇸ A`), the lax 2-cell `α̌_{f̌} = checkCell α k f̌ : α̌_B ⊙ F f̌ → G f̌ ⊙ α̌_A` of
the conjoint transformation equals the conjoint-θ (`Conjoint.thetaHom`, Lemma 3.8 in `E^{hop}`)
from `X' = (k'.map F).comp (k B)` — the composite (3.13 in `E^{hop}`, `Conjoint.comp`) of the
transported structure (3.16 in `E^{hop}`, `Conjoint.map`) on `F f̌` with `k B`, a conjoint of
`F f ≫ α_B`, cast along `α.naturality f` — to `Y' = (k A).comp (k'.map G)`, a conjoint of `α_A ≫ G f`.

Proof: steps 1-10 of `hat_naturality_eq_theta` read in `D^{hop}`, `E^{hop}` (horizontal 1-cells
reversed, vertical 1-morphisms and squares kept): `Conjoint.thetaHom_unique (X'.cast _) Y'
(checkCell α k f̌)` reduces the claim to `η'_{X'}` then `checkCell α k f̌` then `ε'_{Y'} = U_φ`, where by
`Conjoint.comp` `η'_{X'} = r⁻¹` then `(U_{F f} ⊙ₘ η'^F)` then `(η'_{α_B} ⊙ₘ 1_{F f̌})` and
`ε'_{Y'} = (1_{G f̌} ⊙ₘ ε'_{α_A})` then `(ε'^G ⊙ₘ U_{G f})` then `r` (with `η'^F = F_U` then `F(η'_f)`,
`ε'^G = G(ε'_f)` then `G_U⁻¹`, `Conjoint.mapEta`, `mapEps`); the interchange law collapses `η'_{X'}`,
`ε'_{Y'}` to single rows (step 4), the naturality of the unitors moves them outside (step 5), the
interchange law splits the middle into three columns (step 6): the outer ones are
`U_{G f}`-padded (C1') for `k A` and `U_{F f}`-padded (C1') for `k B` (step 7, `Conjoint.vcomp_eq`,
`unitSq_comp`), the middle one is `η'^F` then `α_{f̌}` then `ε'^G = U_{α_A}` then `η'^G` then `ε'^G = U_φ` by the
naturality of `α₁` at the square `η'_f`, (T2) at `A` and (C1') for `k'.map G` (step 8,
`sq_naturality`, `sq_unit`, `Conjoint.map_vcomp_eq`); the unit squares assemble by the naturality of
`l`, `r` and `l_U = r_U` (step 9). -/
theorem check_naturality_eq_theta {A B : D₀} {f : A ⟶ B} (k' : Conjoint f) :
    α.checkCell k k'.check =
      Conjoint.thetaHom (((k'.map F).comp (k B)).cast (α.naturality f)) ((k A).comp (k'.map G)) :=
  Conjoint.thetaHom_unique (((k'.map F).comp (k B)).cast (α.naturality f)) ((k A).comp (k'.map G))
    (α.checkCell k k'.check) (cast_η'_vcomp_checkCell_vcomp_ε' α k k')

/-- `α̌_{f̌}` then `θ'_{Y',X'}` is the identity of `α̌_B ⊙ F f̌`: by `check_naturality_eq_theta` and
`Conjoint.thetaHom_hom_inv_id`. -/
theorem checkCell_gcomp_theta {A B : D₀} {f : A ⟶ B} (k' : Conjoint f) :
    gcomp (α.checkCell k k'.check)
        (Conjoint.thetaHom ((k A).comp (k'.map G)) (((k'.map F).comp (k B)).cast (α.naturality f))) =
      idSq ((k B).check ⊙ F.mapHor k'.check) := by
  rw [check_naturality_eq_theta]
  exact Conjoint.thetaHom_hom_inv_id _ _

/-- `θ'_{Y',X'}` then `α̌_{f̌}` is the identity of `G f̌ ⊙ α̌_A`: by `check_naturality_eq_theta` and
`Conjoint.thetaHom_hom_inv_id`. -/
theorem theta_gcomp_checkCell {A B : D₀} {f : A ⟶ B} (k' : Conjoint f) :
    gcomp (Conjoint.thetaHom ((k A).comp (k'.map G)) (((k'.map F).comp (k B)).cast (α.naturality f)))
        (α.checkCell k k'.check) =
      idSq (G.mapHor k'.check ⊙ (k A).check) := by
  rw [check_naturality_eq_theta]
  exact Conjoint.thetaHom_hom_inv_id _ _

/-- The check cell at a conjoint 1-cell as a globular isomorphism `α̌_B ⊙ F f̌ ≅ G f̌ ⊙ α̌_A`, with
`hom = α̌_{f̌}` and `inv = θ'_{Y',X'}` (the dual of `hatCellIso`). -/
def checkCellIso {A B : D₀} {f : A ⟶ B} (k' : Conjoint f) :
    GlobularIso ((k B).check ⊙ F.mapHor k'.check) (G.mapHor k'.check ⊙ (k A).check) where
  hom := α.checkCell k k'.check
  inv := Conjoint.thetaHom ((k A).comp (k'.map G)) (((k'.map F).comp (k B)).cast (α.naturality f))
  hom_inv_id := checkCell_gcomp_theta α k k'
  inv_hom_id := theta_gcomp_checkCell α k k'

@[simp] theorem checkCellIso_hom {A B : D₀} {f : A ⟶ B} (k' : Conjoint f) :
    (checkCellIso α k k').hom = α.checkCell k k'.check := rfl

end Conjoints

end Transformation

end Cattrace.DoubleCategory
