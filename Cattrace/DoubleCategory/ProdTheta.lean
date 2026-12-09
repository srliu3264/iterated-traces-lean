import Cattrace.DoubleCategory.Theta
import Cattrace.DoubleCategory.ConjointTheta
import Cattrace.DoubleCategory.ProdCompanion

/-!
# `θ` in a product double category is componentwise

DAG node `lem_double_category_prod_theta`: Shulman's Lemma 3.8 (`smbicat.tex` lines 704-719, the
formula (eq:theta) at line 735) read in the product double category `D × E`
(`Cattrace.DoubleCategory.Prod`, node `def_double_category_prod`), as the proof of Lemma 3.19 uses
it (lines 1059-1106, "in the same way that Lemma 3.17 follows from Lemma 3.16"). A companion of a
vertical 1-morphism `g = (g.1, g.2)` of `D × E` is a pair of companions (`Companion.prod`,
`Companion.fst`, `Companion.snd` of `ProdCompanion`, node `lem_double_category_prod_companion`, with
`d.fst.prod d.snd = d` definitionally), and

* `Companion.thetaHom_prod`: `θ_{(f̂, ĝ), (f̂', ĝ')} = (θ_{f̂, f̂'}, θ_{ĝ, ĝ'})` as squares of `D × E`, which are
  pairs of squares; `Companion.theta_prod`: the bundled isomorphism is `GlobularIso.prod` of the
  two, so the inverse is the pair of inverses (`theta_prod_inv`);
* for arbitrary companions `e, e'` of `g`: `thetaHom_fst`, `thetaHom_snd`, `theta_fst`, `theta_snd`,
  `theta_eq_prod` (`θ_{e,e'} = θ_{e.fst, e'.fst}.prod θ_{e.snd, e'.snd}`), the forms a user may need
  without writing the companions as pairs;
* the same for conjoints (`Conjoint.thetaHom_prod`, `Conjoint.theta_prod`, …, the node's
  "likewise"), with the conjoint `θ'` of `Cattrace.DoubleCategory.ConjointTheta`.

## Proof

The node's step 2: by the uniqueness clause of Lemma 3.8 in `D × E` (`Companion.thetaHom_unique`),
since every operation of `D × E` is componentwise, the pair `(θ_{f̂, f̂'}, θ_{ĝ, ĝ'})` satisfies (3.9)
for the pair companions as the pair (`Prod.ext`) of the two (3.9)'s (`thetaHom_spec`) of `D` and of
`E`, hence it is `θ` of the pair. (The node's step 1, the componentwise reading of the formula
(eq:theta), is the same statement proved by unfolding; the uniqueness route needs no unfolding of
the unitors of `D × E`.) Nothing here is `sorry`; `#print axioms` shows the standard axioms only,
through `Theta` (whose `l_U = r_U` is proved in `UnitorsEqual`).

Conventions as in `Basic`, `Companion`, `Prod`, `Theta`: `(M, M')` the horizontal 1-cells of `D × E`,
squares the pairs of squares, `vcomp` componentwise with the boundary witnesses projected.
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]
  {P Q : D₀ × E₀} {g : P ⟶ Q}

namespace Companion

/-- Node `lem_double_category_prod_theta`: for companions `c, c'` of `g.1` in `D` and `d, d'` of `g.2` in
`E`, the canonical square `θ` between the pair companions `(c.prod d)` and `(c'.prod d')` of `g` in
`D × E` is the pair `(θ_{c,c'}, θ_{d,d'})`. By the uniqueness clause of Lemma 3.8 in `D × E`: the pair
satisfies (3.9) componentwise (`Prod.ext` of the two `thetaHom_spec`). -/
theorem thetaHom_prod (c c' : Companion g.1) (d d' : Companion g.2) :
    thetaHom (c.prod d) (c'.prod d') =
      ((thetaHom c c', thetaHom d d') : Sq (𝟙 P) (𝟙 Q) (c.prod d).hat (c'.prod d').hat) :=
  (thetaHom_unique (c.prod d) (c'.prod d') (thetaHom c c', thetaHom d d')
    (Prod.ext (thetaHom_spec c c') (thetaHom_spec d d'))).symm

/-- The first component of `θ` of two pair companions is `θ` of the first components. -/
theorem thetaHom_prod_fst (c c' : Companion g.1) (d d' : Companion g.2) :
    (thetaHom (c.prod d) (c'.prod d')).1 = thetaHom c c' :=
  congrArg Prod.fst (thetaHom_prod c c' d d')

/-- The second component of `θ` of two pair companions is `θ` of the second components. -/
theorem thetaHom_prod_snd (c c' : Companion g.1) (d d' : Companion g.2) :
    (thetaHom (c.prod d) (c'.prod d')).2 = thetaHom d d' :=
  congrArg Prod.snd (thetaHom_prod c c' d d')

/-- Node `lem_double_category_prod_theta`, for the bundled isomorphisms: `θ_{(f̂,ĝ),(f̂',ĝ')}` is the pair
`GlobularIso.prod` of `θ_{f̂,f̂'}` and `θ_{ĝ,ĝ'}` ("and likewise for the inverses"). -/
theorem theta_prod (c c' : Companion g.1) (d d' : Companion g.2) :
    theta (c.prod d) (c'.prod d') = (theta c c').prod (theta d d') :=
  GlobularIso.ext (thetaHom_prod c c' d d')

/-- The inverse of `θ` of two pair companions is the pair of the inverses. -/
theorem theta_prod_inv (c c' : Companion g.1) (d d' : Companion g.2) :
    (theta (c.prod d) (c'.prod d')).inv =
      ((thetaHom c' c, thetaHom d' d) : Sq (𝟙 P) (𝟙 Q) (c'.prod d').hat (c.prod d).hat) :=
  thetaHom_prod c' c d' d

section Components

variable (e e' : Companion g)

/-- For arbitrary companions `e, e'` of `g` in `D × E` (each the pair of its components,
`Companion.prod_fst_snd`, definitionally): the first component of `θ_{e,e'}` is `θ` of the first
components. -/
theorem thetaHom_fst : (thetaHom e e').1 = thetaHom e.fst e'.fst :=
  thetaHom_prod_fst e.fst e'.fst e.snd e'.snd

/-- The second component of `θ_{e,e'}` is `θ` of the second components. -/
theorem thetaHom_snd : (thetaHom e e').2 = thetaHom e.snd e'.snd :=
  thetaHom_prod_snd e.fst e'.fst e.snd e'.snd

/-- `θ_{e,e'}` is the pair of the `θ`'s of the components. -/
theorem thetaHom_eq_pair :
    thetaHom e e' = ((thetaHom e.fst e'.fst, thetaHom e.snd e'.snd) : Sq (𝟙 P) (𝟙 Q) e.hat e'.hat) :=
  thetaHom_prod e.fst e'.fst e.snd e'.snd

/-- The first component of the isomorphism `θ_{e,e'}` is `θ` of the first components. -/
theorem theta_fst : (theta e e').fst = theta e.fst e'.fst :=
  GlobularIso.ext (thetaHom_fst e e')

/-- The second component of the isomorphism `θ_{e,e'}` is `θ` of the second components. -/
theorem theta_snd : (theta e e').snd = theta e.snd e'.snd :=
  GlobularIso.ext (thetaHom_snd e e')

/-- `θ_{e,e'}` is `GlobularIso.prod` of the `θ`'s of the components. -/
theorem theta_eq_prod : theta e e' = (theta e.fst e'.fst).prod (theta e.snd e'.snd) :=
  theta_prod e.fst e'.fst e.snd e'.snd

end Components

end Companion

namespace Conjoint

/-- The node's "likewise" for conjoints: the conjoint `θ'` between the pair conjoints `(c.prod d)` and
`(c'.prod d')` of `g` is the pair `(θ'_{c,c'}, θ'_{d,d'})`, by the uniqueness clause of
`Conjoint.thetaHom_unique` in `D × E` and `Prod.ext` of the two (3.9')'s. -/
theorem thetaHom_prod (c c' : Conjoint g.1) (d d' : Conjoint g.2) :
    thetaHom (c.prod d) (c'.prod d') =
      ((thetaHom c c', thetaHom d d') : Sq (𝟙 Q) (𝟙 P) (c.prod d).check (c'.prod d').check) :=
  (thetaHom_unique (c.prod d) (c'.prod d') (thetaHom c c', thetaHom d d')
    (Prod.ext (thetaHom_spec c c') (thetaHom_spec d d'))).symm

/-- The conjoint `θ'` of two pair conjoints, bundled: `GlobularIso.prod` of the two `θ'`. -/
theorem theta_prod (c c' : Conjoint g.1) (d d' : Conjoint g.2) :
    theta (c.prod d) (c'.prod d') = (theta c c').prod (theta d d') :=
  GlobularIso.ext (thetaHom_prod c c' d d')

section Components

variable (e e' : Conjoint g)

/-- For arbitrary conjoints `e, e'` of `g` in `D × E`: the components of `θ'_{e,e'}`. -/
theorem thetaHom_fst : (thetaHom e e').1 = thetaHom e.fst e'.fst :=
  congrArg Prod.fst (thetaHom_prod e.fst e'.fst e.snd e'.snd)

theorem thetaHom_snd : (thetaHom e e').2 = thetaHom e.snd e'.snd :=
  congrArg Prod.snd (thetaHom_prod e.fst e'.fst e.snd e'.snd)

theorem theta_eq_prod : theta e e' = (theta e.fst e'.fst).prod (theta e.snd e'.snd) :=
  theta_prod e.fst e'.fst e.snd e'.snd

end Components

end Conjoint

end Cattrace.DoubleCategory
