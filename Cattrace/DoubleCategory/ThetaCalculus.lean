import Cattrace.DoubleCategory.ThetaConjoint
import Cattrace.DoubleCategory.ThetaTensorator
import Cattrace.DoubleCategory.ThetaMap
import Cattrace.DoubleCategory.ProdTheta

/-!
# The closure of the θ-calculus

DAG node `lem_theta_assoc`, clause (B) (clause (A), the associator, is `Cattrace.DoubleCategory.ThetaAssoc`).
Shulman, *Constructing symmetric monoidal bicategories* (`smbicat.tex`): the lemma he does not state
but uses throughout the proof of Theorem 5.1 (lines 1692-1737, 1775-1778, "all the cells are
canonical isomorphisms θ, so the axioms follow from the uniqueness of Lemma 3.8"). Let `D` be a
double category with companions, `H(D)` its horizontal bicategory. Every 2-cell of `H(D)` built by
vertical composition and inversion from the generating cells — the unitors (Lemma 3.15), the
associators (clause (A)), the tensorator and the unit constraint of `⊗_H` (`lem_theta_tensorator`),
identities (Lemma 3.10), the naturality cells of hats and checks (Lemma 4.10), the conjoint cells of
Lemma 3.21 and their variations (`lem_theta_conjoint_cells`) — and from `θ`'s, between 1-cells that
are expressions in companion 1-cells, `U`'s, `⊙` and `⊗`, is the `θ` of Lemma 3.8 between the
**syntactic companion structures** of its source and target: Lemma 3.12's structure at each `U`,
Lemma 3.13's (`Companion.comp`) at each `⊙`, Lemma 3.17's (`Companion.tensor`) at each `⊗`, the
chosen structure at each companion, with `Companion.cast` where the vertical boundary is rewritten
by a law of `D₀`.

## The kit

`Companion.IsTheta c c' γ` says that the globular square `γ : ĉ → ĉ'` is `θ_{c,c'}` (Lemma 3.8). The
lemmas below are the closure of this predicate under the generators and under the two operations;
each is a one-line reading of a landed θ-identification. The syntactic structure of an expression is
not a function on an inductive type of expressions (no user needs it as such): it is **what the
closure lemmas produce**, read off the shape of the 2-cell — `IsTheta.vcomp` gives `comp`, `IsTheta.hcomp`
gives `comp`, `IsTheta.tensor` gives `tensor`, the unitors give `(unit A).comp c` cast along the unit
law, the associator gives the rebracketing cast along `Category.assoc`, and so on; a pasting is a
chain of these, with `IsTheta.congr`, `IsTheta.cast`, `IsTheta.cast_left` and the cast kit of
`ThetaConjoint`/`HatCellKit` (`cast_comp`, `comp_cast`, `cast_cast`) to match the structures at
the junctions.

## The uniqueness corollary

`IsTheta.eq`: two 2-cells that are `θ`'s between the same two structures are equal; `IsTheta.iso_ext`
for isomorphisms of the hom-category of `H(D)`. This is what the twelve coherence axioms of
`shulman_symmetric_5_1` and the uniqueness clause (3) of `lem_hat_coherence` use: write both sides of
an axiom as chains of generators, read each side as one `θ` by the closure lemmas, conclude.

Conventions as in `Basic`, `Companion`, `Theta`, `Hat`: 2-cells of `H(D)` are globular squares
(`Horizontal`), `≫` of 2-cells is `gcomp`, `𝟙 ⟨A⟩ = U_A`; the casts sit on the **source** structure, as
in every landed θ-identification (`theta_cast_eq`, `thetaHom_assoc`, `hat_naturality_eq_theta`,
`theta_tensorator`); inside `namespace Companion` the horizontal unit is `DoubleCategoryStruct.unit`.
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

namespace Companion

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]

section Core

variable {A B : D₀} {f : A ⟶ B}

/-- `IsTheta c c' γ`: the globular square `γ : ĉ → ĉ'` between the 1-cells of two companion structures
`c`, `c'` of one vertical morphism `f` is the canonical isomorphism `θ_{c,c'}` of Shulman's Lemma 3.8
(`Companion.thetaHom`). The predicate of the θ-calculus: closed under the generators and the two
operations (the lemmas of this module), and functional (`IsTheta.eq`). -/
def IsTheta (c c' : Companion f) (γ : Sq (𝟙 A) (𝟙 B) c.hat c'.hat) : Prop :=
  γ = thetaHom c c'

/-- `θ_{c,c'}` itself is a `θ`. -/
theorem isTheta_thetaHom (c c' : Companion f) : IsTheta c c' (thetaHom c c') := rfl

/-- The `hom` of Lemma 3.8's isomorphism is a `θ`. -/
theorem isTheta_theta_hom (c c' : Companion f) : IsTheta c c' (theta c c').hom := rfl

/-- The `inv` of Lemma 3.8's isomorphism is the `θ` in the other direction. -/
theorem isTheta_theta_inv (c c' : Companion f) : IsTheta c' c (theta c c').inv := rfl

/-- **Uniqueness** (Lemma 3.8): two `θ`'s between the same structures are equal. The corollary the
coherence axioms of `shulman_symmetric_5_1` and clause (3) of `lem_hat_coherence` use. -/
theorem IsTheta.eq {c c' : Companion f} {γ δ : Sq (𝟙 A) (𝟙 B) c.hat c'.hat} (hγ : IsTheta c c' γ)
    (hδ : IsTheta c c' δ) : γ = δ :=
  hγ.trans hδ.symm

/-- Uniqueness for isomorphisms of the hom-category of `H(D)`: two isomorphisms whose `hom`s are `θ`'s
between the same structures are equal (`Iso.ext`). -/
theorem IsTheta.iso_ext {c c' : Companion f}
    {i j : (c.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩) ≅ c'.hat} (hi : IsTheta c c' i.hom)
    (hj : IsTheta c c' j.hom) : i = j :=
  Iso.ext (hi.eq hj)

/-- (3.9) characterizes `θ` (Lemma 3.8, `thetaHom_unique`): a square `γ : ĉ → ĉ'` with `η` then `γ` then
`ε' = U_f` is `θ_{c,c'}`. -/
theorem isTheta_of_spec (c c' : Companion f) (γ : Sq (𝟙 A) (𝟙 B) c.hat c'.hat)
    (h : vcomp (vcomp c.η γ (Category.id_comp (𝟙 A)) (Category.comp_id f)) c'.ε
      (Category.id_comp f) (Category.comp_id f) = unitSq f) : IsTheta c c' γ :=
  thetaHom_unique c c' γ h

/-- A `θ` satisfies (3.9) (`thetaHom_spec`). -/
theorem IsTheta.spec {c c' : Companion f} {γ : Sq (𝟙 A) (𝟙 B) c.hat c'.hat} (h : IsTheta c c' γ) :
    vcomp (vcomp c.η γ (Category.id_comp (𝟙 A)) (Category.comp_id f)) c'.ε
      (Category.id_comp f) (Category.comp_id f) = unitSq f := by
  rw [h]; exact thetaHom_spec c c'

/-- **Identities** (Lemma 3.10): `1_{ĉ} = θ_{c,c}`. -/
theorem isTheta_id (c : Companion f) : IsTheta c c (idSq c.hat) :=
  (thetaHom_self c).symm

/-- **Vertical composition** (Lemma 3.11): `θ_{c,c'}` then `θ_{c',c''} = θ_{c,c''}`. -/
theorem IsTheta.vcomp {c c' c'' : Companion f} {γ : Sq (𝟙 A) (𝟙 B) c.hat c'.hat}
    {δ : Sq (𝟙 A) (𝟙 B) c'.hat c''.hat} (hγ : IsTheta c c' γ) (hδ : IsTheta c' c'' δ) :
    IsTheta c c'' (gcomp γ δ) := by
  unfold IsTheta at *; rw [hγ, hδ, thetaHom_trans]

/-- Vertical composition, written with `≫` of the hom-category of `H(D)`. -/
theorem IsTheta.comp {c c' c'' : Companion f} {γ : (c.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩) ⟶ c'.hat}
    {δ : (c'.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩) ⟶ c''.hat} (hγ : IsTheta c c' γ)
    (hδ : IsTheta c' c'' δ) : IsTheta c c'' (γ ≫ δ) :=
  hγ.vcomp hδ

/-- **Inversion** (Lemma 3.11, the inverse clause), for a `GlobularIso`: if `i.hom = θ_{c,c'}` then
`i.inv = θ_{c',c}` (`GlobularIso.ext`, `theta`'s `inv` being `θ_{c',c}`). -/
theorem IsTheta.inv {c c' : Companion f} {i : GlobularIso c.hat c'.hat} (h : IsTheta c c' i.hom) :
    IsTheta c' c i.inv :=
  congrArg GlobularIso.inv (GlobularIso.ext (e := i) (e' := theta c c') h)

/-- **Inversion** for an isomorphism of the hom-category of `H(D)`: if `i.hom = θ_{c,c'}` then
`i.inv = θ_{c',c}` (`Iso.inv_ext` with `thetaHom_hom_inv_id`). -/
theorem IsTheta.inv_iso {c c' : Companion f} {i : (c.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩) ≅ c'.hat}
    (h : IsTheta c c' i.hom) : IsTheta c' c i.inv :=
  Iso.inv_ext (by rw [show i.hom = thetaHom c c' from h]; exact thetaHom_hom_inv_id c c')

/-- Transport of the predicate along equalities of the structures (the squares compared as `HEq`,
their types depending on the 1-cells; at a use the 1-cells agree definitionally and `HEq.rfl` serves):
the device that matches the structures at the junctions of a chain after `cast_comp`, `comp_cast`,
`cast_cast`, `cast_rfl`. -/
theorem IsTheta.congr {c₁ c₂ c₁' c₂' : Companion f} (h : c₁ = c₂) (h' : c₁' = c₂')
    {γ : Sq (𝟙 A) (𝟙 B) c₁.hat c₁'.hat} {γ' : Sq (𝟙 A) (𝟙 B) c₂.hat c₂'.hat} (hγ : HEq γ γ')
    (hθ : IsTheta c₁ c₁' γ) : IsTheta c₂ c₂' γ' := by
  subst h h'
  exact (eq_of_heq hγ).symm.trans hθ

/-- **Casts** (`HatCellKit.thetaHom_cast_cast`): a `θ` between `c` and `c'` is the `θ` between their
transports along one equation `p : f = g`. -/
theorem IsTheta.cast {g : A ⟶ B} (p : f = g) {c c' : Companion f}
    {γ : Sq (𝟙 A) (𝟙 B) c.hat c'.hat} (h : IsTheta c c' γ) : IsTheta (c.cast p) (c'.cast p) γ :=
  h.trans (thetaHom_cast_cast p c c').symm

/-- The cast moved from the source to the target (`ThetaTensorator.thetaHom_cast_left`):
`θ_{c.cast h, c'} = θ_{c, c'.cast h⁻¹}`. -/
theorem IsTheta.cast_left_iff {f' : A ⟶ B} (h : f = f') (c : Companion f) (c' : Companion f')
    (γ : Sq (𝟙 A) (𝟙 B) c.hat c'.hat) :
    IsTheta (c.cast h) c' γ ↔ IsTheta c (c'.cast h.symm) γ :=
  Iff.of_eq (congrArg (fun t => γ = t) (thetaHom_cast_left h c c'))

/-- **`eqToHom`** (`HatCellKit.eqToHom_hat_app'`): for a family `c : ∀ k : A ⟶ B, Companion k` and
`p : f = g`, the transport `eqToHom : (c f).hat ⟶ (c g).hat` of `H(D)` is `θ_{(c f).cast p, c g}`. -/
theorem isTheta_eqToHom {g : A ⟶ B} (c : ∀ k : A ⟶ B, Companion k) (p : f = g) :
    IsTheta ((c f).cast p) (c g)
      (eqToHom (congrArg (fun k : A ⟶ B => (c k).hat) p) :
        ((c f).hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩) ⟶ (c g).hat) :=
  eqToHom_hat_app' c f g p

end Core

/-! ### The structural generators: `⊙`, whiskering, unitors, associator -/

section Structural

variable {A B C E : D₀} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ E}

/-- **Horizontal composition** (Lemma 3.14, `ThetaHComp.theta_hcomp`): `θ_{c,c'} ⊙ₘ θ_{d,d'}` is the `θ` between
the composite structures of Lemma 3.13. The syntactic structure of `X ⊙ Y` is `comp`. -/
theorem IsTheta.hcomp {c c' : Companion f} {d d' : Companion g} {γ : Sq (𝟙 A) (𝟙 B) c.hat c'.hat}
    {δ : Sq (𝟙 B) (𝟙 C) d.hat d'.hat} (hγ : IsTheta c c' γ) (hδ : IsTheta d d' δ) :
    IsTheta (c.comp d) (c'.comp d') (hcompSq γ δ) := by
  unfold IsTheta at *; rw [hγ, hδ, theta_hcomp]

/-- **Whiskering on the right** by a companion 1-cell (Lemma 3.14 with 3.10, `theta_hcomp_idSq`):
`θ_{c,c'} ⊙ₘ 1_{d̂} = θ_{c ⊙ d, c' ⊙ d}`; the 2-cell `γ ▷ d̂` of `H(D)`. -/
theorem IsTheta.whiskerRight {c c' : Companion f} (d : Companion g)
    {γ : Sq (𝟙 A) (𝟙 B) c.hat c'.hat} (hγ : IsTheta c c' γ) :
    IsTheta (c.comp d) (c'.comp d) (hcompSq γ (idSq d.hat)) :=
  hγ.hcomp (isTheta_id d)

/-- **Whiskering on the left** by a companion 1-cell (`idSq_hcomp_theta`): `1_{ĉ} ⊙ₘ θ_{d,d'} = θ_{c ⊙ d, c ⊙ d'}`;
the 2-cell `ĉ ◁ δ` of `H(D)`. -/
theorem IsTheta.whiskerLeft (c : Companion f) {d d' : Companion g}
    {δ : Sq (𝟙 B) (𝟙 C) d.hat d'.hat} (hδ : IsTheta d d' δ) :
    IsTheta (c.comp d) (c.comp d') (hcompSq (idSq c.hat) δ) :=
  (isTheta_id c).hcomp hδ

/-- **Left unitor** (Lemma 3.15, `ThetaConjoint.thetaHom_unit_left_inv`): `l_{ĉ} : U_A ⊙ ĉ → ĉ` is the `θ` from
the structure `(unit A).comp c` of `U_A ⊙ ĉ` (3.12 then 3.13), read as a companion of `f` through the
unit law `𝟙 A ≫ f = f`, to `c`. -/
theorem isTheta_leftUnitor_hom (c : Companion f) :
    IsTheta (((Companion.unit A).comp c).cast (Category.id_comp f)) c (leftUnitor c.hat).hom :=
  (thetaHom_unit_left_inv c).symm

/-- **Left unitor, inverse** (`ThetaUnit.theta_unit_left`): `l_{ĉ}⁻¹ = θ_{c, ((unit A).comp c).cast _}`. -/
theorem isTheta_leftUnitor_inv (c : Companion f) :
    IsTheta c (((Companion.unit A).comp c).cast (Category.id_comp f)) (leftUnitor c.hat).inv :=
  (theta_unit_left c).symm

/-- **Right unitor** (Lemma 3.15, `thetaHom_unit_right_inv`): `r_{ĉ} : ĉ ⊙ U_B → ĉ` is the `θ` from
`(c.comp (unit B)).cast (comp_id f)` to `c`. -/
theorem isTheta_rightUnitor_hom (c : Companion f) :
    IsTheta ((c.comp (Companion.unit B)).cast (Category.comp_id f)) c (rightUnitor c.hat).hom :=
  (thetaHom_unit_right_inv c).symm

/-- **Right unitor, inverse** (`ThetaUnit.theta_unit_right`). -/
theorem isTheta_rightUnitor_inv (c : Companion f) :
    IsTheta c ((c.comp (Companion.unit B)).cast (Category.comp_id f)) (rightUnitor c.hat).inv :=
  (theta_unit_right c).symm

/-- **Associator** (clause (A), `ThetaAssoc.thetaHom_assoc`): `a_{ĉ,d̂,k̂} : (ĉ ⊙ d̂) ⊙ k̂ → ĉ ⊙ (d̂ ⊙ k̂)` is the `θ` from
the left-nested composite structure, read as a companion of `f ≫ (g ≫ h)` through `Category.assoc`, to the
right-nested one. -/
theorem isTheta_associator_hom (c : Companion f) (d : Companion g) (k : Companion h) :
    IsTheta (((c.comp d).comp k).cast (Category.assoc f g h)) (c.comp (d.comp k))
      (associator c.hat d.hat k.hat).hom :=
  (thetaHom_assoc c d k).symm

/-- **Associator, inverse** (`ThetaAssoc.thetaHom_assoc_inv`). -/
theorem isTheta_associator_inv (c : Companion f) (d : Companion g) (k : Companion h) :
    IsTheta (c.comp (d.comp k)) (((c.comp d).comp k).cast (Category.assoc f g h))
      (associator c.hat d.hat k.hat).inv :=
  (thetaHom_assoc_inv c d k).symm

end Structural

/-! ### Double functors: the image of a `θ`, the constraints `F_⊙`, `F_U` (Lemmas 3.16, 3.18;
`lem_theta_double_functor_constraints`), products -/

section Functors

variable {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀] (F : DoubleFunctor D₀ E₀)
  {A B C : D₀} {f : A ⟶ B} {g : B ⟶ C}

/-- **The image of a `θ`** (Lemma 3.18, `ThetaMap.map_theta`): `F(θ_{c,c'}) = θ_{c.map F, c'.map F}` between
the transported structures of Lemma 3.16. -/
theorem IsTheta.map {c c' : Companion f} {γ : Sq (𝟙 A) (𝟙 B) c.hat c'.hat} (hγ : IsTheta c c' γ) :
    IsTheta (c.map F) (c'.map F) (F.mapG γ) := by
  unfold IsTheta at *; rw [hγ]; exact map_theta F c c'

/-- **The composition constraint `F_⊙`** (`ThetaFunctorConstraints.theta_mapComp`): `F_⊙ : F ĉ ⊙ F d̂ → F(ĉ ⊙ d̂)`
is the `θ` from the composite of the transports (cast along `F.map_comp`) to the transport of the
composite. -/
theorem isTheta_mapHcomp_hom (c : Companion f) (d : Companion g) :
    IsTheta (((c.map F).comp (d.map F)).cast (F.map_comp f g).symm) ((c.comp d).map F)
      (F.mapHcomp c.hat d.hat).hom :=
  (congrArg GlobularIso.hom (theta_mapComp F c d)).symm

/-- `F_⊙⁻¹` is the `θ` in the other direction. -/
theorem isTheta_mapHcomp_inv (c : Companion f) (d : Companion g) :
    IsTheta ((c.comp d).map F) (((c.map F).comp (d.map F)).cast (F.map_comp f g).symm)
      (F.mapHcomp c.hat d.hat).inv :=
  (isTheta_mapHcomp_hom F c d).inv

/-- **The unit constraint `F_U`** (`theta_mapUnit`): `F_U : U_{F A} → F U_A` is the `θ` from Lemma 3.12's structure
on `U_{F A}` (cast along `F.map_id`) to the transport of Lemma 3.12's structure on `U_A`. -/
theorem isTheta_mapUnit_hom (A : D₀) :
    IsTheta ((Companion.unit (F.obj A)).cast (F.map_id A).symm) ((Companion.unit A).map F)
      (F.mapUnit A).hom :=
  (congrArg GlobularIso.hom (theta_mapUnit F A)).symm

/-- `F_U⁻¹` is the `θ` in the other direction. -/
theorem isTheta_mapUnit_inv (A : D₀) :
    IsTheta ((Companion.unit A).map F) ((Companion.unit (F.obj A)).cast (F.map_id A).symm)
      (F.mapUnit A).inv :=
  (isTheta_mapUnit_hom F A).inv

/-- **Products** (`ProdTheta.thetaHom_prod`): the pair of two `θ`'s is the `θ` between the pair structures
(`Companion.prod`) in `D × E`. -/
theorem IsTheta.prod {P Q : D₀ × E₀} {k : P ⟶ Q} {c c' : Companion k.1} {d d' : Companion k.2}
    {γ : Sq (𝟙 P.1) (𝟙 Q.1) c.hat c'.hat} {δ : Sq (𝟙 P.2) (𝟙 Q.2) d.hat d'.hat}
    (hγ : IsTheta c c' γ) (hδ : IsTheta d d' δ) :
    IsTheta (Companion.prod (g := k) c d) (Companion.prod (g := k) c' d') (γ, δ) := by
  unfold IsTheta at *; rw [hγ, hδ]; exact (thetaHom_prod c c' d d').symm

end Functors

/-! ### The cells of hats and checks (Lemma 4.10), the units and counits of Lemma 3.21 and their
variations (`lem_theta_conjoint_cells`, `ThetaConjoint`) -/

section Hats

variable {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]
  {F G : DoubleFunctor D₀ E₀}

/-- **The hat cell at a companion 1-cell** (Lemma 4.10, `HatNaturality.hat_naturality_eq_theta`): for any
transformation `α`, any family `c`, and a companion `k` of `f : A ⟶ B`, `α̂_{k̂} : F k̂ ⊙ ĉ_B → ĉ_A ⊙ G k̂` is the `θ`
from `((k.map F).comp (c B)).cast (α.naturality f)` to `(c A).comp (k.map G)`. -/
theorem isTheta_hatCell (α : Transformation F G) (c : ∀ A, Companion (α.app A)) {A B : D₀}
    {f : A ⟶ B} (k : Companion f) :
    IsTheta (((k.map F).comp (c B)).cast (α.naturality f)) ((c A).comp (k.map G))
      (α.hatCell c k.hat) :=
  Transformation.hat_naturality_eq_theta α c k

variable [Fibrant.{w₂, v₂', v₂, u₂} E₀]

/-- The naturality cell of `hat e` at `k̂` (`HatNaturality.hat_naturality_hom_eq_theta`). -/
theorem isTheta_hat_naturality_hom (e : F ≅ G) {A B : D₀} {f : A ⟶ B} (k : Companion f) :
    IsTheta (((k.map F).comp (Fibrant.companion (e.hom.app B))).cast (e.hom.naturality f))
      ((Fibrant.companion (e.hom.app A)).comp (k.map G))
      ((Transformation.hat e).naturality (a := ⟨A⟩) (b := ⟨B⟩) k.hat).hom :=
  Transformation.hat_naturality_hom_eq_theta e k

/-- The naturality cell of `check e` at `k̂`, `hom` (`HatNaturality.check_naturality_hom_eq_theta`): the structures
are `c20 e`, Lemma 3.20's companion structures on the chosen conjoints. -/
theorem isTheta_check_naturality_hom (e : F ≅ G) {A B : D₀} {f : A ⟶ B} (k : Companion f) :
    IsTheta (((k.map G).comp (Transformation.c20 e B)).cast (e.inv.naturality f))
      ((Transformation.c20 e A).comp (k.map F))
      ((Transformation.check e).naturality (a := ⟨A⟩) (b := ⟨B⟩) k.hat).hom :=
  Transformation.check_naturality_hom_eq_theta e k

/-- The naturality cell of `check e` at `k̂`, `inv` (`ThetaConjoint.check_naturality_inv_eq_theta`). -/
theorem isTheta_check_naturality_inv (e : F ≅ G) {A B : D₀} {f : A ⟶ B} (k : Companion f) :
    IsTheta ((Transformation.c20 e A).comp (k.map F))
      (((k.map G).comp (Transformation.c20 e B)).cast (e.inv.naturality f))
      ((Transformation.check e).naturality (a := ⟨A⟩) (b := ⟨B⟩) k.hat).inv :=
  Transformation.check_naturality_inv_eq_theta e k

/-- **The unit of `α̂ ⊣ α̌`** at `A` (Lemma 3.21; `ThetaConjoint.hatUnitApp_hom_eq_theta`): `θ_{U_{F A}, (α̂_A ⊙ α̌_A).cast}`. -/
theorem isTheta_hatUnitApp_hom (e : F ≅ G) (A : D₀) :
    IsTheta (Companion.unit (F.obj A))
      (((Fibrant.companion (e.hom.app A)).comp (Transformation.c20 e A)).cast
        (Transformation.app_hom_inv_id e A))
      (Transformation.hatUnitApp e A).hom :=
  Transformation.hatUnitApp_hom_eq_theta e A

/-- The inverse of the unit (`hatUnitApp_inv_eq_theta`). -/
theorem isTheta_hatUnitApp_inv (e : F ≅ G) (A : D₀) :
    IsTheta (((Fibrant.companion (e.hom.app A)).comp (Transformation.c20 e A)).cast
        (Transformation.app_hom_inv_id e A))
      (Companion.unit (F.obj A)) (Transformation.hatUnitApp e A).inv :=
  Transformation.hatUnitApp_inv_eq_theta e A

/-- **The counit of `α̂ ⊣ α̌`** at `A` (`hatCounitApp_hom_eq_theta`): `θ_{(α̌_A ⊙ α̂_A).cast, U_{G A}}`. -/
theorem isTheta_hatCounitApp_hom (e : F ≅ G) (A : D₀) :
    IsTheta (((Transformation.c20 e A).comp (Fibrant.companion (e.hom.app A))).cast
        (Transformation.app_inv_hom_id e A))
      (Companion.unit (G.obj A)) (Transformation.hatCounitApp e A).hom :=
  Transformation.hatCounitApp_hom_eq_theta e A

/-- The inverse of the counit (`hatCounitApp_inv_eq_theta`). -/
theorem isTheta_hatCounitApp_inv (e : F ≅ G) (A : D₀) :
    IsTheta (Companion.unit (G.obj A))
      (((Transformation.c20 e A).comp (Fibrant.companion (e.hom.app A))).cast
        (Transformation.app_inv_hom_id e A))
      (Transformation.hatCounitApp e A).inv :=
  Transformation.hatCounitApp_inv_eq_theta e A

end Hats

section ConjointCells

variable {X Y W : D₀} {fE : X ⟶ Y} {fE' : Y ⟶ X} {cE : Companion fE} {cE' : Companion fE'}

/-- **Variation (V1)** (`ThetaConjoint.varSrcFirst_hom_eq_theta`): if the counit `ε` and the cell `Γ` are `θ`'s, so is
`varSrcFirst ε Γ`, from `p` (cast along `g = fE' ≫ fE ≫ g`) to `cE'.comp q`. -/
theorem IsTheta.varSrcFirst (hEE' : fE' ≫ fE = 𝟙 Y) {g : Y ⟶ W} {p : Companion g}
    {q : Companion (fE ≫ g)} {ε : cE'.hatH ≫ cE.hatH ≅ 𝟙 (Horizontal.mk Y)}
    (hε : IsTheta ((cE'.comp cE).cast hEE') (Companion.unit Y) ε.hom)
    {Γ : cE.hatH ≫ p.hatH ≅ q.hatH} (hΓ : IsTheta (cE.comp p) q Γ.hom) :
    IsTheta (p.cast (eq_comp_comp_of_comp_eq_id hEE' g)) (cE'.comp q) (varSrcFirst ε Γ).hom :=
  varSrcFirst_hom_eq_theta _ _ hEE' p q ε hε Γ hΓ

/-- **Variation (V2)** (`varTgtFirst_hom_eq_theta`). -/
theorem IsTheta.varTgtFirst (hEE' : fE' ≫ fE = 𝟙 Y) {g : Y ⟶ W} {p : Companion g}
    {q : Companion (fE ≫ g)} {ε : cE'.hatH ≫ cE.hatH ≅ 𝟙 (Horizontal.mk Y)}
    (hε : IsTheta ((cE'.comp cE).cast hEE') (Companion.unit Y) ε.hom)
    {Γ : q.hatH ≅ cE.hatH ≫ p.hatH} (hΓ : IsTheta q (cE.comp p) Γ.hom) :
    IsTheta ((cE'.comp q).cast (eq_comp_comp_of_comp_eq_id hEE' g).symm) p (varTgtFirst ε Γ).hom :=
  varTgtFirst_hom_eq_theta _ _ hEE' p q ε hε Γ hΓ

/-- **Variation (V3)** (`varSrcLast_hom_eq_theta`). -/
theorem IsTheta.varSrcLast (hEE : fE ≫ fE' = 𝟙 X) {g : W ⟶ X} {p : Companion g}
    {q : Companion (g ≫ fE)} {η : 𝟙 (Horizontal.mk X) ≅ cE.hatH ≫ cE'.hatH}
    (hη : IsTheta (Companion.unit X) ((cE.comp cE').cast hEE) η.hom)
    {Γ : p.hatH ≫ cE.hatH ≅ q.hatH} (hΓ : IsTheta (p.comp cE) q Γ.hom) :
    IsTheta (p.cast (eq_comp_comp_of_comp_eq_id' hEE g)) (q.comp cE') (varSrcLast η Γ).hom :=
  varSrcLast_hom_eq_theta _ _ hEE p q η hη Γ hΓ

/-- **Variation (V4)** (`varTgtLast_hom_eq_theta`). -/
theorem IsTheta.varTgtLast (hEE : fE ≫ fE' = 𝟙 X) {g : W ⟶ X} {p : Companion g}
    {q : Companion (g ≫ fE)} {η : 𝟙 (Horizontal.mk X) ≅ cE.hatH ≫ cE'.hatH}
    (hη : IsTheta (Companion.unit X) ((cE.comp cE').cast hEE) η.hom)
    {Γ : q.hatH ≅ p.hatH ≫ cE.hatH} (hΓ : IsTheta q (p.comp cE) Γ.hom) :
    IsTheta ((q.comp cE').cast (eq_comp_comp_of_comp_eq_id' hEE g).symm) p (varTgtLast η Γ).hom :=
  varTgtLast_hom_eq_theta _ _ hEE p q η hη Γ hΓ

end ConjointCells

section CompositeCells

variable {a b c : D₀} {f₁ : a ⟶ b} {f₁' : b ⟶ a} {f₂ : b ⟶ c} {f₂' : c ⟶ b}
  {c₁ : Companion f₁} {d₁ : Companion f₁'} {c₂ : Companion f₂} {d₂ : Companion f₂'}

/-- **The unit of a composite adjoint equivalence** (`ThetaConjoint.compUnit₂_hom_eq_theta`). -/
theorem IsTheta.compUnit₂ (h₁ : f₁ ≫ f₁' = 𝟙 a) (h₂ : f₂ ≫ f₂' = 𝟙 b)
    {η₁ : 𝟙 (Horizontal.mk a) ≅ c₁.hatH ≫ d₁.hatH}
    (hη₁ : IsTheta (Companion.unit a) ((c₁.comp d₁).cast h₁) η₁.hom)
    {η₂ : 𝟙 (Horizontal.mk b) ≅ c₂.hatH ≫ d₂.hatH}
    (hη₂ : IsTheta (Companion.unit b) ((c₂.comp d₂).cast h₂) η₂.hom) :
    IsTheta (Companion.unit a) (((c₁.comp c₂).comp (d₂.comp d₁)).cast (comp_comp_comp_eq_id h₁ h₂))
      (compUnit₂ η₁ η₂).hom :=
  compUnit₂_hom_eq_theta _ _ _ _ h₁ h₂ η₁ hη₁ η₂ hη₂

/-- **The counit of a composite adjoint equivalence** (`compCounit₂_hom_eq_theta`). -/
theorem IsTheta.compCounit₂ (h₁ : f₁' ≫ f₁ = 𝟙 b) (h₂ : f₂' ≫ f₂ = 𝟙 c)
    {ε₁ : d₁.hatH ≫ c₁.hatH ≅ 𝟙 (Horizontal.mk b)}
    (hε₁ : IsTheta ((d₁.comp c₁).cast h₁) (Companion.unit b) ε₁.hom)
    {ε₂ : d₂.hatH ≫ c₂.hatH ≅ 𝟙 (Horizontal.mk c)}
    (hε₂ : IsTheta ((d₂.comp c₂).cast h₂) (Companion.unit c) ε₂.hom) :
    IsTheta (((d₂.comp d₁).comp (c₁.comp c₂)).cast (comp_comp_comp_eq_id' h₁ h₂)) (Companion.unit c)
      (compCounit₂ ε₁ ε₂).hom :=
  compCounit₂_hom_eq_theta _ _ _ _ h₁ h₂ ε₁ hε₁ ε₂ hε₂

end CompositeCells

section FullReversal

variable {X Y : D₀} {fF fG : X ⟶ Y} {fF' fG' : Y ⟶ X}
  {cF : Companion fF} {cG : Companion fG} {cF' : Companion fF'} {cG' : Companion fG'}

/-- **The full mate** (`ThetaConjoint.fullMate_hom_eq_theta`): the mate of a `θ` between `F̂` and `Ĝ` along units and
counits that are `θ`'s is the `θ` between the adjoint inverses. -/
theorem IsTheta.fullMate (hF : fF' ≫ fF = 𝟙 Y) (hG : fG ≫ fG' = 𝟙 X) (hFG : fF = fG)
    {εF : cF'.hatH ≫ cF.hatH ≅ 𝟙 (Horizontal.mk Y)}
    (hε : IsTheta ((cF'.comp cF).cast hF) (Companion.unit Y) εF.hom)
    {ηG : 𝟙 (Horizontal.mk X) ≅ cG.hatH ≫ cG'.hatH}
    (hη : IsTheta (Companion.unit X) ((cG.comp cG').cast hG) ηG.hom)
    {Γ : cF.hatH ≅ cG.hatH} (hΓ : IsTheta (cF.cast hFG) cG Γ.hom) :
    IsTheta (cF'.cast (inv_eq_inv_of_eq hF hG hFG)) cG' (fullMate εF ηG Γ).hom :=
  fullMate_hom_eq_theta _ _ _ _ hF hG hFG εF hε ηG hη Γ hΓ

end FullReversal

/-! ### The monoidal generators: `⊗` (Lemma 3.19), the tensorator and the unit constraint
(`lem_theta_tensorator`) -/

section Monoidal

open scoped MonoidalCategory
open scoped CategoryTheory.Prod
open MonoidalDoubleCategory

variable [MonoidalCategory D₀] [MonoidalDoubleCategory.{w₁, v₁'} D₀]
  {A B C E : D₀} {f : A ⟶ B} {g : C ⟶ E}

/-- **Tensor** (Lemma 3.19, `ThetaTensor.theta_tensor`): `θ_{c,c'} ⊗ θ_{d,d'}` (`tensorG`) is the `θ` between the
tensor structures of Lemma 3.17. The syntactic structure of `X ⊗ Y` is `tensor`. -/
theorem IsTheta.tensor {c c' : Companion f} {d d' : Companion g} {γ : Sq (𝟙 A) (𝟙 B) c.hat c'.hat}
    {δ : Sq (𝟙 C) (𝟙 E) d.hat d'.hat} (hγ : IsTheta c c' γ) (hδ : IsTheta d d' δ) :
    IsTheta (c.tensor d) (c'.tensor d') (tensorG γ δ) := by
  unfold IsTheta at *; rw [hγ, hδ]; exact theta_tensor c c' d d'

/-- **Whiskering on the left by a unit** under `⊗` (`theta_unitTensor`): `1_{U_A} ⊗ θ_{d,d'}` is the `θ` between the
structures `unitTensor A d`, `unitTensor A d'` (3.17 of 3.12 and `d`). -/
theorem IsTheta.unitTensor (A : D₀) {d d' : Companion g} {δ : Sq (𝟙 C) (𝟙 E) d.hat d'.hat}
    (hδ : IsTheta d d' δ) :
    IsTheta (unitTensor A d) (unitTensor A d') (tensorG (idSq (DoubleCategoryStruct.unit A)) δ) := by
  unfold IsTheta at *; rw [hδ]; exact theta_unitTensor A d d'

/-- **Whiskering on the right by a unit** under `⊗` (`theta_tensorUnit`). -/
theorem IsTheta.tensorUnit {c c' : Companion f} {γ : Sq (𝟙 A) (𝟙 B) c.hat c'.hat}
    (hγ : IsTheta c c' γ) (C : D₀) :
    IsTheta (tensorUnit c C) (tensorUnit c' C) (tensorG γ (idSq (DoubleCategoryStruct.unit C))) := by
  unfold IsTheta at *; rw [hγ]; exact theta_tensorUnit c c' C

/-- **The tensorator** (`lem_theta_tensorator`, `ThetaTensorator.theta_tensorator`): the composition constraint
`χ = tensorH.mapComp (ĉ ×ₘ d̂) (ĉ' ×ₘ d̂')` of the tensor pseudofunctor `⊗_H = ofProd ∘ H(⊗)` of `H(D)`, a 2-cell
`(ĉ ⊙ ĉ') ⊗ (d̂ ⊙ d̂') → (ĉ ⊗ d̂) ⊙ (ĉ' ⊗ d̂')`, is the `θ` from the tensor of the composite structures (cast along
the interchange law of `D₀`) to the composite of the tensor structures. -/
theorem isTheta_tensorator {A' A'' B' B'' : D₀} {f : A ⟶ A'} {f' : A' ⟶ A''} {g : B ⟶ B'}
    {g' : B' ⟶ B''} (c : Companion f) (c' : Companion f') (d : Companion g) (d' : Companion g') :
    IsTheta (((c.comp c').tensor (d.comp d')).cast
        (MonoidalCategory.tensorHom_comp_tensorHom f g f' g').symm)
      ((c.tensor d).comp (c'.tensor d'))
      ((((Horizontal.ofProd D₀ D₀).toPseudofunctor.comp (Horizontal.map (tensorFunctor D₀))).mapComp
        ((c.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨A'⟩) ×ₘ (d.hat : (⟨B⟩ : Horizontal D₀) ⟶ ⟨B'⟩))
        ((c'.hat : (⟨A'⟩ : Horizontal D₀) ⟶ ⟨A''⟩) ×ₘ (d'.hat : (⟨B'⟩ : Horizontal D₀) ⟶ ⟨B''⟩))).hom) :=
  (theta_tensorator c c' d d').symm

/-- **The unit constraint** (`lem_theta_tensorator`, `theta_unitConstraint`): `ι = tensorH.mapId (A, B) : U_A ⊗ U_B →
U_{A ⊗ B}` is the `θ` from the tensor of the two unit structures (cast along `𝟙 A ⊗ₘ 𝟙 B = 𝟙 (A ⊗ B)`) to
Lemma 3.12's structure on `U_{A ⊗ B}`. -/
theorem isTheta_unitConstraint (A B : D₀) :
    IsTheta (((Companion.unit A).tensor (Companion.unit B)).cast (MonoidalCategory.id_tensorHom_id A B))
      (Companion.unit (A ⊗ B))
      ((((Horizontal.ofProd D₀ D₀).toPseudofunctor.comp (Horizontal.map (tensorFunctor D₀))).mapId
        ((⟨A⟩, ⟨B⟩) : Horizontal D₀ × Horizontal D₀)).hom) :=
  (theta_unitConstraint A B).symm

end Monoidal

end Companion

end Cattrace.DoubleCategory
