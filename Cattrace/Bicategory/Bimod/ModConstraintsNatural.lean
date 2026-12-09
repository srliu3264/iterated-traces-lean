import Cattrace.Bicategory.Bimod.ModSquareHComp

/-!
# The associator and unitors of `Mod(C)` are natural with respect to all squares

DAG node `lem_mod_double_category_constraints_natural`, one of the proofs the definition node
`def_mod_double_category` needs (AGENTS.md §5: a proof a definition needs is a named theorem of its
own, stated over the raw data the definition is built from — `Mon C`, `Bimod`, `tensorBimod`, the
coequalizer maps, the squares of `Cattrace.Bicategory.Bimod.ModSquare`, their horizontal composite
`Square.hcomp` of `Cattrace.Bicategory.Bimod.ModSquareHComp`, and Mathlib's globular constraints
`Bimod.associatorBimod`, `Bimod.leftUnitorBimod`, `Bimod.rightUnitorBimod` of `Bimod.monBicategory` —
and never over the definition, so that the definition can refer to it without a cycle). Source:
Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Definition 2.1,
lines 140-180 (`a`, `l`, `r` are natural isomorphisms in `D₁` whose images under `S` and `T` are
identities) and Example 2.4, lines 251-256 (the double category `Mod`); Mathlib
`Mathlib/CategoryTheory/Monoidal/Bimod.lean` lines 422-714 (`AssociatorBimod.homAux`, `hom`,
`hom_left_act_hom'`, `hom_right_act_hom'`, `LeftUnitorBimod.hom`, `RightUnitorBimod.hom`: the
constraints as maps of coequalizers and their equivariance, i.e. the globular case) and 748-990
(the bicategory axioms of `Bimod.monBicategory`, whose naturality statements are the globular case
of (a)-(c) below).

Let `C` be a monoidal category with coequalizers preserved by tensoring on either side (the
hypotheses of `Bimod.monBicategory`), and let `α : Square f g M M'`, `β : Square g h N N'`,
`γ : Square h k P P'` be squares of `Mod(C)` over the monoid homomorphisms `f : A ⟶ A'`,
`g : B ⟶ B'`, `h : D ⟶ D'`, `k : E ⟶ E'`. The constraints enter as the globular squares
`Square.ofHom (Bimod.associatorBimod M N P).hom`, `ofHom (Bimod.leftUnitorBimod M).hom`,
`ofHom (Bimod.rightUnitorBimod M).hom` over `(𝟙, 𝟙)`. This module proves:

* (a) `Cattrace.Bimod.Square.associator_natural`:
  `((α ⊙ β) ⊙ γ) ∘ a_{M',N',P'} = a_{M,N,P} ∘ (α ⊙ (β ⊙ γ))` as squares
  `(M ⊙ N) ⊙ P → M' ⊙ (N' ⊙ P')` over `(f, k)`;
* (b) `leftUnitor_natural`: `(U_f ⊙ α) ∘ l_{M'} = l_M ∘ α` as squares `U_A ⊙ M → M'` over `(f, g)`,
  with `U_f = Square.unit f` the unit square of `ModSquare.lean`;
* (c) `rightUnitor_natural`: `(α ⊙ U_g) ∘ r_{M'} = r_M ∘ α` as squares `M ⊙ U_B → M'` over `(f, g)`.

Each is stated in the exact form of the field of `Cattrace.DoubleCategory` it supplies
(`associator_naturality`, `leftUnitor_naturality`, `rightUnitor_naturality` in
`Cattrace.DoubleCategory.Basic`): the vertical composites carry the boundary of the composite with the
witnesses `Category.comp_id f` (for `f ≫ 𝟙 = f`) and `Category.id_comp f` (for `𝟙 ≫ f = f`), so
both sides are squares over `(f, k)`, resp. `(f, g)`, in one type. This is the node's "transport of
`def_double_category` along the unit laws of `Mon C`": in `Basic.lean` the transport is realized by
the witnesses of `vcomp` (its docstring, "Boundaries of vertical composites"), so no `Sq.cast`
appears. Together with Mathlib's `pentagon_bimod` and `triangle_bimod`, which concern globular
squares only, (a)-(c) are the remaining axioms of the double category `Mod(C)`, and
`def_mod_double_category` reads its fields off these theorems.

The proofs are the node's: a square is determined by its underlying morphism (`Square.ext`), both
sides are maps out of a coequalizer, so they agree once their composites with the projection agree
(`coequalizer.hom_ext`; for (a), whose source is the iterated coequalizer `(M ⊙ N) ⊙ P`, also after
the epimorphism `π_{M,N} ▷ P.X` of the preserved coequalizer, `cancel_epi`), and after the
projections the constraints are the associator of `C` and the actions: four characterization
lemmas record this (`π_leftUnitorBimod_hom_hom`, `π_rightUnitorBimod_hom_hom`,
`π_associatorBimod_hom_hom`, `whiskerRight_π_homAux`, each the universal property `coequalizer.π_desc`
or `π_tensor_id_preserves_coequalizer_inv_desc` read on Mathlib's definitions). Mathlib proves the
globular case only (`whisker_assoc_bimod`, `whiskerLeft_comp_bimod`, …, which the proof of (a)
follows as a template); nothing for squares with non-identity vertical boundaries.

## Conventions

Composition is diagrammatic (`f ≫ g` is `f` then `g`); `M.tensorBimod N` is the project's `M ⊙ N`
(Shulman's `N ⊙ M`), `Square.hcomp α β` Shulman's `β ⊙ α`, `vcomp α β hf hg` his `β ∘ α` over the
boundary given with the proofs that it is the composite (`ModSquare.lean`, `Basic.lean`). The
coequalizer projection of `M ⊙ N` is written as Mathlib's
`coequalizer.π (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ (M.X ◁ N.actLeft))`; where a projection
is that of an iterated `⊙`, the form the unifier produces (`Bimod.TensorBimod.X M N`,
`TensorBimod.actRight M N`) is written in the characterization lemma that is rewritten with it, and
`erw` is used where `tensorBimod` or `regular` must be unfolded for a rewrite to match.
The statement dependency `def_double_category` (module `Cattrace.DoubleCategory.Basic`) fixes the
field forms the statements take; no declaration of it occurs in the Lean text, so it is not
imported (a DAG relation, not an import).
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace Cattrace.Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

namespace Square

variable {A B D E A' B' D' E' : Mon C}

/-! ### The constraints after the coequalizer projections

Mathlib's `LeftUnitorBimod.hom M` is `coequalizer.desc M.actLeft _`, `RightUnitorBimod.hom M` is
`coequalizer.desc M.actRight _`, and `AssociatorBimod.hom M N P` is `coequalizer.desc (homAux M N P) _`
with `homAux` the morphism of the preserved coequalizer `(M ⊙ N).X ⊗ P.X` induced by
`(α_ _ _ _).hom ≫ (M.X ◁ π_{N,P}) ≫ π_{M,N⊙P}` (`Bimod.lean` lines 430-450, 597, 660); the three
`*Bimod` isomorphisms are `isoOfIso` of these (lines 720-745), so their `.hom.hom` are these
morphisms definitionally. The four lemmas below are the universal properties read on them. -/

/-- `π_{U_A,M} ≫ l_M = actLeft_M`: the left unitor is induced by the left action
(`LeftUnitorBimod.hom`, `coequalizer.π_desc`). -/
@[reassoc]
theorem π_leftUnitorBimod_hom_hom (M : Bimod A B) :
    coequalizer.π ((_root_.Bimod.regular A).actRight ▷ M.X)
        ((α_ (_root_.Bimod.regular A).X A.X M.X).hom ≫ ((_root_.Bimod.regular A).X ◁ M.actLeft)) ≫
      (_root_.Bimod.leftUnitorBimod M).hom.hom = M.actLeft :=
  coequalizer.π_desc _ _

/-- `π_{M,U_B} ≫ r_M = actRight_M`: the right unitor is induced by the right action
(`RightUnitorBimod.hom`, `coequalizer.π_desc`). -/
@[reassoc]
theorem π_rightUnitorBimod_hom_hom (M : Bimod A B) :
    coequalizer.π (M.actRight ▷ (_root_.Bimod.regular B).X)
        ((α_ M.X B.X (_root_.Bimod.regular B).X).hom ≫ (M.X ◁ (_root_.Bimod.regular B).actLeft)) ≫
      (_root_.Bimod.rightUnitorBimod M).hom.hom = M.actRight :=
  coequalizer.π_desc _ _

/-- `π_{M⊙N,P} ≫ a_{M,N,P} = homAux M N P`: the associator is induced by `AssociatorBimod.homAux`
(`AssociatorBimod.hom`, `coequalizer.π_desc`). The projection is written in the form the unifier
produces for the iterated coequalizer `((M ⊙ N) ⊙ P).X` (`TensorBimod.actRight M N`,
`TensorBimod.X M N`). -/
@[reassoc]
theorem π_associatorBimod_hom_hom (M : Bimod A B) (N : Bimod B D) (P : Bimod D E) :
    coequalizer.π (_root_.Bimod.TensorBimod.actRight M N ▷ P.X)
        ((α_ (_root_.Bimod.TensorBimod.X M N) D.X P.X).hom ≫
          (_root_.Bimod.TensorBimod.X M N ◁ P.actLeft)) ≫
      (_root_.Bimod.associatorBimod M N P).hom.hom = _root_.Bimod.AssociatorBimod.homAux M N P :=
  coequalizer.π_desc _ _

/-- `(π_{M,N} ▷ P.X) ≫ homAux M N P = (α_ M.X N.X P.X).hom ≫ (M.X ◁ π_{N,P}) ≫ π_{M,N⊙P}`: the
associator of `Mod(C)` is the associator of `C` after both projections (`AssociatorBimod.homAux`
through `π_tensor_id_preserves_coequalizer_inv_desc`, the tensor `tensorRight P.X` preserving the
coequalizer). With `π_associatorBimod_hom_hom`: `(π_{M,N} ▷ P.X) ≫ π_{M⊙N,P} ≫ a_{M,N,P} =
(α_).hom ≫ (M.X ◁ π_{N,P}) ≫ π_{M,N⊙P}`, the characterization of `a` the nodes
`lem_mod_double_category_symmetric_monoidal` and `lem_mod_double_category_fibrant` quote. -/
@[reassoc]
theorem whiskerRight_π_homAux (M : Bimod A B) (N : Bimod B D) (P : Bimod D E) :
    (coequalizer.π (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ (M.X ◁ N.actLeft)) ▷ P.X) ≫
        _root_.Bimod.AssociatorBimod.homAux M N P =
      (α_ M.X N.X P.X).hom ≫
        (M.X ◁ coequalizer.π (N.actRight ▷ P.X) ((α_ N.X D.X P.X).hom ≫ (N.X ◁ P.actLeft))) ≫
          coequalizer.π (M.actRight ▷ (N.tensorBimod P).X)
            ((α_ M.X B.X (N.tensorBimod P).X).hom ≫ (M.X ◁ (N.tensorBimod P).actLeft)) :=
  π_tensor_id_preserves_coequalizer_inv_desc _ _ _ _

/-! ### The naturality of `a`, `l`, `r` in all squares -/

/-- **(a) The associator is natural with respect to all squares** (Shulman, Definition 2.1, line
157: `a` is a natural isomorphism in `D₁`; node (a)): for `α : Square f g M M'`,
`β : Square g h N N'`, `γ : Square h k P P'`,
`((α ⊙ β) ⊙ γ) ∘ a_{M',N',P'} = a_{M,N,P} ∘ (α ⊙ (β ⊙ γ))` as squares `(M ⊙ N) ⊙ P → M' ⊙ (N' ⊙ P')`
over `(f, k)`, the two vertical composites over `(f ≫ 𝟙, k ≫ 𝟙)` and `(𝟙 ≫ f, 𝟙 ≫ k)` being
written over `(f, k)` through the witnesses `Category.comp_id`, `Category.id_comp` (the shape of
`Cattrace.DoubleCategory.associator_naturality`).

Proof (node step (a)). By `Square.ext` it is an equation between morphisms out of the iterated
coequalizer `((M ⊙ N) ⊙ P).X`; by `coequalizer.hom_ext` compare after `π_{M⊙N,P}`, and since
`π_{M,N} ▷ P.X` is an epimorphism (`tensorRight P.X` preserves the coequalizer, `cancel_epi`),
after `(π_{M,N} ▷ P.X) ≫ π_{M⊙N,P}`. Left side: `π ≫ ((α ⊙ β) ⊙ γ).hom ≫ a'.hom =
((α ⊙ β).hom ⊗ₘ γ.hom) ≫ π' ≫ a'.hom = ((α ⊙ β).hom ⊗ₘ γ.hom) ≫ homAux'` (`π_squareTensor`,
`π_associatorBimod_hom_hom`); after `π_{M,N} ▷ P.X`, writing `⊗ₘ` as `▷` then `◁`
(`tensorHom_def`), `(π ▷ P.X) ≫ ((α ⊙ β).hom ▷ P.X) = ((α.hom ⊗ₘ β.hom) ≫ π') ▷ P.X`
(`comp_whiskerRight`, `π_squareTensor`), the whiskering `_ ◁ γ.hom` passes `π' ▷ _`
(`whisker_exchange`), and `(π' ▷ P'.X) ≫ homAux' = (α_).hom ≫ (M'.X ◁ π'') ≫ π'''`
(`whiskerRight_π_homAux`): the left side is `((α.hom ⊗ₘ β.hom) ⊗ₘ γ.hom) ≫ (α_).hom ≫ (M'.X ◁ π'') ≫
π''' = (α_).hom ≫ (α.hom ⊗ₘ (β.hom ⊗ₘ γ.hom)) ≫ (M'.X ◁ π'') ≫ π'''` by the naturality of the
associator of `C` (`associator_naturality`). Right side: `(π ▷ P.X) ≫ π ≫ a.hom ≫ (α ⊙ (β ⊙ γ)).hom
= (α_).hom ≫ (M.X ◁ π_{N,P}) ≫ π_{M,N⊙P} ≫ (α ⊙ (β ⊙ γ)).hom` (`π_associatorBimod_hom_hom`,
`whiskerRight_π_homAux`) `= (α_).hom ≫ (M.X ◁ π_{N,P}) ≫ (α.hom ⊗ₘ (β ⊙ γ).hom) ≫ π'''`
(`π_squareTensor`), and `(M.X ◁ π_{N,P}) ≫ (α.hom ⊗ₘ (β ⊙ γ).hom) = (M.X ◁ ((β.hom ⊗ₘ γ.hom) ≫
π'')) ≫ (α.hom ▷ _) = (α.hom ⊗ₘ (β.hom ⊗ₘ γ.hom)) ≫ (M'.X ◁ π'')` (`tensorHom_def'`,
`whiskerLeft_comp`, `π_squareTensor` for `β ⊙ γ`, `whisker_exchange`): the same morphism. The
boundaries: `(α ⊙ β) ⊙ γ` is over `(f, k)` and `a` over `(𝟙, 𝟙)`. Mathlib's `whisker_assoc_bimod`
(lines 884-905) is the globular template. -/
theorem associator_natural {f : A ⟶ A'} {g : B ⟶ B'} {h : D ⟶ D'} {k : E ⟶ E'}
    {M : Bimod A B} {N : Bimod B D} {P : Bimod D E}
    {M' : Bimod A' B'} {N' : Bimod B' D'} {P' : Bimod D' E'}
    (α : Square f g M M') (β : Square g h N N') (γ : Square h k P P') :
    vcomp (hcomp (hcomp α β) γ) (ofHom (_root_.Bimod.associatorBimod M' N' P').hom)
        (Category.comp_id f) (Category.comp_id k) =
      vcomp (ofHom (_root_.Bimod.associatorBimod M N P).hom) (hcomp α (hcomp β γ))
        (Category.id_comp f) (Category.id_comp k) := by
  ext
  apply coequalizer.hom_ext
  simp only [vcomp_hom, hcomp_hom, ofHom_hom]
  erw [π_squareTensor_assoc, π_associatorBimod_hom_hom, π_associatorBimod_hom_hom_assoc]
  refine (cancel_epi ((tensorRight _).map (coequalizer.π _ _))).1 ?_
  simp only [Functor.flip_obj_map, curriedTensor_map_app]
  slice_lhs 1 2 => rw [tensorHom_def, ← Category.assoc, ← comp_whiskerRight, π_squareTensor,
    comp_whiskerRight]
  slice_lhs 2 3 => rw [← whisker_exchange]
  slice_lhs 3 4 => rw [whiskerRight_π_homAux]
  slice_lhs 1 2 => rw [← tensorHom_def]
  slice_lhs 1 2 => rw [associator_naturality]
  slice_rhs 1 2 => rw [whiskerRight_π_homAux]
  slice_rhs 3 4 => erw [π_squareTensor]
  slice_rhs 2 3 => rw [tensorHom_def', ← Category.assoc, ← whiskerLeft_comp, π_squareTensor,
    whiskerLeft_comp]
  slice_rhs 3 4 => rw [whisker_exchange]
  slice_rhs 2 3 => rw [← tensorHom_def']
  simp only [Category.assoc]

/-- **(b) The left unitor is natural with respect to all squares** (Shulman line 158; node (b)):
for `α : Square f g M M'`, `(U_f ⊙ α) ∘ l_{M'} = l_M ∘ α` as squares `U_A ⊙ M → M'` over `(f, g)`,
with `U_f = Square.unit f : U_A → U_{A'}` over `(f, f)` (the shape of
`Cattrace.DoubleCategory.leftUnitor_naturality`).

Proof (node step (b)). `l_M` is induced by `actLeft_M` (`π_{U_A,M} ≫ l_M = actLeft_M`,
`π_leftUnitorBimod_hom_hom`); by `Square.ext` and `coequalizer.hom_ext` compare after `π_{U_A,M}`:
`π ≫ (U_f ⊙ α).hom ≫ l_{M'} = (f.hom ⊗ₘ α.hom) ≫ π' ≫ l_{M'} = (f.hom ⊗ₘ α.hom) ≫ actLeft_{M'}`
(`π_squareTensor`; the underlying morphism of `U_f` is `f.hom`) `= actLeft_M ≫ α.hom` (the left
equivariance `α.left_act_hom`) `= π ≫ l_M ≫ α.hom`. (`erw`, since `U_f.hom : U_A.X ⟶ U_{A'}.X` is
`f.hom : A.X ⟶ A'.X` only after unfolding `Bimod.regular`; the closing `rfl` is for the same
reason.) -/
theorem leftUnitor_natural {f : A ⟶ A'} {g : B ⟶ B'} {M : Bimod A B} {M' : Bimod A' B'}
    (α : Square f g M M') :
    vcomp (hcomp (unit f) α) (ofHom (_root_.Bimod.leftUnitorBimod M').hom)
        (Category.comp_id f) (Category.comp_id g) =
      vcomp (ofHom (_root_.Bimod.leftUnitorBimod M).hom) α
        (Category.id_comp f) (Category.id_comp g) := by
  ext
  apply coequalizer.hom_ext
  simp only [vcomp_hom, hcomp_hom, ofHom_hom, unit_hom]
  erw [π_squareTensor_assoc, π_leftUnitorBimod_hom_hom, π_leftUnitorBimod_hom_hom_assoc,
    α.left_act_hom]
  rfl

/-- **(c) The right unitor is natural with respect to all squares** (Shulman line 159; node (c)):
for `α : Square f g M M'`, `(α ⊙ U_g) ∘ r_{M'} = r_M ∘ α` as squares `M ⊙ U_B → M'` over `(f, g)`
(the shape of `Cattrace.DoubleCategory.rightUnitor_naturality`).

Proof (node step (c)), dual to (b): `r_M` is induced by `actRight_M` (`π_{M,U_B} ≫ r_M =
actRight_M`, `π_rightUnitorBimod_hom_hom`); after `π_{M,U_B}`: `π ≫ (α ⊙ U_g).hom ≫ r_{M'} =
(α.hom ⊗ₘ g.hom) ≫ actRight_{M'} = actRight_M ≫ α.hom = π ≫ r_M ≫ α.hom` by the right
equivariance `α.right_act_hom`. -/
theorem rightUnitor_natural {f : A ⟶ A'} {g : B ⟶ B'} {M : Bimod A B} {M' : Bimod A' B'}
    (α : Square f g M M') :
    vcomp (hcomp α (unit g)) (ofHom (_root_.Bimod.rightUnitorBimod M').hom)
        (Category.comp_id f) (Category.comp_id g) =
      vcomp (ofHom (_root_.Bimod.rightUnitorBimod M).hom) α
        (Category.id_comp f) (Category.id_comp g) := by
  ext
  apply coequalizer.hom_ext
  simp only [vcomp_hom, hcomp_hom, ofHom_hom, unit_hom]
  erw [π_squareTensor_assoc, π_rightUnitorBimod_hom_hom, π_rightUnitorBimod_hom_hom_assoc,
    α.right_act_hom]
  rfl

end Square

end Cattrace.Bimod
