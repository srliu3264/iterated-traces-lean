import Cattrace.DoubleCategory.Transformation

/-!
# Componentwise invertible transformations are isomorphisms of `Dbl(D, E)`

DAG node `lem_double_transformation_iso_of_components`: Shulman, *Constructing symmetric monoidal
bicategories* (`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`),
lines 346-348, the remark after Definition 2.8: "We write `Dbl` for the 2-category of double
categories, functors, and transformations … Note that a 2-cell `α` in `Dbl` is an isomorphism just
when each `α_A`, *and* each `α_M`, is invertible." The module
`Cattrace.DoubleCategory.Transformation` has the hom-category `Dbl(D, E)` (`DoubleFunctor.category`)
and the easy half (the components and squares of an isomorphism `F ≅ G` are invertible:
`app_hom_inv_id`, `sq_hom_inv_id`, `sqArrowsIso`). This module proves the other half: if every
`α_A : F A → G A` is an isomorphism of `E₀` and every square `α_M : F M → G M` is invertible —
`Transformation.InvSquares`, a square `α_M⁻¹ : G M → F M` over `(α_A⁻¹, α_B⁻¹)` with `α_M` then
`α_M⁻¹ = 1_{F M}` and `α_M⁻¹` then `α_M = 1_{G M}`, equivalently (`InvSquares.ofIsIsoArrows`) the
morphism `(α_A, α_B, α_M)` of `D₁ = Arrows E₀` is an isomorphism —
then the `α_A⁻¹` and `α_M⁻¹` form a transformation `α⁻¹ : G ⇒ F` (`InvSquares.inverse`) and `α` is
an isomorphism of `Dbl(D, E)` with inverse `α⁻¹` (`Transformation.isoOfComponents : F ≅ G`,
`isIso_of_components : IsIso α`); `isIso_iff` is Shulman's "just when".

## Proof (the node's steps, in `D₁`)

The components of `α⁻¹` are natural because `α₀` is a natural isomorphism (Mathlib
`NatIso.ofComponents`). For the squares, each axiom of `α⁻¹` is the corresponding axiom of `α`
read as an equation of `D₁ = Arrows E₀` (`Arrows.Hom.ext`) and inverted with `Iso.comp_inv_eq`:
the morphisms
`a_M = (α_A, α_B, α_M)` are isomorphisms of `D₁` (`InvSquares.arrowsIso`), as are
`(α_A, α_C, α_M ⊙ₘ α_N)` (`hcompArrowsIso`, by the interchange law) and `U(α_A)` (`U` is a functor);
naturality in squares, (T1) and (T2) of `α` say `x ≫ a_N = a_M ≫ y`, hence `y ≫ a_N⁻¹ = a_M⁻¹ ≫ x`,
whose squares (`Arrows.Hom.sq_congr`) are the axioms of `α⁻¹` in the witnessed form of `Basic.lean`.

Users: `lem_monoidal_double_category_pseudomonoid` (b)-(d) (the associator, unitors and braiding of
a monoidal double category are invertible transformations, "invertibility: componentwise"),
`shulman_symmetric_4_6` step 5 (a) (`α⁻¹ : G ⇒ F` is a transformation).
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂

open CategoryTheory

namespace Cattrace

open DoubleCategory DoubleCategoryStruct

namespace DoubleCategory

section Arrows

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]

/-- Equal morphisms of `D₁` have equal squares, up to the transport along their equal sides: the
converse of `Arrows.Hom.ext`, at any presentation of the common sides. -/
theorem Arrows.Hom.sq_congr {X Y : Arrows D₀} {φ ψ : X ⟶ Y} (e : φ = ψ) {f' : X.src ⟶ Y.src}
    {g' : X.tgt ⟶ Y.tgt} (hf : φ.src = f') (hg : φ.tgt = g') (hf' : ψ.src = f') (hg' : ψ.tgt = g') :
    Sq.cast hf hg φ.sq = Sq.cast hf' hg' ψ.sq := by
  subst e
  rfl

end Arrows

namespace Transformation

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀] {F G : DoubleFunctor D₀ E₀}

/-- The hypothesis "each `α_M` is invertible" of Shulman's remark (line 348), for a transformation
`α : F ⇒ G` whose components `α_A` are isomorphisms of `E₀`: for every `M : A ⇸ B` a square
`α_M⁻¹ : G M → F M` over `(α_A⁻¹, α_B⁻¹)` with `α_M` then `α_M⁻¹ = 1_{F M}` (over
`(α_A ≫ α_A⁻¹, α_B ≫ α_B⁻¹) = (𝟙, 𝟙)`) and `α_M⁻¹` then `α_M = 1_{G M}`. Equivalent to the
invertibility of `(α_A, α_B, α_M)` in `D₁ = Arrows E₀` (`InvSquares.arrowsIso`,
`InvSquares.ofIsIsoArrows`). -/
structure InvSquares (α : Transformation F G) [∀ A, IsIso (α.app A)] where
  /-- The inverse square `α_M⁻¹ : G M → F M` over `(α_A⁻¹, α_B⁻¹)`. -/
  sq : ∀ {A B : D₀} (M : Hor A B), Sq (inv (α.app A)) (inv (α.app B)) (G.mapHor M) (F.mapHor M)
  /-- `α_M` then `α_M⁻¹` is `1_{F M}`. -/
  hom_inv_id : ∀ {A B : D₀} (M : Hor A B),
    DoubleCategoryStruct.vcomp (α.sq M) (sq M) (IsIso.hom_inv_id (α.app A))
      (IsIso.hom_inv_id (α.app B)) = idSq (F.mapHor M)
  /-- `α_M⁻¹` then `α_M` is `1_{G M}`. -/
  inv_hom_id : ∀ {A B : D₀} (M : Hor A B),
    DoubleCategoryStruct.vcomp (sq M) (α.sq M) (IsIso.inv_hom_id (α.app A))
      (IsIso.inv_hom_id (α.app B)) = idSq (G.mapHor M)

namespace InvSquares

variable {α : Transformation F G} [∀ A, IsIso (α.app A)] (ι : α.InvSquares)

/-- The square `α_M` as an isomorphism `(F M) ≅ (G M)` of `D₁ = Arrows E₀`, with inverse
`(α_A⁻¹, α_B⁻¹, α_M⁻¹)` (step 2 of the node). -/
noncomputable def arrowsIso {A B : D₀} (M : Hor A B) :
    Arrows.of (F.mapHor M) ≅ Arrows.of (G.mapHor M) where
  hom := Arrows.homMk (α.app A) (α.app B) (α.sq M)
  inv := Arrows.homMk (inv (α.app A)) (inv (α.app B)) (ι.sq M)
  hom_inv_id := Arrows.Hom.ext (IsIso.hom_inv_id _) (IsIso.hom_inv_id _)
    ((Sq.cast_vcomp _ _ _ _ _ _).trans (ι.hom_inv_id M))
  inv_hom_id := Arrows.Hom.ext (IsIso.inv_hom_id _) (IsIso.inv_hom_id _)
    ((Sq.cast_vcomp _ _ _ _ _ _).trans (ι.inv_hom_id M))

/-- The horizontal composite `α_M ⊙ₘ α_N` as an isomorphism `(F M ⊙ F N) ≅ (G M ⊙ G N)` of `D₁`,
with inverse `(α_A⁻¹, α_C⁻¹, α_M⁻¹ ⊙ₘ α_N⁻¹)`: `⊙` is a functor on `D₁ ×_{D₀} D₁` (the interchange
law and `1 ⊙ 1 = 1`; step 4 of the node). -/
noncomputable def hcompArrowsIso {A B C : D₀} (M : Hor A B) (N : Hor B C) :
    Arrows.of (hcomp (F.mapHor M) (F.mapHor N)) ≅ Arrows.of (hcomp (G.mapHor M) (G.mapHor N)) where
  hom := Arrows.homMk (α.app A) (α.app C) (hcompSq (α.sq M) (α.sq N))
  inv := Arrows.homMk (inv (α.app A)) (inv (α.app C)) (hcompSq (ι.sq M) (ι.sq N))
  hom_inv_id := Arrows.Hom.ext (IsIso.hom_inv_id _) (IsIso.hom_inv_id _)
    ((Sq.cast_vcomp _ _ _ _ _ _).trans (by
      rw [← DoubleCategory.hcompSq_vcomp (α.sq M) (α.sq N) (ι.sq M) (ι.sq N) (IsIso.hom_inv_id _)
        (IsIso.hom_inv_id _) (IsIso.hom_inv_id _), ι.hom_inv_id M, ι.hom_inv_id N,
        DoubleCategory.hcompSq_id]
      rfl))
  inv_hom_id := Arrows.Hom.ext (IsIso.inv_hom_id _) (IsIso.inv_hom_id _)
    ((Sq.cast_vcomp _ _ _ _ _ _).trans (by
      rw [← DoubleCategory.hcompSq_vcomp (ι.sq M) (ι.sq N) (α.sq M) (α.sq N) (IsIso.inv_hom_id _)
        (IsIso.inv_hom_id _) (IsIso.inv_hom_id _), ι.inv_hom_id M, ι.inv_hom_id N,
        DoubleCategory.hcompSq_id]
      rfl))

/-- The unit square `U_{α_A}` as an isomorphism `(U_{F A}) ≅ (U_{G A})` of `D₁`, with inverse
`U_{α_A⁻¹}`: `U` is a functor (`unitSq_comp`, `unitSq_id`; step 5 of the node). -/
noncomputable def unitArrowsIso (A : D₀) :
    Arrows.of (unit (F.obj A)) ≅ Arrows.of (unit (G.obj A)) where
  hom := Arrows.homMk (α.app A) (α.app A) (unitSq (α.app A))
  inv := Arrows.homMk (inv (α.app A)) (inv (α.app A)) (unitSq (inv (α.app A)))
  hom_inv_id := Arrows.Hom.ext (IsIso.hom_inv_id _) (IsIso.hom_inv_id _)
    ((Sq.cast_vcomp _ _ _ _ _ _).trans
      ((DoubleCategory.unitSq_comp (IsIso.hom_inv_id _)).symm.trans (DoubleCategory.unitSq_id _)))
  inv_hom_id := Arrows.Hom.ext (IsIso.inv_hom_id _) (IsIso.inv_hom_id _)
    ((Sq.cast_vcomp _ _ _ _ _ _).trans
      ((DoubleCategory.unitSq_comp (IsIso.inv_hom_id _)).symm.trans (DoubleCategory.unitSq_id _)))

/-- The inverse transformation `α⁻¹ : G ⇒ F` of a componentwise invertible `α : F ⇒ G` (Shulman
line 348): components `α_A⁻¹`, squares `α_M⁻¹`. Naturality in vertical 1-morphisms is that of the
inverse of the natural isomorphism `α₀` (`NatIso.ofComponents`); naturality in squares, (T1) and
(T2) are those of `α`, read in `D₁ = Arrows E₀` and inverted with `Iso.comp_inv_eq` (steps 1-5 of
the node). -/
noncomputable def inverse : Transformation G F where
  app A := inv (α.app A)
  naturality :=
    (NatIso.ofComponents (fun A => asIso (α.app A)) (fun f => α.naturality f)).inv.naturality
  sq M := ι.sq M
  sq_naturality := by
    intro A B C D f g M N γ
    have e : Arrows.homMk (F.map f) (F.map g) (F.mapSq γ rfl rfl) ≫ (ι.arrowsIso N).hom =
        (ι.arrowsIso M).hom ≫ Arrows.homMk (G.map f) (G.map g) (G.mapSq γ rfl rfl) :=
      Arrows.Hom.ext (α.naturality f) (α.naturality g)
        ((Sq.cast_vcomp _ _ _ _ _ _).trans (α.sq_naturality γ))
    have e' : Arrows.homMk (G.map f) (G.map g) (G.mapSq γ rfl rfl) ≫ (ι.arrowsIso N).inv =
        (ι.arrowsIso M).inv ≫ Arrows.homMk (F.map f) (F.map g) (F.mapSq γ rfl rfl) := by
      rw [Iso.comp_inv_eq, Category.assoc, e, Iso.inv_hom_id_assoc]
    exact (vcomp_eq_cast _ _ _ _).trans
      ((Arrows.Hom.sq_congr e' _ _ _ _).trans (vcomp_eq_cast _ _ _ _).symm)
  sq_hcomp := by
    intro A B C M N
    have e : Arrows.homMk (𝟙 (F.obj A)) (𝟙 (F.obj C)) (F.mapHcomp M N).hom ≫
          (ι.arrowsIso (hcomp M N)).hom =
        (ι.hcompArrowsIso M N).hom ≫
          Arrows.homMk (𝟙 (G.obj A)) (𝟙 (G.obj C)) (G.mapHcomp M N).hom :=
      Arrows.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Sq.cast_vcomp _ _ _ _ _ _).trans (α.sq_hcomp' M N _ _ rfl rfl))
    have e' : Arrows.homMk (𝟙 (G.obj A)) (𝟙 (G.obj C)) (G.mapHcomp M N).hom ≫
          (ι.arrowsIso (hcomp M N)).inv =
        (ι.hcompArrowsIso M N).inv ≫
          Arrows.homMk (𝟙 (F.obj A)) (𝟙 (F.obj C)) (F.mapHcomp M N).hom := by
      rw [Iso.comp_inv_eq, Category.assoc, e, Iso.inv_hom_id_assoc]
    exact (vcomp_eq_cast _ _ _ _).trans
      ((Arrows.Hom.sq_congr e' _ _ _ _).trans (vcomp_eq_cast _ _ _ _).symm)
  sq_unit := by
    intro A
    have e : Arrows.homMk (𝟙 (F.obj A)) (𝟙 (F.obj A)) (F.mapUnit A).hom ≫
          (ι.arrowsIso (unit A)).hom =
        (unitArrowsIso (α := α) A).hom ≫
          Arrows.homMk (𝟙 (G.obj A)) (𝟙 (G.obj A)) (G.mapUnit A).hom :=
      Arrows.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Sq.cast_vcomp _ _ _ _ _ _).trans (α.sq_unit' A _ _ rfl rfl))
    have e' : Arrows.homMk (𝟙 (G.obj A)) (𝟙 (G.obj A)) (G.mapUnit A).hom ≫
          (ι.arrowsIso (unit A)).inv =
        (unitArrowsIso (α := α) A).inv ≫
          Arrows.homMk (𝟙 (F.obj A)) (𝟙 (F.obj A)) (F.mapUnit A).hom := by
      rw [Iso.comp_inv_eq, Category.assoc, e, Iso.inv_hom_id_assoc]
    exact (vcomp_eq_cast _ _ _ _).trans
      ((Arrows.Hom.sq_congr e' _ _ _ _).trans (vcomp_eq_cast _ _ _ _).symm)

@[simp] theorem inverse_app (A : D₀) : ι.inverse.app A = inv (α.app A) := rfl

@[simp] theorem inverse_sq {A B : D₀} (M : Hor A B) : ι.inverse.sq M = ι.sq M := rfl

end InvSquares

/-- **Shulman, line 348 (the converse half).** A transformation `α : F ⇒ G` whose components `α_A`
are isomorphisms of `E₀` and whose squares `α_M` are invertible (`ι : α.InvSquares`) is an
isomorphism `F ≅ G` of `Dbl(D, E)`, with `hom = α` and inverse the transformation `α⁻¹` of
`InvSquares.inverse` (components `α_A⁻¹`, squares `α_M⁻¹`); the two composites are identities
componentwise (step 6 of the node, `Transformation.ext`). -/
noncomputable def isoOfComponents (α : Transformation F G) [∀ A, IsIso (α.app A)]
    (ι : α.InvSquares) : F ≅ G where
  hom := α
  inv := ι.inverse
  hom_inv_id := Transformation.ext (fun _ => IsIso.hom_inv_id _)
    (fun M => (Sq.cast_vcomp _ _ _ _ _ _).trans (ι.hom_inv_id M))
  inv_hom_id := Transformation.ext (fun _ => IsIso.inv_hom_id _)
    (fun M => (Sq.cast_vcomp _ _ _ _ _ _).trans (ι.inv_hom_id M))

@[simp] theorem isoOfComponents_hom (α : Transformation F G) [∀ A, IsIso (α.app A)]
    (ι : α.InvSquares) : (isoOfComponents α ι).hom = α := rfl

@[simp] theorem isoOfComponents_inv (α : Transformation F G) [∀ A, IsIso (α.app A)]
    (ι : α.InvSquares) : (isoOfComponents α ι).inv = ι.inverse := rfl

/-- A componentwise invertible transformation is an isomorphism of `Dbl(D, E)` (`IsIso`). -/
theorem isIso_of_components (α : F ⟶ G) [∀ A, IsIso (α.app A)] (ι : α.InvSquares) : IsIso α :=
  (isoOfComponents α ι).isIso_hom

/-- The `D₁` form of the hypothesis (step 2 of the node): if each `(α_A, α_B, α_M)` is an
isomorphism of `D₁ = Arrows E₀`, the squares of the inverses, transported along
`S(a_M⁻¹) = α_A⁻¹`, `T(a_M⁻¹) = α_B⁻¹` (`S`, `T` are functors, `Functor.map_inv`), are inverse
squares in the sense of `InvSquares`. -/
noncomputable def InvSquares.ofIsIsoArrows (α : Transformation F G) [∀ A, IsIso (α.app A)]
    (h : ∀ {A B : D₀} (M : Hor A B), IsIso (Arrows.homMk (α.app A) (α.app B) (α.sq M))) :
    α.InvSquares where
  sq := fun {A B} M =>
    Sq.cast (Arrows.S.map_inv (Arrows.homMk (α.app A) (α.app B) (α.sq M)))
      (Arrows.T.map_inv (Arrows.homMk (α.app A) (α.app B) (α.sq M)))
      (inv (Arrows.homMk (α.app A) (α.app B) (α.sq M))).sq
  hom_inv_id := by
    intro A B M
    have hs : (inv (Arrows.homMk (α.app A) (α.app B) (α.sq M))).src = inv (α.app A) :=
      Arrows.S.map_inv _
    have ht : (inv (Arrows.homMk (α.app A) (α.app B) (α.sq M))).tgt = inv (α.app B) :=
      Arrows.T.map_inv _
    have h' : α.app A ≫ (inv (Arrows.homMk (α.app A) (α.app B) (α.sq M))).src = 𝟙 (F.obj A) := by
      rw [hs]; exact IsIso.hom_inv_id _
    have k' : α.app B ≫ (inv (Arrows.homMk (α.app A) (α.app B) (α.sq M))).tgt = 𝟙 (F.obj B) := by
      rw [ht]; exact IsIso.hom_inv_id _
    exact (vcomp_cast_cast rfl rfl hs ht _ _ _ _ h' k').trans
      ((vcomp_eq_cast _ _ h' k').trans
        (Arrows.Hom.sq_congr (IsIso.hom_inv_id (Arrows.homMk (α.app A) (α.app B) (α.sq M)))
          h' k' rfl rfl))
  inv_hom_id := by
    intro A B M
    have hs : (inv (Arrows.homMk (α.app A) (α.app B) (α.sq M))).src = inv (α.app A) :=
      Arrows.S.map_inv _
    have ht : (inv (Arrows.homMk (α.app A) (α.app B) (α.sq M))).tgt = inv (α.app B) :=
      Arrows.T.map_inv _
    have h' : (inv (Arrows.homMk (α.app A) (α.app B) (α.sq M))).src ≫ α.app A = 𝟙 (G.obj A) := by
      rw [hs]; exact IsIso.inv_hom_id _
    have k' : (inv (Arrows.homMk (α.app A) (α.app B) (α.sq M))).tgt ≫ α.app B = 𝟙 (G.obj B) := by
      rw [ht]; exact IsIso.inv_hom_id _
    exact (vcomp_cast_cast hs ht rfl rfl _ _ _ _ h' k').trans
      ((vcomp_eq_cast _ _ h' k').trans
        (Arrows.Hom.sq_congr (IsIso.inv_hom_id (Arrows.homMk (α.app A) (α.app B) (α.sq M)))
          h' k' rfl rfl))

/-- **Shulman, lines 347-348**: "a 2-cell `α` in `Dbl` is an isomorphism just when each `α_A`, and
each `α_M`, is invertible" — `α : F ⇒ G` is an isomorphism of `Dbl(D, E)` iff every component
`α_A` is an isomorphism of `E₀` and every `(α_A, α_B, α_M)` is an isomorphism of `D₁ = Arrows E₀`.
(⇒ is `isIso_app` and `sqArrowsIso` of `Cattrace.DoubleCategory.Transformation`; ⇐ is
`isIso_of_components` with `InvSquares.ofIsIsoArrows`.) -/
theorem isIso_iff (α : F ⟶ G) :
    IsIso α ↔ (∀ A, IsIso (α.app A)) ∧
      ∀ {A B : D₀} (M : Hor A B), IsIso (Arrows.homMk (α.app A) (α.app B) (α.sq M)) := by
  constructor
  · intro h
    exact ⟨fun A => inferInstance, fun M => (sqArrowsIso (asIso α) M).isIso_hom⟩
  · rintro ⟨hA, hM⟩
    exact isIso_of_components α (InvSquares.ofIsIsoArrows α hM)

end Transformation

end DoubleCategory

end Cattrace
