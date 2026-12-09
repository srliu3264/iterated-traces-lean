import Cattrace.DoubleCategory.Horizontal
import Cattrace.DoubleCategory.Functor
import Cattrace.DoubleCategory.Prod
import Cattrace.Bicategory.Functor.Prod

/-!
# The pseudofunctor `H(F)` of a double functor

DAG node `shulman_symmetric_4_1` (the functor part of Shulman's Theorem 4.1): Shulman, *Constructing
symmetric monoidal bicategories* (`literature/shulman-constructing-symmetric-monoidal-bicategories/
src/smbicat.tex`), Theorem 4.1, lines 1216-1225: "any functor `F : D → E` induces a functor
`H(F) : H(D) → H(E)`. In this way `H` defines a functor of 1-categories `Dbl → Bicat`"; proof: "The
constraints of `F` are all globular, hence give constraints for `H(F)`. Functoriality is evident";
line 1680: "the functor `H` evidently preserves products". The bicategory `H(D)` is the node
`def_horizontal_bicategory` (`Cattrace.DoubleCategory.Horizontal`), the double functors the node
`def_double_functor` (`Cattrace.DoubleFunctor`).

## What is defined

* `Horizontal.map F : Pseudofunctor (Horizontal D₀) (Horizontal E₀)`, the pseudofunctor `H(F)`:
  `F₀` on 0-cells, `F₁` on 1-cells (`mapHor`) and on globular squares (`mapG`: a square over
  `(𝟙 A, 𝟙 B)` goes to one over `(F 𝟙, F 𝟙) = (𝟙, 𝟙)`), with Mathlib's constraints
  `mapComp M N = F_⊙⁻¹ : F (M ⊙ N) ≅ F M ⊙ F N` and `mapId a = F_U⁻¹ : F (U_A) ≅ U_{F A}` (the node:
  Mathlib's directions are the inverses of Shulman's `F_⊙ : F M ⊙ F N → F (M ⊙ N)`,
  `F_U : U_{F A} → F (U_A)`). The axioms are those of the double functor read on globular squares:
  `map₂_id`, `map₂_comp` are `mapG_idSq`, `mapG_gcomp`; `map₂_whisker_left/right` are the naturality
  of `F_⊙` in globular squares (`mapG_hcompSq_idSq_left/right`); `map₂_associator`,
  `map₂_left_unitor`, `map₂_right_unitor` are `map_associator'`, `map_leftUnitor'`,
  `map_rightUnitor'` of `Functor.lean`, each after cancelling `F_⊙⁻¹` against `F_⊙` (and `F_U⁻¹`
  against `F_U`) by the interchange law on globular squares. Every axiom is proved.
* Strict functoriality, as equalities of pseudofunctors: `map_id : map (DoubleFunctor.id D₀) =
  Pseudofunctor.id (Horizontal D₀)` and `map_comp : map (F.comp G) = (map F).comp (map G)`
  (Shulman: "`H` defines a functor of 1-categories `Dbl → Bicat`"). On 0-cells, 1-cells and the two
  constraints the two sides agree by `rfl`; on 2-cells they agree propositionally (the composite's
  action on a square is `G (F α)` with the boundary witnesses of the composite, `mapSq_mapSq_rfl`;
  the identity's is `α` then `1`, `vcomp_id`), so the equality is proved through
  `pseudofunctor_mk_eq_mk`, an extensionality lemma for pseudofunctors with one underlying
  `Prefunctor`.
* Products (line 1680, through (P1) of `Cattrace.DoubleCategory.Prod`: `toProd`, `ofProd`):
  `map_prod`, for `F : D → D'`, `G : E → E'`, the product double functor `F × G`, written as
  `DoubleFunctor.pair ((fst D₀ E₀).comp F) ((snd D₀ E₀).comp G)` (the node
  `def_double_functor_constructions` names it so), satisfies
  `ofProd ∘ H(F × G) ∘ toProd = H(F) × H(G)` as pseudofunctors `H(D) × H(E) → H(D') × H(E')`, with
  `Pseudofunctor.prod` of `Cattrace.Bicategory.Functor.Prod` (node `def_pseudofunctor_prod`); the
  constraints agree after the unit laws of the hom-categories, the 2-cell actions by `rfl`.

## Conventions

Those of `Cattrace.DoubleCategory.Basic` and `Horizontal`: `M ≫ N = M ⊙ N` (diagrammatic), a 2-cell
of `H(D)` is a globular square, `η ≫ θ = gcomp η θ`, `M ◁ η = 1_M ⊙ₘ η`, `η ▷ N = η ⊙ₘ 1_N`, the
associator and unitors of `H(D)` are `a`, `l`, `r` of `D` through `GlobularIso.toIso`. The proofs
below first `change` each axiom into this language of squares (all the unfoldings are `rfl`) and
then rewrite with the lemmas of `Functor.lean`.

The consequence for a monoidal double category (the node's last sentence: `⊗_H = H(⊗)` with
tensorator `x⁻¹` and unit constraint `u⁻¹`, and the identification of `H(⊗ ∘ (⊗ × 1))` and its kin
with the endpoint pseudofunctors `assocSource`, ... of `Cattrace.Bicategory.Monoidal.Basic`) is not
here: it belongs to the users (`lem_monoidal_double_category_pseudomonoid`,
`shulman_symmetric_5_1`), where `H(⊗)` is `Horizontal.map ⊗` composed with `ofProd` and the
identifications are instances of `map_comp` and `map_prod` — or, where those are not `rfl`,
propositional equalities of pseudofunctors to be transported, which the users should avoid by
*defining* their endpoint pseudofunctors as `H` of the composite double functors.
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂ w₃ v₃' v₃ u₃ w₄ v₄' v₄ u₄

open CategoryTheory

namespace Cattrace

/-- Two pseudofunctors with the same underlying prefunctor (the same action on 0-cells and 1-cells)
are equal when their actions on 2-cells and their unit and composition constraints agree. Stated on
the constructors, so that it applies to two pseudofunctors whose 0-cell and 1-cell actions are
definitionally equal (the proof fields are irrelevant). -/
theorem pseudofunctor_mk_eq_mk {B : Type u₃} [Bicategory.{w₃, v₃} B] {C : Type u₄}
    [Bicategory.{w₄, v₄} C] (P : Prefunctor B C)
    {map₂ map₂' : ∀ {a b : B} {f g : a ⟶ b}, (f ⟶ g) → (P.map f ⟶ P.map g)}
    {mapId mapId' : ∀ a : B, P.map (𝟙 a) ≅ 𝟙 (P.obj a)}
    {mapComp mapComp' : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), P.map (f ≫ g) ≅ P.map f ≫ P.map g}
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), map₂ η = map₂' η)
    (hI : ∀ a, mapId a = mapId' a)
    (hC : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), mapComp f g = mapComp' f g)
    {p₁ p₂ q₁ q₂ q₃ q₄ q₅} {p₁' p₂' q₁' q₂' q₃' q₄' q₅'} :
    (Pseudofunctor.mk (PrelaxFunctor.mk (PrelaxFunctorStruct.mk P @map₂) p₁ p₂) mapId @mapComp
        q₁ q₂ q₃ q₄ q₅ : Pseudofunctor B C) =
      Pseudofunctor.mk (PrelaxFunctor.mk (PrelaxFunctorStruct.mk P @map₂') p₁' p₂') mapId' @mapComp'
        q₁' q₂' q₃' q₄' q₅' := by
  have e₂ : @map₂ = @map₂' := by
    funext a b f g η
    exact h₂ η
  have eI : mapId = mapId' := funext hI
  have eC : @mapComp = @mapComp' := by
    funext a b c f g
    exact hC f g
  subst e₂ eI eC
  rfl

open DoubleCategory DoubleCategoryStruct

namespace DoubleCategory.Horizontal

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]

/-- **Shulman, Theorem 4.1 (the functor part).** The pseudofunctor `H(F) : H(D) → H(E)` of a double
functor `F : D → E`: `F₀` on 0-cells, `F₁` on 1-cells and (`mapG`) on globular squares, with the
constraints `mapId a = F_U⁻¹ : F (U_A) ≅ U_{F A}` and `mapComp M N = F_⊙⁻¹ : F (M ⊙ N) ≅ F M ⊙ F N`
(Mathlib's directions). The axioms are the axioms of the double functor on globular squares
(module docstring). -/
def map (F : DoubleFunctor D₀ E₀) : Pseudofunctor (Horizontal D₀) (Horizontal E₀) where
  obj a := ⟨F.obj a.as⟩
  map M := F.mapHor M
  map₂ η := F.mapG η
  map₂_id M := F.mapG_idSq M
  map₂_comp η θ := F.mapG_gcomp η θ
  mapId a := (F.mapUnit a.as).symm.toIso
  mapComp M N := (F.mapHcomp M N).symm.toIso
  map₂_whisker_left := by
    intro a b c M N N' η
    change F.mapG (hcompSq (idSq M) η) =
      gcomp (F.mapHcomp M N).inv
        (gcomp (hcompSq (idSq (F.mapHor M)) (F.mapG η)) (F.mapHcomp M N').hom)
    rw [F.mapG_hcompSq_idSq_left, ← gcomp_assoc, (F.mapHcomp M N).inv_hom_id, id_gcomp]
  map₂_whisker_right := by
    intro a b c M M' η N
    change F.mapG (hcompSq η (idSq N)) =
      gcomp (F.mapHcomp M N).inv
        (gcomp (hcompSq (F.mapG η) (idSq (F.mapHor N))) (F.mapHcomp M' N).hom)
    rw [F.mapG_hcompSq_idSq_right, ← gcomp_assoc, (F.mapHcomp M N).inv_hom_id, id_gcomp]
  map₂_associator := by
    intro a b c d M N P
    change F.mapG (associator M N P).hom =
      gcomp (F.mapHcomp (M ⊙ N) P).inv
        (gcomp (hcompSq (F.mapHcomp M N).inv (idSq (F.mapHor P)))
          (gcomp (associator (F.mapHor M) (F.mapHor N) (F.mapHor P)).hom
            (gcomp (hcompSq (idSq (F.mapHor M)) (F.mapHcomp N P).hom)
              (F.mapHcomp M (N ⊙ P)).hom)))
    rw [← F.map_associator' M N P,
      ← gcomp_assoc (hcompSq (F.mapHcomp M N).inv (idSq (F.mapHor P)))
        (hcompSq (F.mapHcomp M N).hom (idSq (F.mapHor P))),
      ← hcompSq_gcomp_idSq, (F.mapHcomp M N).inv_hom_id, hcompSq_id, id_gcomp, ← gcomp_assoc,
      (F.mapHcomp (M ⊙ N) P).inv_hom_id, id_gcomp]
  map₂_left_unitor := by
    intro a b M
    change F.mapG (leftUnitor M).hom =
      gcomp (F.mapHcomp (unit a.as) M).inv
        (gcomp (hcompSq (F.mapUnit a.as).inv (idSq (F.mapHor M))) (leftUnitor (F.mapHor M)).hom)
    rw [← F.map_leftUnitor' M,
      ← gcomp_assoc (hcompSq (F.mapUnit a.as).inv (idSq (F.mapHor M)))
        (hcompSq (F.mapUnit a.as).hom (idSq (F.mapHor M))),
      ← hcompSq_gcomp_idSq, (F.mapUnit a.as).inv_hom_id, hcompSq_id, id_gcomp, ← gcomp_assoc,
      (F.mapHcomp (unit a.as) M).inv_hom_id, id_gcomp]
  map₂_right_unitor := by
    intro a b M
    change F.mapG (rightUnitor M).hom =
      gcomp (F.mapHcomp M (unit b.as)).inv
        (gcomp (hcompSq (idSq (F.mapHor M)) (F.mapUnit b.as).inv) (rightUnitor (F.mapHor M)).hom)
    rw [← F.map_rightUnitor' M,
      ← gcomp_assoc (hcompSq (idSq (F.mapHor M)) (F.mapUnit b.as).inv)
        (hcompSq (idSq (F.mapHor M)) (F.mapUnit b.as).hom),
      ← hcompSq_idSq_gcomp, (F.mapUnit b.as).inv_hom_id, hcompSq_id, id_gcomp, ← gcomp_assoc,
      (F.mapHcomp M (unit b.as)).inv_hom_id, id_gcomp]

section API

variable (F : DoubleFunctor D₀ E₀)

@[simp] theorem map_obj (a : Horizontal D₀) : (map F).obj a = ⟨F.obj a.as⟩ := rfl
@[simp] theorem map_map {a b : Horizontal D₀} (M : a ⟶ b) : (map F).map M = F.mapHor M := rfl
@[simp] theorem map_map₂ {a b : Horizontal D₀} {M N : a ⟶ b} (η : M ⟶ N) :
    (map F).map₂ η = F.mapG η := rfl
@[simp] theorem map_mapId (a : Horizontal D₀) : (map F).mapId a = (F.mapUnit a.as).symm.toIso := rfl
@[simp] theorem map_mapComp {a b c : Horizontal D₀} (M : a ⟶ b) (N : b ⟶ c) :
    (map F).mapComp M N = (F.mapHcomp M N).symm.toIso := rfl

/-- The composition constraint of `H(F)` is the inverse of Shulman's `F_⊙`. -/
theorem map_mapComp_hom {a b c : Horizontal D₀} (M : a ⟶ b) (N : b ⟶ c) :
    ((map F).mapComp M N).hom = (F.mapHcomp M N).inv := rfl
theorem map_mapComp_inv {a b c : Horizontal D₀} (M : a ⟶ b) (N : b ⟶ c) :
    ((map F).mapComp M N).inv = (F.mapHcomp M N).hom := rfl
/-- The unit constraint of `H(F)` is the inverse of Shulman's `F_U`. -/
theorem map_mapId_hom (a : Horizontal D₀) : ((map F).mapId a).hom = (F.mapUnit a.as).inv := rfl
theorem map_mapId_inv (a : Horizontal D₀) : ((map F).mapId a).inv = (F.mapUnit a.as).hom := rfl

end API

/-! ### Strict functoriality: `H` is a functor of 1-categories `Dbl → Bicat` (Shulman line 1222) -/

/-- `H(1_D) = 1_{H(D)}`: on 0-cells, 1-cells and constraints by definition, on 2-cells by
`vcomp_id` (the identity double functor acts on a square as `α` then `1`). -/
theorem map_id (D₀ : Type u₁) [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀] :
    map (DoubleFunctor.id D₀) = Pseudofunctor.id (Horizontal D₀) :=
  pseudofunctor_mk_eq_mk _ (fun η => DoubleCategory.vcomp_id η) (fun _ => rfl) (fun _ _ => rfl)

variable {K₀ : Type u₃} [Category.{v₃} K₀] [DoubleCategory.{w₃, v₃'} K₀]

/-- `H(G ∘ F) = H(G) ∘ H(F)`: on 0-cells, 1-cells and constraints by definition (the constraints of
the composite are `G_U` then `G(F_U)` and `G_⊙` then `G(F_⊙)`, whose inverses are Mathlib's
`G.map₂Iso (F.mapId) ≪≫ G.mapId`, `G.map₂Iso (F.mapComp) ≪≫ G.mapComp`), on 2-cells by
`mapSq_mapSq_rfl` (`G (F α)` over the boundary witnesses of the composite is `G (F α)` with both
functors acting on globular squares). -/
theorem map_comp (F : DoubleFunctor D₀ E₀) (G : DoubleFunctor E₀ K₀) :
    map (F.comp G) = (map F).comp (map G) :=
  pseudofunctor_mk_eq_mk _ (fun η => F.mapSq_mapSq_rfl G η _ _) (fun _ => rfl) (fun _ _ => rfl)

/-! ### Products: `H(F × G) = H(F) × H(G)` (Shulman line 1680, through (P1) of `Prod.lean`) -/

section Prod

variable {D₀' : Type u₃} [Category.{v₃} D₀'] [DoubleCategory.{w₃, v₃'} D₀']
  {E₀' : Type u₄} [Category.{v₄} E₀'] [DoubleCategory.{w₄, v₄'} E₀']

/-- `H` preserves products: for double functors `F : D → D'`, `G : E → E'` and the product double
functor `F × G = (π₁ ∘ F, π₂ ∘ G) : D × E → D' × E'` (`DoubleFunctor.pair`, `fst`, `snd` of
`Prod.lean`), the pseudofunctor `H(F × G) : H(D × E) → H(D' × E')`, read through the identifications
`ofProd : H(D) × H(E) → H(D × E)` and `toProd : H(D' × E') → H(D') × H(E')` of (P1), is the product
pseudofunctor `H(F) × H(G)` (`Pseudofunctor.prod`). On 0-cells, 1-cells and 2-cells the two sides
agree by definition; the constraints agree after the unit laws of the hom-categories (the product
double functor's constraints are `F_U` then `F(1)`, `F_⊙` then `F(1)` componentwise, and the
identifications have identity constraints). -/
theorem map_prod (F : DoubleFunctor D₀ D₀') (G : DoubleFunctor E₀ E₀') :
    (ofProd D₀ E₀).toPseudofunctor.comp
        ((map (DoubleFunctor.pair ((DoubleFunctor.fst D₀ E₀).comp F)
            ((DoubleFunctor.snd D₀ E₀).comp G))).comp (toProd D₀' E₀').toPseudofunctor) =
      (map F).prod (map G) := by
  refine pseudofunctor_mk_eq_mk _ (fun η => rfl) (fun p => ?_) (fun M N => ?_)
  · apply Iso.ext
    apply Prod.ext
    · change gcomp (F.mapSq (idSq (unit p.1.as)) _ _)
          (gcomp (gcomp (F.mapG (idSq (unit p.1.as))) (F.mapUnit p.1.as).inv) (idSq _)) =
        (F.mapUnit p.1.as).inv
      rw [F.mapSq_id, id_gcomp, gcomp_id, F.mapG_idSq, id_gcomp]
    · change gcomp (G.mapSq (idSq (unit p.2.as)) _ _)
          (gcomp (gcomp (G.mapG (idSq (unit p.2.as))) (G.mapUnit p.2.as).inv) (idSq _)) =
        (G.mapUnit p.2.as).inv
      rw [G.mapSq_id, id_gcomp, gcomp_id, G.mapG_idSq, id_gcomp]
  · apply Iso.ext
    apply Prod.ext
    · change gcomp (F.mapSq (idSq (M.1 ⊙ N.1)) _ _)
          (gcomp (gcomp (F.mapG (idSq (M.1 ⊙ N.1))) (F.mapHcomp M.1 N.1).inv) (idSq _)) =
        (F.mapHcomp M.1 N.1).inv
      rw [F.mapSq_id, id_gcomp, gcomp_id, F.mapG_idSq, id_gcomp]
    · change gcomp (G.mapSq (idSq (M.2 ⊙ N.2)) _ _)
          (gcomp (gcomp (G.mapG (idSq (M.2 ⊙ N.2))) (G.mapHcomp M.2 N.2).inv) (idSq _)) =
        (G.mapHcomp M.2 N.2).inv
      rw [G.mapSq_id, id_gcomp, gcomp_id, G.mapG_idSq, id_gcomp]

end Prod

end DoubleCategory.Horizontal

end Cattrace
