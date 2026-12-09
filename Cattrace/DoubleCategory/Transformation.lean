import Cattrace.DoubleCategory.Functor
import Cattrace.DoubleCategory.Arrows
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.Whiskering

/-!
# (Vertical) transformations between double functors

DAG node `def_double_transformation`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Definition 2.8
(`thm:dbl-transf`, lines 299-344): a (vertical) transformation `α : F → G` between double functors
`F, G : D → E` consists of natural transformations `α₀ : F₀ → G₀` and `α₁ : F₁ → G₁` (both written
`α`) with `S(α_M) = α_{S M}` and `T(α_M) = α_{T M}`, satisfying two pasting equations (lines
305-343): the first with `F_⊙`, `α_{N ⊙ M}`, `α_M`, `α_N`, `G_⊙` (for `M : A ⇸ B`, `N : B ⇸ C`), the
second with `F_U`, `α_{U_A}`, `U_{α_A}`, `G_U`. The source prints `F_0` for both cells of the second
diagram (lines 331 and 341); these are the unit constraints `F_U : U_{F A} → F(U_A)` and
`G_U : U_{G A} → G(U_A)` of Definition 2.7, so `F_0` is a misprint for `F_U` and `G_U`. Lines
346-348: double categories, functors and transformations form a strict 2-category `Dbl`, and "a
2-cell `α` in `Dbl` is an isomorphism just when each `α_A`, *and* each `α_M`, is invertible". The
paper (Campbell–Ponto, `literature/iterated_traces-src/iterated_traces.tex`, lines 2236-2243)
applies Shulman's Theorem 5.1 to its Section 8 double category; the transformations that theorem
consumes are the associator, unitors and braiding of a monoidal double category (Shulman
Definition 2.9, lines 357-377, invertible transformations between composites of `⊗`), which
Theorem 4.6 turns into pseudonatural transformations of the horizontal bicategory.

## The form chosen

* `α₀` is Mathlib's `NatTrans F.toFunctor G.toFunctor` (the parent `toNatTrans`; node
  `mathlib_nat_trans`): the components `app A : F A ⟶ G A` are vertical 1-morphisms, natural in
  vertical 1-morphisms (`naturality`). `α₁` is `sq M : Sq (app A) (app B) (F M) (G M)` for
  `M : A ⇸ B`: the conditions `S(α_M) = α_{S M}`, `T(α_M) = α_{T M}` are its type, in the indexed
  presentation of `Cattrace.DoubleCategory.Basic`.
* **Naturality in squares** (`sq_naturality`), i.e. `α₁` is a natural transformation `F₁ → G₁`: for
  a square `β : M → N` over `(f, g)`, `F β` then `α_N` equals `α_M` then `G β`. The left side lives
  over `(F f ≫ α_C, F g ≫ α_D)`, the right over `(α_A ≫ G f, α_B ≫ G g)`, equal by the naturality
  of `α₀`. As in `Basic.lean` (its docstring "Boundaries of vertical composites") the equation is
  stated in the one type `Sq (α_A ≫ G f) (α_B ≫ G g) (F M) (G N)`: the left composite is formed by
  `vcomp` with the naturality equations `naturality f`, `naturality g` as its boundary witnesses,
  the right one with `rfl`; no `Sq.cast` (the cast form is equivalent, by `vcomp_eq_cast` and
  `Sq.cast_vcomp` of `Arrows.lean`; `sq_naturality'` restates it at any witnesses).
* **(T1)** `sq_hcomp`: `F_⊙` then `α_{M ⊙ N}` equals `(α_M ⊙ₘ α_N)` then `G_⊙`, both squares
  `F M ⊙ F N → G (M ⊙ N)` over `(α_A, α_C)`, through the unit laws `𝟙 ≫ α_A = α_A`, `α_A ≫ 𝟙 = α_A`
  as witnesses. Here `F_⊙ = (F.mapHcomp M N).hom : F M ⊙ F N → F (M ⊙ N)`, Shulman's direction
  (`Functor.lean`). **(T2)** `sq_unit`: `F_U` then `α_{U_A}` equals `U_{α_A}` then `G_U`, squares
  `U_{F A} → G (U_A)` over `(α_A, α_A)`.
* Composition is diagrammatic throughout (`M ⊙ N = M then N`, `vcomp α β _ _ = α then β`,
  `f ≫ g`), as in `Basic.lean`; Shulman's `α_{N ⊙ M}` is `α_{M ⊙ N}` here.
* **Dbl(D, E).** The identity `Transformation.id` and the vertical composite `Transformation.vcomp`
  (componentwise, Shulman line 346: `(β ∘ α)_A = α_A ≫ β_A`, `(β ∘ α)_M = α_M` then `β_M`) make
  the double functors `D → E` a category, `DoubleFunctor.category`: the hom-category `Dbl(D, E)`
  of the 2-category `Dbl`. An **invertible transformation** is an isomorphism `F ≅ G` of this
  category (Mathlib's `Iso`; `IsIso α` the predicate), "an isomorphism in `Dbl`" literally
  (line 347). Its components are then invertible, with inverses the components of `e.inv`
  (`app_hom_inv_id`, `sq_hom_inv_id`, `appIso`, `sqArrowsIso`): one direction of Shulman's line
  348. The converse (a transformation whose every `α_A` and `α_M` is invertible is an isomorphism:
  the inverse components form a transformation, its axioms obtained by inverting those of `α`) is
  a lemma, not part of the definition, and is not stated here (it is step 5 (a) of the node
  `shulman_symmetric_4_6`).
* **Whiskerings.** The two whiskerings with double functors (line 346, the 2-category `Dbl`), in
  Mathlib's names: `whiskerLeft K α : Transformation (K.comp F) (K.comp G)` for `K : C → D`
  (Shulman's `α ∘ K`, components `α_{K X}`, squares `α_{K M}`) and
  `whiskerRight α H : Transformation (F.comp H) (G.comp H)` for `H : E → E'` (Shulman's `H ∘ α`,
  components `H(α_A)`, squares `H(α_M)`), where `F.comp H` is the composite double functor "`F`
  then `H`" of `Cattrace.DoubleCategory.Functor`. The components are exactly these; the constraints
  of `K` and `H` enter only the proofs of (T1), (T2): for `α ∘ K` through the naturality of `α` in
  the squares `K_⊙`, `K_U`, for `H ∘ α` through the naturality of `H_⊙`, `H_U` in squares
  (`mapHcomp_naturality'`, `mapUnit_naturality'`). So the node's "`(H ∘ α)_M = H(α_M)` up to `H`'s
  constraints" holds on the nose.
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂ w₃ v₃' v₃ u₃

open CategoryTheory

namespace Cattrace

open DoubleCategory DoubleCategoryStruct

namespace DoubleCategory

section IdentityAtAnyBoundary

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]

/-- `vcomp_id` at an arbitrary boundary: `α` then `1_N`, formed over `(f', g')` through
`h : f ≫ 𝟙 = f'`, `k : g ≫ 𝟙 = g'`, is the transport of `α` along `f = f'`, `g = g'`. -/
theorem vcomp_idSq_eq_cast {A B C D : D₀} {f : A ⟶ C} {g : B ⟶ D} {M : Hor A B} {N : Hor C D}
    (α : Sq f g M N) {f' : A ⟶ C} {g' : B ⟶ D} (h : f ≫ 𝟙 C = f') (k : g ≫ 𝟙 D = g') :
    vcomp α (idSq N) h k =
      Sq.cast ((Category.comp_id f).symm.trans h) ((Category.comp_id g).symm.trans k) α := by
  have e := congrArg
    (Sq.cast ((Category.comp_id f).symm.trans h) ((Category.comp_id g).symm.trans k))
    (DoubleCategory.vcomp_id α)
  rwa [Sq.cast_vcomp] at e

/-- `id_vcomp` at an arbitrary boundary: `1_M` then `α`, formed over `(f', g')` through
`h : 𝟙 ≫ f = f'`, `k : 𝟙 ≫ g = g'`, is the transport of `α` along `f = f'`, `g = g'`. -/
theorem idSq_vcomp_eq_cast {A B C D : D₀} {f : A ⟶ C} {g : B ⟶ D} {M : Hor A B} {N : Hor C D}
    (α : Sq f g M N) {f' : A ⟶ C} {g' : B ⟶ D} (h : 𝟙 A ≫ f = f') (k : 𝟙 B ≫ g = g') :
    vcomp (idSq M) α h k =
      Sq.cast ((Category.id_comp f).symm.trans h) ((Category.id_comp g).symm.trans k) α := by
  have e := congrArg
    (Sq.cast ((Category.id_comp f).symm.trans h) ((Category.id_comp g).symm.trans k))
    (DoubleCategory.id_vcomp α)
  rwa [Sq.cast_vcomp] at e

end IdentityAtAnyBoundary

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]

/-- A **(vertical) transformation** `α : F ⇒ G` between double functors `F, G : D → E` (Shulman,
Definition 2.8, lines 299-344), in the indexed presentation: a natural transformation
`α₀ : F₀ → G₀` (the parent `toNatTrans`, with components `app A : F A ⟶ G A` and `naturality`), for
every horizontal 1-cell `M : A ⇸ B` a square `α_M = sq M : F M → G M` over `(α_A, α_B)` (so
`S(α_M) = α_{S M}`, `T(α_M) = α_{T M}` by its type), natural in squares (`sq_naturality`: `α₁` is a
natural transformation `F₁ → G₁`), and the two pasting equations (T1) `sq_hcomp` and (T2)
`sq_unit` of the definition (module docstring for the conventions on boundaries and directions).
Shulman's `α_{N ⊙ M}` is `α_{M ⊙ N}` in the diagrammatic order of this library. -/
structure Transformation (F G : DoubleFunctor D₀ E₀) extends
    NatTrans F.toFunctor G.toFunctor where
  /-- `α₁` on horizontal 1-cells: the square `α_M : F M → G M` over `(α_A, α_B)` for `M : A ⇸ B`
  (Shulman: `α₁ : F₁ → G₁` with `S(α_M) = α_{S M}`, `T(α_M) = α_{T M}`, lines 302-304). -/
  sq : ∀ {A B : D₀} (M : Hor A B), Sq (app A) (app B) (F.mapHor M) (G.mapHor M)
  /-- `α₁ : F₁ → G₁` is natural (line 302): for a square `β : M → N` over `(f, g)`, `F β` then `α_N`
  equals `α_M` then `G β`, both over `(α_A ≫ G f, α_B ≫ G g)`; the left composite's boundary
  `(F f ≫ α_C, F g ≫ α_D)` is carried to it by the naturality of `α₀` (the witnesses of `vcomp`). -/
  sq_naturality : ∀ {A B C D : D₀} {f : A ⟶ C} {g : B ⟶ D} {M : Hor A B} {N : Hor C D}
    (β : Sq f g M N),
    vcomp (F.mapSq β rfl rfl) (sq N) (naturality f) (naturality g) =
      vcomp (sq M) (G.mapSq β rfl rfl) rfl rfl
  /-- (T1), the first pasting equation (lines 305-325): for `M : A ⇸ B`, `N : B ⇸ C`,
  `F_⊙` then `α_{M ⊙ N}` equals `(α_M ⊙ₘ α_N)` then `G_⊙`, squares `F M ⊙ F N → G (M ⊙ N)` over
  `(α_A, α_C)` (through `𝟙 ≫ α_A = α_A` on the left, `α_A ≫ 𝟙 = α_A` on the right). -/
  sq_hcomp : ∀ {A B C : D₀} (M : Hor A B) (N : Hor B C),
    vcomp (F.mapHcomp M N).hom (sq (hcomp M N))
        (Category.id_comp (app A)) (Category.id_comp (app C)) =
      vcomp (hcompSq (sq M) (sq N)) (G.mapHcomp M N).hom
        (Category.comp_id (app A)) (Category.comp_id (app C))
  /-- (T2), the second pasting equation (lines 326-343, with `F_0` read as `F_U`, `G_U`): for every
  object `A`, `F_U` then `α_{U_A}` equals `U_{α_A}` then `G_U`, squares `U_{F A} → G (U_A)` over
  `(α_A, α_A)`. -/
  sq_unit : ∀ A : D₀,
    vcomp (F.mapUnit A).hom (sq (unit A)) (Category.id_comp (app A)) (Category.id_comp (app A)) =
      vcomp (unitSq (app A)) (G.mapUnit A).hom (Category.comp_id (app A)) (Category.comp_id (app A))

namespace Transformation

variable {F G K : DoubleFunctor D₀ E₀}

/-- Two transformations are equal when their components agree and their squares agree up to the
transport along the equal components (the analogue of `Arrows.Hom.ext`). -/
theorem ext {α β : Transformation F G} (h : ∀ A, α.app A = β.app A)
    (h' : ∀ {A B : D₀} (M : Hor A B), Sq.cast (h A) (h B) (α.sq M) = β.sq M) : α = β := by
  obtain ⟨⟨app, nat⟩, sq, _, _, _⟩ := α
  obtain ⟨⟨app', nat'⟩, sq', _, _, _⟩ := β
  dsimp only at h h'
  have e : app = app' := funext h
  subst e
  have e' : @sq = @sq' := by
    funext A B M
    exact (Sq.cast_rfl (sq M)).symm.trans (h' M)
  subst e'
  rfl

/-- `sq_naturality` at arbitrary boundary witnesses: `F β` then `α_N` equals `α_M` then `G β`
whatever proofs present the images `F f = a`, `F g = b`, `G f = a'`, `G g = b'` and the common
boundary `(c, d)` of the two composites. -/
theorem sq_naturality' (α : Transformation F G) {A B C D : D₀} {f : A ⟶ C} {g : B ⟶ D}
    {M : Hor A B} {N : Hor C D} (β : Sq f g M N)
    {a : F.obj A ⟶ F.obj C} {b : F.obj B ⟶ F.obj D} {a' : G.obj A ⟶ G.obj C}
    {b' : G.obj B ⟶ G.obj D}
    (hf : F.map f = a) (hg : F.map g = b) (hf' : G.map f = a') (hg' : G.map g = b')
    {c : F.obj A ⟶ G.obj C} {d : F.obj B ⟶ G.obj D}
    (h₁ : a ≫ α.app C = c) (k₁ : b ≫ α.app D = d) (h₂ : α.app A ≫ a' = c) (k₂ : α.app B ≫ b' = d) :
    vcomp (F.mapSq β hf hg) (α.sq N) h₁ k₁ = vcomp (α.sq M) (G.mapSq β hf' hg') h₂ k₂ := by
  subst hf hg hf' hg'
  have e := congrArg (Sq.cast h₂ k₂) (α.sq_naturality β)
  rwa [Sq.cast_vcomp, Sq.cast_vcomp] at e

/-- (T1) at arbitrary boundary witnesses. -/
theorem sq_hcomp' (α : Transformation F G) {A B C : D₀} (M : Hor A B) (N : Hor B C)
    {c : F.obj A ⟶ G.obj A} {d : F.obj C ⟶ G.obj C}
    (h₁ : 𝟙 (F.obj A) ≫ α.app A = c) (k₁ : 𝟙 (F.obj C) ≫ α.app C = d)
    (h₂ : α.app A ≫ 𝟙 (G.obj A) = c) (k₂ : α.app C ≫ 𝟙 (G.obj C) = d) :
    vcomp (F.mapHcomp M N).hom (α.sq (hcomp M N)) h₁ k₁ =
      vcomp (hcompSq (α.sq M) (α.sq N)) (G.mapHcomp M N).hom h₂ k₂ := by
  have e := congrArg
    (Sq.cast ((Category.comp_id (α.app A)).symm.trans h₂)
      ((Category.comp_id (α.app C)).symm.trans k₂))
    (α.sq_hcomp M N)
  rwa [Sq.cast_vcomp, Sq.cast_vcomp] at e

/-- (T2) at arbitrary boundary witnesses. -/
theorem sq_unit' (α : Transformation F G) (A : D₀) {c d : F.obj A ⟶ G.obj A}
    (h₁ : 𝟙 (F.obj A) ≫ α.app A = c) (k₁ : 𝟙 (F.obj A) ≫ α.app A = d)
    (h₂ : α.app A ≫ 𝟙 (G.obj A) = c) (k₂ : α.app A ≫ 𝟙 (G.obj A) = d) :
    vcomp (F.mapUnit A).hom (α.sq (unit A)) h₁ k₁ =
      vcomp (unitSq (α.app A)) (G.mapUnit A).hom h₂ k₂ := by
  have e := congrArg
    (Sq.cast ((Category.comp_id (α.app A)).symm.trans h₂)
      ((Category.comp_id (α.app A)).symm.trans k₂))
    (α.sq_unit A)
  rwa [Sq.cast_vcomp, Sq.cast_vcomp] at e

/-- The identity transformation `1_F : F ⇒ F` (the identity 2-cell of `Dbl`, line 346): components
`𝟙 (F A)` and squares `1_{F M}`. -/
protected def id (F : DoubleFunctor D₀ E₀) : Transformation F F where
  app A := 𝟙 (F.obj A)
  naturality := (NatTrans.id F.toFunctor).naturality
  sq M := idSq (F.mapHor M)
  sq_naturality := by
    intro A B C D f g M N β
    rw [vcomp_idSq_eq_cast, idSq_vcomp_eq_cast]
  sq_hcomp := by
    intro A B C M N
    rw [DoubleCategory.hcompSq_id, vcomp_idSq_eq_cast, idSq_vcomp_eq_cast]
  sq_unit := by
    intro A
    rw [DoubleCategory.unitSq_id, vcomp_idSq_eq_cast, idSq_vcomp_eq_cast]

@[simp] theorem id_app (F : DoubleFunctor D₀ E₀) (A : D₀) :
    (Transformation.id F).app A = 𝟙 (F.obj A) := rfl

@[simp] theorem id_sq (F : DoubleFunctor D₀ E₀) {A B : D₀} (M : Hor A B) :
    (Transformation.id F).sq M = idSq (F.mapHor M) := rfl

/-- The vertical composite `β ∘ α : F ⇒ K` of `α : F ⇒ G` and `β : G ⇒ K`, componentwise (the
composition of 2-cells in the hom-category `Dbl(D, E)`, line 346): components `α_A ≫ β_A`, squares
`α_M` then `β_M`. Naturality in squares and (T1), (T2) follow from those of `α` and `β` by the
associativity of vertical composition, the interchange law and the functoriality of `U`. -/
def vcomp (α : Transformation F G) (β : Transformation G K) : Transformation F K where
  app A := α.app A ≫ β.app A
  naturality := (NatTrans.vcomp α.toNatTrans β.toNatTrans).naturality
  sq M := DoubleCategoryStruct.vcomp (α.sq M) (β.sq M) rfl rfl
  sq_naturality := by
    intro A B C D f g M N β'
    have hN : F.map f ≫ α.app C ≫ β.app C = (α.app A ≫ β.app A) ≫ K.map f :=
      (NatTrans.vcomp α.toNatTrans β.toNatTrans).naturality f
    have kN : F.map g ≫ α.app D ≫ β.app D = (α.app B ≫ β.app B) ≫ K.map g :=
      (NatTrans.vcomp α.toNatTrans β.toNatTrans).naturality g
    have h₁ : (F.map f ≫ α.app C) ≫ β.app C = (α.app A ≫ β.app A) ≫ K.map f :=
      (Category.assoc _ _ _).trans hN
    have k₁ : (F.map g ≫ α.app D) ≫ β.app D = (α.app B ≫ β.app B) ≫ K.map g :=
      (Category.assoc _ _ _).trans kN
    have h₂ : α.app A ≫ G.map f ≫ β.app C = (α.app A ≫ β.app A) ≫ K.map f := by
      rw [β.naturality, Category.assoc]
    have k₂ : α.app B ≫ G.map g ≫ β.app D = (α.app B ≫ β.app B) ≫ K.map g := by
      rw [β.naturality, Category.assoc]
    rw [← DoubleCategory.vcomp_assoc (F.mapSq β' rfl rfl) (α.sq N) (β.sq N) rfl rfl rfl rfl h₁ k₁,
      α.sq_naturality' β' rfl rfl rfl rfl rfl rfl (α.naturality f).symm (α.naturality g).symm,
      DoubleCategory.vcomp_assoc (α.sq M) (G.mapSq β' rfl rfl) (β.sq N)
        (α.naturality f).symm (α.naturality g).symm rfl rfl h₁ k₁ h₂ k₂,
      β.sq_naturality' β' rfl rfl rfl rfl rfl rfl (β.naturality f).symm (β.naturality g).symm,
      ← DoubleCategory.vcomp_assoc (α.sq M) (β.sq M) (K.mapSq β' rfl rfl) rfl rfl
        (β.naturality f).symm (β.naturality g).symm rfl rfl h₂ k₂]
  sq_hcomp := by
    intro A B C M N
    have h₁ : (𝟙 (F.obj A) ≫ α.app A) ≫ β.app A = α.app A ≫ β.app A := by
      rw [Category.id_comp]
    have k₁ : (𝟙 (F.obj C) ≫ α.app C) ≫ β.app C = α.app C ≫ β.app C := by
      rw [Category.id_comp]
    have h₂ : α.app A ≫ 𝟙 (G.obj A) ≫ β.app A = α.app A ≫ β.app A := by
      rw [Category.id_comp]
    have k₂ : α.app C ≫ 𝟙 (G.obj C) ≫ β.app C = α.app C ≫ β.app C := by
      rw [Category.id_comp]
    rw [← DoubleCategory.vcomp_assoc (F.mapHcomp M N).hom (α.sq (hcomp M N)) (β.sq (hcomp M N))
        rfl rfl rfl rfl h₁ k₁,
      α.sq_hcomp' M N rfl rfl ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm),
      DoubleCategory.vcomp_assoc (hcompSq (α.sq M) (α.sq N)) (G.mapHcomp M N).hom
        (β.sq (hcomp M N)) ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) rfl rfl h₁ k₁ h₂ k₂,
      β.sq_hcomp' M N rfl rfl ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm),
      ← DoubleCategory.vcomp_assoc (hcompSq (α.sq M) (α.sq N)) (hcompSq (β.sq M) (β.sq N))
        (K.mapHcomp M N).hom rfl rfl ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)
        (Category.comp_id _) h₂ k₂,
      ← DoubleCategory.hcompSq_vcomp (α.sq M) (α.sq N) (β.sq M) (β.sq N) rfl rfl rfl]
  sq_unit := by
    intro A
    have h₁ : (𝟙 (F.obj A) ≫ α.app A) ≫ β.app A = α.app A ≫ β.app A := by
      rw [Category.id_comp]
    have h₂ : α.app A ≫ 𝟙 (G.obj A) ≫ β.app A = α.app A ≫ β.app A := by
      rw [Category.id_comp]
    rw [← DoubleCategory.vcomp_assoc (F.mapUnit A).hom (α.sq (unit A)) (β.sq (unit A))
        rfl rfl rfl rfl h₁ h₁,
      α.sq_unit' A rfl rfl ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm),
      DoubleCategory.vcomp_assoc (unitSq (α.app A)) (G.mapUnit A).hom (β.sq (unit A))
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) rfl rfl h₁ h₁ h₂ h₂,
      β.sq_unit' A rfl rfl ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm),
      ← DoubleCategory.vcomp_assoc (unitSq (α.app A)) (unitSq (β.app A)) (K.mapUnit A).hom rfl rfl
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)
        (Category.comp_id _) h₂ h₂,
      ← DoubleCategory.unitSq_comp rfl]

@[simp] theorem vcomp_app (α : Transformation F G) (β : Transformation G K) (A : D₀) :
    (α.vcomp β).app A = α.app A ≫ β.app A := rfl

@[simp] theorem vcomp_sq (α : Transformation F G) (β : Transformation G K) {A B : D₀}
    (M : Hor A B) :
    (α.vcomp β).sq M = DoubleCategoryStruct.vcomp (α.sq M) (β.sq M) rfl rfl := rfl


/-! ### Whiskering with double functors (Shulman line 346: the 2-category `Dbl`) -/

section Whisker

variable {C₀ : Type u₃} [Category.{v₃} C₀] [DoubleCategory.{w₃, v₃'} C₀]

/-- Pre-whiskering: for a double functor `K : C → D` and `α : F ⇒ G : D → E`, the transformation
`α ∘ K : K ∘ F ⇒ K ∘ G` (Shulman's `α ∘ K`, componentwise: `(α ∘ K)_X = α_{K X}`,
`(α ∘ K)_M = α_{K M}`), between the composites `K.comp F`, `K.comp G` of
`Cattrace.DoubleCategory.Functor` (`K` then `F`). Its (T1), (T2) follow from those of `α` at `K M`,
`K N`, `K X` and the naturality of `α` in the squares `K_⊙`, `K_U`, whose images under `F`, `G`
make up the constraints of the composites. -/
def whiskerLeft (K : DoubleFunctor C₀ D₀) (α : Transformation F G) :
    Transformation (K.comp F) (K.comp G) where
  app X := α.app (K.obj X)
  naturality := (CategoryTheory.Functor.whiskerLeft K.toFunctor α.toNatTrans).naturality
  sq M := α.sq (K.mapHor M)
  sq_naturality := by
    intro X Y Z W f g M N β
    exact α.sq_naturality (K.mapSq β rfl rfl)
  sq_hcomp := by
    intro X Y Z M N
    show DoubleCategoryStruct.vcomp
        (gcomp (F.mapHcomp (K.mapHor M) (K.mapHor N)).hom
          (F.mapSq (K.mapHcomp M N).hom (F.map_id _) (F.map_id _)))
        (α.sq (K.mapHor (hcomp M N))) (Category.id_comp _) (Category.id_comp _) =
      DoubleCategoryStruct.vcomp (hcompSq (α.sq (K.mapHor M)) (α.sq (K.mapHor N)))
        (gcomp (G.mapHcomp (K.mapHor M) (K.mapHor N)).hom
          (G.mapSq (K.mapHcomp M N).hom (G.map_id _) (G.map_id _)))
        (Category.comp_id _) (Category.comp_id _)
    rw [DoubleCategory.gcomp_vcomp,
      α.sq_naturality' (K.mapHcomp M N).hom (F.map_id _) (F.map_id _) (G.map_id _) (G.map_id _)
        (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _),
      ← DoubleCategory.vcomp_assoc (F.mapHcomp (K.mapHor M) (K.mapHor N)).hom
        (α.sq (hcomp (K.mapHor M) (K.mapHor N)))
        (G.mapSq (K.mapHcomp M N).hom (G.map_id _) (G.map_id _))
        (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
        (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _),
      α.sq_hcomp (K.mapHor M) (K.mapHor N), DoubleCategory.vcomp_gcomp]
  sq_unit := by
    intro X
    show DoubleCategoryStruct.vcomp
        (gcomp (F.mapUnit (K.obj X)).hom (F.mapSq (K.mapUnit X).hom (F.map_id _) (F.map_id _)))
        (α.sq (K.mapHor (unit X))) (Category.id_comp _) (Category.id_comp _) =
      DoubleCategoryStruct.vcomp (unitSq (α.app (K.obj X)))
        (gcomp (G.mapUnit (K.obj X)).hom (G.mapSq (K.mapUnit X).hom (G.map_id _) (G.map_id _)))
        (Category.comp_id _) (Category.comp_id _)
    rw [DoubleCategory.gcomp_vcomp,
      α.sq_naturality' (K.mapUnit X).hom (F.map_id _) (F.map_id _) (G.map_id _) (G.map_id _)
        (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _),
      ← DoubleCategory.vcomp_assoc (F.mapUnit (K.obj X)).hom (α.sq (unit (K.obj X)))
        (G.mapSq (K.mapUnit X).hom (G.map_id _) (G.map_id _))
        (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
        (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _),
      α.sq_unit (K.obj X), DoubleCategory.vcomp_gcomp]

@[simp] theorem whiskerLeft_app (K : DoubleFunctor C₀ D₀) (α : Transformation F G) (X : C₀) :
    (whiskerLeft K α).app X = α.app (K.obj X) := rfl

@[simp] theorem whiskerLeft_sq (K : DoubleFunctor C₀ D₀) (α : Transformation F G) {X Y : C₀}
    (M : Hor X Y) : (whiskerLeft K α).sq M = α.sq (K.mapHor M) := rfl

/-- Post-whiskering: for `α : F ⇒ G : D → E` and a double functor `H : E → E'`, the transformation
`H ∘ α : H ∘ F ⇒ H ∘ G` (Shulman's `H ∘ α`, componentwise: `(H ∘ α)_A = H(α_A)`,
`(H ∘ α)_M = H(α_M)`), between the composites `F.comp H`, `G.comp H` (`F` then `H`). Its (T1), (T2)
are the images under `H` of those of `α`, conjugated by the naturality of `H_⊙`, `H_U` in squares
(`mapHcomp_naturality'`, `mapUnit_naturality'`): the constraints of `H` enter the proofs, not the
components. -/
def whiskerRight (α : Transformation F G) (H : DoubleFunctor E₀ C₀) :
    Transformation (F.comp H) (G.comp H) where
  app A := H.map (α.app A)
  naturality := (CategoryTheory.Functor.whiskerRight α.toNatTrans H.toFunctor).naturality
  sq M := H.mapSq (α.sq M) rfl rfl
  sq_naturality := by
    intro A B C D f g M N β
    show DoubleCategoryStruct.vcomp (H.mapSq (F.mapSq β rfl rfl) rfl rfl) (H.mapSq (α.sq N) rfl rfl)
        _ _ =
      DoubleCategoryStruct.vcomp (H.mapSq (α.sq M) rfl rfl) (H.mapSq (G.mapSq β rfl rfl) rfl rfl)
        rfl rfl
    rw [← H.mapSq_vcomp' (F.mapSq β rfl rfl) (α.sq N) (α.naturality f) (α.naturality g) rfl rfl
        rfl rfl _ _ (H.map_comp _ _) (H.map_comp _ _),
      α.sq_naturality β,
      H.mapSq_vcomp' (α.sq M) (G.mapSq β rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl
        (H.map_comp _ _) (H.map_comp _ _)]
  sq_hcomp := by
    intro A B C M N
    show DoubleCategoryStruct.vcomp
        (gcomp (H.mapHcomp (F.mapHor M) (F.mapHor N)).hom
          (H.mapSq (F.mapHcomp M N).hom (H.map_id _) (H.map_id _)))
        (H.mapSq (α.sq (hcomp M N)) rfl rfl) (Category.id_comp _) (Category.id_comp _) =
      DoubleCategoryStruct.vcomp (hcompSq (H.mapSq (α.sq M) rfl rfl) (H.mapSq (α.sq N) rfl rfl))
        (gcomp (H.mapHcomp (G.mapHor M) (G.mapHor N)).hom
          (H.mapSq (G.mapHcomp M N).hom (H.map_id _) (H.map_id _)))
        (Category.comp_id _) (Category.comp_id _)
    rw [DoubleCategory.gcomp_vcomp,
      ← H.mapSq_vcomp' (F.mapHcomp M N).hom (α.sq (hcomp M N)) (Category.id_comp _)
        (Category.id_comp _) (H.map_id _) (H.map_id _) rfl rfl (Category.id_comp _)
        (Category.id_comp _) rfl rfl,
      α.sq_hcomp M N,
      H.mapSq_vcomp' (hcompSq (α.sq M) (α.sq N)) (G.mapHcomp M N).hom (Category.comp_id _)
        (Category.comp_id _) rfl rfl (H.map_id _) (H.map_id _) (Category.comp_id _)
        (Category.comp_id _) rfl rfl,
      ← DoubleCategory.vcomp_assoc (H.mapHcomp (F.mapHor M) (F.mapHor N)).hom
        (H.mapSq (hcompSq (α.sq M) (α.sq N)) rfl rfl)
        (H.mapSq (G.mapHcomp M N).hom (H.map_id _) (H.map_id _))
        (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
        (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _),
      ← H.mapHcomp_naturality' (α.sq M) (α.sq N) rfl rfl rfl, DoubleCategory.vcomp_gcomp]
  sq_unit := by
    intro A
    show DoubleCategoryStruct.vcomp
        (gcomp (H.mapUnit (F.obj A)).hom (H.mapSq (F.mapUnit A).hom (H.map_id _) (H.map_id _)))
        (H.mapSq (α.sq (unit A)) rfl rfl) (Category.id_comp _) (Category.id_comp _) =
      DoubleCategoryStruct.vcomp (unitSq (H.map (α.app A)))
        (gcomp (H.mapUnit (G.obj A)).hom (H.mapSq (G.mapUnit A).hom (H.map_id _) (H.map_id _)))
        (Category.comp_id _) (Category.comp_id _)
    rw [DoubleCategory.gcomp_vcomp,
      ← H.mapSq_vcomp' (F.mapUnit A).hom (α.sq (unit A)) (Category.id_comp _)
        (Category.id_comp _) (H.map_id _) (H.map_id _) rfl rfl (Category.id_comp _)
        (Category.id_comp _) rfl rfl,
      α.sq_unit A,
      H.mapSq_vcomp' (unitSq (α.app A)) (G.mapUnit A).hom (Category.comp_id _)
        (Category.comp_id _) rfl rfl (H.map_id _) (H.map_id _) (Category.comp_id _)
        (Category.comp_id _) rfl rfl,
      ← DoubleCategory.vcomp_assoc (H.mapUnit (F.obj A)).hom (H.mapSq (unitSq (α.app A)) rfl rfl)
        (H.mapSq (G.mapUnit A).hom (H.map_id _) (H.map_id _))
        (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
        (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _),
      ← H.mapUnit_naturality' (α.app A) rfl, DoubleCategory.vcomp_gcomp]

@[simp] theorem whiskerRight_app (α : Transformation F G) (H : DoubleFunctor E₀ C₀) (A : D₀) :
    (whiskerRight α H).app A = H.map (α.app A) := rfl

@[simp] theorem whiskerRight_sq (α : Transformation F G) (H : DoubleFunctor E₀ C₀) {A B : D₀}
    (M : Hor A B) : (whiskerRight α H).sq M = H.mapSq (α.sq M) rfl rfl := rfl

end Whisker

end Transformation

/-- The hom-category `Dbl(D, E)` of Shulman's 2-category `Dbl` (line 346): objects the double
functors `D → E`, morphisms the transformations, composed vertically (`Transformation.vcomp`),
identities `Transformation.id`. The axioms are those of `D₁` (`id_vcomp`, `vcomp_id`,
`vcomp_assoc` of `E`) on the squares and of `E₀` on the components. An isomorphism `F ≅ G` of this
category is an invertible transformation (lines 347-348). -/
instance DoubleFunctor.category : Category.{max u₁ v₁' v₂ w₂} (DoubleFunctor D₀ E₀) where
  Hom := Transformation
  id := Transformation.id
  comp := Transformation.vcomp
  id_comp _ := Transformation.ext (fun _ => Category.id_comp _)
    (fun _ => (Sq.cast_vcomp _ _ _ _ _ _).trans (DoubleCategory.id_vcomp _))
  comp_id _ := Transformation.ext (fun _ => Category.comp_id _)
    (fun _ => (Sq.cast_vcomp _ _ _ _ _ _).trans (DoubleCategory.vcomp_id _))
  assoc _ _ _ := Transformation.ext (fun _ => Category.assoc _ _ _)
    (fun _ => (Sq.cast_vcomp _ _ _ _ _ _).trans
      (DoubleCategory.vcomp_assoc _ _ _ rfl rfl rfl rfl _ _ rfl rfl))

namespace Transformation

variable {F G : DoubleFunctor D₀ E₀}

@[simp] theorem id_app' (F : DoubleFunctor D₀ E₀) (A : D₀) : (𝟙 F : F ⟶ F).app A = 𝟙 (F.obj A) :=
  rfl

@[simp] theorem id_sq' (F : DoubleFunctor D₀ E₀) {A B : D₀} (M : Hor A B) :
    (𝟙 F : F ⟶ F).sq M = idSq (F.mapHor M) := rfl

@[simp] theorem comp_app {K : DoubleFunctor D₀ E₀} (α : F ⟶ G) (β : G ⟶ K) (A : D₀) :
    (α ≫ β).app A = α.app A ≫ β.app A := rfl

@[simp] theorem comp_sq {K : DoubleFunctor D₀ E₀} (α : F ⟶ G) (β : G ⟶ K) {A B : D₀}
    (M : Hor A B) : (α ≫ β).sq M = DoubleCategoryStruct.vcomp (α.sq M) (β.sq M) rfl rfl := rfl

/-! ### Invertible transformations

"A 2-cell `α` in `Dbl` is an isomorphism just when each `α_A`, and each `α_M`, is invertible"
(Shulman line 347-348). An invertible transformation is an isomorphism `e : F ≅ G` of `Dbl(D, E)`;
the lemmas below read off the invertibility of its components: `e.inv.app A` inverts `e.hom.app A`
in `E₀`, and `e.inv.sq M : G M → F M` over `(e.inv.app A, e.inv.app B)` inverts `e.hom.sq M` in the
category `D₁ = Arrows E₀` (`sqArrowsIso`), the vertical composites being identity squares over the
boundaries `𝟙 ≫ 𝟙`-free form given by `app_hom_inv_id`. -/

/-- Equal transformations have equal squares, up to the transport along their equal components. -/
theorem sq_congr {α β : Transformation F G} (h : α = β) {A B : D₀} (M : Hor A B) :
    Sq.cast (congrArg (fun t : Transformation F G => t.app A) h)
      (congrArg (fun t : Transformation F G => t.app B) h) (α.sq M) = β.sq M := by
  subst h
  rfl

/-- The components of an invertible transformation are invertible: `α_A ≫ α⁻¹_A = 𝟙`. -/
theorem app_hom_inv_id (e : F ≅ G) (A : D₀) : e.hom.app A ≫ e.inv.app A = 𝟙 (F.obj A) :=
  congrArg (fun t : Transformation F F => t.app A) e.hom_inv_id

/-- The components of an invertible transformation are invertible: `α⁻¹_A ≫ α_A = 𝟙`. -/
theorem app_inv_hom_id (e : F ≅ G) (A : D₀) : e.inv.app A ≫ e.hom.app A = 𝟙 (G.obj A) :=
  congrArg (fun t : Transformation G G => t.app A) e.inv_hom_id

/-- The squares of an invertible transformation are invertible: `α_M` then `α⁻¹_M` is `1_{F M}`,
over the boundary `(𝟙, 𝟙)` given by `app_hom_inv_id`. -/
theorem sq_hom_inv_id (e : F ≅ G) {A B : D₀} (M : Hor A B) :
    DoubleCategoryStruct.vcomp (e.hom.sq M) (e.inv.sq M) (app_hom_inv_id e A) (app_hom_inv_id e B) =
      idSq (F.mapHor M) :=
  (Sq.cast_vcomp _ _ _ _ _ _).symm.trans (sq_congr e.hom_inv_id M)

/-- The squares of an invertible transformation are invertible: `α⁻¹_M` then `α_M` is `1_{G M}`. -/
theorem sq_inv_hom_id (e : F ≅ G) {A B : D₀} (M : Hor A B) :
    DoubleCategoryStruct.vcomp (e.inv.sq M) (e.hom.sq M) (app_inv_hom_id e A) (app_inv_hom_id e B) =
      idSq (G.mapHor M) :=
  (Sq.cast_vcomp _ _ _ _ _ _).symm.trans (sq_congr e.inv_hom_id M)

/-- The component `α_A : F A ≅ G A` of an invertible transformation, as an isomorphism of `E₀`. -/
@[simps] def appIso (e : F ≅ G) (A : D₀) : F.obj A ≅ G.obj A where
  hom := e.hom.app A
  inv := e.inv.app A
  hom_inv_id := app_hom_inv_id e A
  inv_hom_id := app_inv_hom_id e A

/-- The square `α_M` of an invertible transformation, as an isomorphism `(F M) ≅ (G M)` of the
category of arrows `D₁ = Arrows E₀` (Shulman: "each `α_M` is invertible", line 348). -/
def sqArrowsIso (e : F ≅ G) {A B : D₀} (M : Hor A B) :
    Arrows.of (F.mapHor M) ≅ Arrows.of (G.mapHor M) where
  hom := Arrows.homMk (e.hom.app A) (e.hom.app B) (e.hom.sq M)
  inv := Arrows.homMk (e.inv.app A) (e.inv.app B) (e.inv.sq M)
  hom_inv_id := Arrows.Hom.ext (app_hom_inv_id e A) (app_hom_inv_id e B)
    ((Sq.cast_vcomp _ _ _ _ _ _).trans (sq_hom_inv_id e M))
  inv_hom_id := Arrows.Hom.ext (app_inv_hom_id e A) (app_inv_hom_id e B)
    ((Sq.cast_vcomp _ _ _ _ _ _).trans (sq_inv_hom_id e M))

/-- The components of an invertible transformation are isomorphisms of `E₀`. -/
instance isIso_app (α : F ⟶ G) [IsIso α] (A : D₀) : IsIso (α.app A) :=
  ⟨⟨(inv α).app A, app_hom_inv_id (asIso α) A, app_inv_hom_id (asIso α) A⟩⟩

end Transformation

end DoubleCategory

end Cattrace
