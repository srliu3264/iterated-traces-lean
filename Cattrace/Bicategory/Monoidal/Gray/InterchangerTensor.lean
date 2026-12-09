import Cattrace.Bicategory.Monoidal.Gray

/-!
# The interchanger of a Gray monoid and tensoring by a 0-cell (GM4)

DAG node `lem_gray_interchanger_tensor`, in its own module (one module per node); the theorems are stated
(stage 2, G2, 2026-10-25) and proved (stage 3, G4, 2026-10-25), in the namespace `Cattrace.MonoidalBicategory`
with the names of the node's `lean.declarations`, and each docstring carries the proof. Source: Pstrągowski, *On dualizable objects
in monoidal bicategories*, `literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`,
Conventions, lines 207-209 (f_1 ⊗ ... ⊗ f_n in a Gray monoid, whose well-definedness uses these compatibilities); the derivation from the pseudofunctor axioms of `⊗` and the fields of
`Cattrace.IsGrayMonoid` is the node's (agent-written, `proof_source.by = agent`).

## Statement

Setting: B is a Gray monoid (def_gray_monoid: a monoidal bicategory def_monoidal_bicategory whose
underlying bicategory is a 2-category, with ⊗ cubical and a, L, R, π, λ, μ, ρ identities; in Lean
[MonoidalBicategory B] [IsGrayMonoid B]). Composition is diagrammatic (f ⊙ g = 'f then g', Mathlib f
≫ g); X ⊗ k := U_X ⊗ k and f ⊗ Y := f ⊗ U_Y; χ_{(f,g),(f',g')} : (f ⊙ f') ⊗ (g ⊙ g') ≅ (f ⊗ g) ⊙ (f'
⊗ g') is the tensorator (Mathlib ⊗.mapComp). The interchanger Σ_{f,k} : (f ⊗ Y) ⊙ (X' ⊗ k) ≅ (X ⊗ k)
⊙ (f ⊗ Y') (Pstrągowski line 208, his Σ_{f,g} : (1 ⊗ g)(f ⊗ 1) ⇒ (f ⊗ 1)(1 ⊗ g) in function order)
is, in any monoidal bicategory, the composite χ⁻¹_{(f,U_Y),(U_{X'},k)} ; ⊗(r_f ; l_f⁻¹, l_k ; r_k⁻¹)
; χ_{(U_X,k),(f,U_{Y'})} (Lean: Cattrace.MonoidalBicategory.interchanger f k). Claim (GM4): the
interchanger is compatible with tensoring by a 0-cell Z. (i) Σ_{f,k} ⊗ U_Z = Σ_{f,k ⊗ Z} as 2-cells,
the 1-cells ((f ⊗ Y) ⊙ (X' ⊗ k)) ⊗ Z and (f ⊗ (Y ⊗ Z)) ⊙ (X' ⊗ (k ⊗ Z)) (and likewise the targets)
being equal by the cubical equations (f ⊙ f') ⊗ Z = (f ⊗ Z) ⊙ (f' ⊗ Z), (f ⊗ Y) ⊗ Z = f ⊗ (Y ⊗ Z),
(X' ⊗ k) ⊗ Z = X' ⊗ (k ⊗ Z) of def_gray_monoid (stated heterogeneously). (ii) U_Z ⊗ Σ_{f,k} = Σ_{Z ⊗
f,k}, likewise. (iii) Σ_{f ⊗ Z,k} = Σ_{f,Z ⊗ k}: the two interchangers across a middle 0-cell agree,
the 1-cells ((f ⊗ Z) ⊗ Y) ⊙ ((X' ⊗ Z) ⊗ k) and (f ⊗ (Z ⊗ Y)) ⊙ (X' ⊗ (Z ⊗ k)) being equal by strict
associativity.

## Proof (the node's steps)

1. Unfold both sides of (i): the left is ⊗ applied to the pair (χ⁻¹ ; ⊗(unitor pair) ; χ, 1_{U_Z}),
   which splits by map₂_comp of ⊗ into ⊗(χ⁻¹_{(f,U_Y),(U_{X'},k)}, 1) ; ⊗(⊗(r_f ; l⁻¹, l_k ; r⁻¹),
   1) ; ⊗(χ_{(U_X,k),(f,U_{Y'})}, 1). [uses: mathlib_pseudofunctor, def_gray_monoid]
2. ⊗(χ_{(f,U_Y),(U_{X'},k)}, 1_{U_Z}) is, by the formula for the composition constraint of a
   composite pseudofunctor (Pseudofunctor.comp_mapComp: (F ∘ G).mapComp = G.map₂ (F.mapComp) ≪≫
   G.mapComp) and the product pseudofunctor (Pseudofunctor.prod), the composition constraint of ⊗ ∘
   (⊗ × 1) at the pairs (((f,U_Y),U_Z),((U_{X'},k),U_Z)) up to the tensorator of ⊗ at
   ((f⊗U_Y,U_Z),(U_{X'}⊗k,U_Z)), which is a cast by cubicality (def_gray_monoid). [uses:
   mathlib_pseudofunctor, def_monoidal_bicategory, def_gray_monoid]
3. By the equality ⊗ ∘ (⊗ × 1) = ⊗ ∘ (1 × ⊗) of def_gray_monoid, their composition constraints are
   (heterogeneously) equal (Cattrace.Pseudofunctor.mapComp_congr_heq); the constraint of ⊗ ∘ (1 × ⊗)
   at ((f,(U_Y,U_Z)),(U_{X'},(k,U_Z))) is χ_{(f,U_Y⊗U_Z),(U_{X'},k⊗U_Z)} up to ⊗ of the tensorator
   of 1 × ⊗, which is a cast by cubicality and U_Y ⊗ U_Z = U_{Y⊗Z}. So ⊗(χ⁻¹, 1) is
   χ⁻¹_{(f,U_{Y⊗Z}),(U_{X'},k⊗U_Z)} up to casts; likewise for ⊗(χ, 1). [uses: def_gray_monoid,
   mathlib_pseudofunctor]
4. ⊗(⊗(r_f ; l_f⁻¹, l_k ; r_k⁻¹), 1_{U_Z}) equals ⊗(r_f ; l_f⁻¹, l_{k⊗U_Z} ; r_{k⊗U_Z}⁻¹) up to
   casts: ⊗(1 ⊗ (l_k ; r_k⁻¹), 1) is the whiskering of the unitor pair by U_Z, which by
   map₂_whisker_right and the strictness of B (unitors casts) is the unitor pair of k ⊗ U_Z. [uses:
   mathlib_pseudofunctor, mathlib_bicategory, def_gray_monoid]
5. Steps 1-4 identify the two sides of (i) up to the casts along the cubical equations; since the
   endpoints are equal by those equations, the 2-cells are heterogeneously equal. (ii) is the mirror
   (1 × ⊗ in place of ⊗ × 1, left whiskering). (iii) applies the same equality ⊗ ∘ (⊗ × 1) = ⊗ ∘ (1
   × ⊗) at the triple (f, U_Z, k): χ at (((f,U_Z),U_Y),((U_{X'},U_Z),k)) equals χ at
   ((f,(U_Z,U_Y)),(U_{X'},(U_Z,k))) up to the cast tensorators, and the unitor pairs agree. [uses:
   def_gray_monoid, mathlib_bicategory]

## The Lean proof

The two sides of each claim live in different hom-categories (`(X ⊗ Y) ⊗ Z → (X' ⊗ Y') ⊗ Z` and
`X ⊗ (Y ⊗ Z) → X' ⊗ (Y' ⊗ Z)` for (i)), so the heterogeneous equality is not reduced to one conjugated
equation; instead both sides are compared with one formula in a pseudofunctor variable. For
`F : B × B × B ⥤ᵖ B` and composable 1-cells `u₁, v₁`, `u₂, v₂` of `B × B × B` with a 2-cell
`θ : u₁ ⊙ v₁ ⇒ u₂ ⊙ v₂`, put `E F := (F.mapComp u₁ v₁)⁻¹ ; F.map₂ θ ; F.mapComp u₂ v₂`; then
`E (⊗ ∘ (⊗ × 1)) ≍ E (⊗ ∘ (1 × ⊗))` by `assocSource_eq` (`Pseudofunctor.interchangerLike_heq`, proved by
`subst`), and the claims follow once each side is shown heterogeneously equal, *inside its own
hom-category*, to `E` of the pseudofunctor it belongs to: for (i), `⊗(Σ_{f,k}, 1) ≍ E (⊗ ∘ (⊗ × 1))` with
`u₁ = (f, U_Y, U_Z)`, `v₁ = (U_{X'}, k, U_Z)`, `u₂ = (U_X, k, U_Z)`, `v₂ = (f, U_{Y'}, U_Z)` and `θ` the
unitor pair with `1_{U_Z ⊙ U_Z}`, and `E (⊗ ∘ (1 × ⊗)) ≍ Σ_{f,k ⊗ U_Z}`. The constraints of the composite
pseudofunctors are written out by `assocSource_mapComp_hom`/`_inv`, `assocTarget_mapComp_hom`/`_inv`,
`assocSource_map₂`, `assocTarget_map₂` (steps 2-3); the tensorators at identity-paired factors are the casts
of the cubical fields, and the casts are absorbed by Mathlib's `eqToHom_comp_heq_iff`,
`comp_eqToHom_heq_iff` and their mirrors; the composites are compared factor by factor with Mathlib's
`heq_comp` over the equalities of the intermediate 1-cells (`comp_tensorHom_id`, `id_tensorHom_comp`,
`id_tensorHom_id`, `U_Z ⊙ U_Z = U_Z`, the strictness of `B`), the remaining tensorators by
`Pseudofunctor.mapComp_hom_heq`/`_inv_heq` over `U_Y ⊗ U_Z = U_{Y ⊗ Z}`, the whiskered 2-cells by
`tensor_map₂_heq_fst`/`_snd`, and the unitor pairs, casts in the 2-category `B` (`unitorPair_eqToHom`,
`unitorPair'_eqToHom`), by `heq_eqToHom_eqToHom` (steps 4-5). (ii) is the mirror ((⊗ ∘ (1 × ⊗)) on the
left), (iii) uses the triple `(f, U_Z, k)`.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans Cattrace.MonoidalBicategory

namespace Cattrace

namespace Pseudofunctor

variable {J : Type u₁} [Bicategory.{w₁, v₁} J] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The interchanger-shaped composite `(F.mapComp u₁ v₁)⁻¹ ; F.map₂ θ ; F.mapComp u₂ v₂` of a
pseudofunctor `F`, for composable 1-cells `u₁, v₁` and `u₂, v₂` with the same ends and a 2-cell
`θ : u₁ ⊙ v₁ ⇒ u₂ ⊙ v₂`, is heterogeneously equal for equal pseudofunctors (the tensorator and the
2-cells of `⊗ ∘ (⊗ × 1)` are those of `⊗ ∘ (1 × ⊗)` in a Gray monoid, `IsGrayMonoid.assocSource_eq`).
Proof: `subst h`. -/
theorem interchangerLike_heq {F G : CategoryTheory.Pseudofunctor J C} (h : F = G) {P Q₁ Q₂ R : J}
    (u₁ : P ⟶ Q₁) (v₁ : Q₁ ⟶ R) (u₂ : P ⟶ Q₂) (v₂ : Q₂ ⟶ R) (θ : u₁ ≫ v₁ ⟶ u₂ ≫ v₂) :
    HEq ((F.mapComp u₁ v₁).inv ≫ F.map₂ θ ≫ (F.mapComp u₂ v₂).hom)
      ((G.mapComp u₁ v₁).inv ≫ G.map₂ θ ≫ (G.mapComp u₂ v₂).hom) := by
  subst h; rfl

/-- The composition constraint of a pseudofunctor at equal pairs of 1-cells is heterogeneously
equal, `hom` part (for the tensorator at `(f, U_Y ⊗ U_Z)` versus `(f, U_{Y ⊗ Z})`). Proof: `subst`. -/
theorem mapComp_hom_heq (F : CategoryTheory.Pseudofunctor J C) {P Q R : J} {u u' : P ⟶ Q}
    {v v' : Q ⟶ R} (hu : u = u') (hv : v = v') : HEq (F.mapComp u v).hom (F.mapComp u' v').hom := by
  subst hu hv; rfl

/-- `mapComp_hom_heq` for the `inv` part. -/
theorem mapComp_inv_heq (F : CategoryTheory.Pseudofunctor J C) {P Q R : J} {u u' : P ⟶ Q}
    {v v' : Q ⟶ R} (hu : u = u') (hv : v = v') : HEq (F.mapComp u v).inv (F.mapComp u' v').inv := by
  subst hu hv; rfl

end Pseudofunctor

section HEqCasts

variable {D : Type u} [Category.{v} D]

/-- Two casts with equal domains are heterogeneously equal. Proof: `subst`. -/
theorem heq_eqToHom_eqToHom {a a' b b' : D} (ha : a = a') (p : a = b) (q : a' = b') :
    HEq (eqToHom p) (eqToHom q) := by
  subst ha p q; rfl

/-- The identities of equal objects are heterogeneously equal. -/
theorem heq_id {a a' : D} (ha : a = a') : HEq (𝟙 a) (𝟙 a') := by
  subst ha; rfl

end HEqCasts

namespace MonoidalBicategory

section ProductCells

variable {B : Type u} [Bicategory.{w, v} B]

/-- A vertical composite of three 2-cells paired with an identity 2-cell, in the product bicategory:
`(x ; y ; z, 1_w) = (x, 1_w) ; (y, 1_w) ; (z, 1_w)` (`1_w ; 1_w ; 1_w = 1_w`; `Prod.ext`). -/
theorem comp_comp_mkHom_id {X X' Y : B} {a b c d : X ⟶ X'} (x : a ⟶ b) (y : b ⟶ c) (z : c ⟶ d)
    (w : Y ⟶ Y) : (x ≫ y ≫ z) ×ₘ 𝟙 w = (x ×ₘ 𝟙 w) ≫ (y ×ₘ 𝟙 w) ≫ (z ×ₘ 𝟙 w) :=
  Prod.ext rfl (by simp)

/-- The mirror of `comp_comp_mkHom_id`: `(1_w, x ; y ; z) = (1_w, x) ; (1_w, y) ; (1_w, z)`. -/
theorem id_mkHom_comp_comp {X Y Y' : B} {a b c d : Y ⟶ Y'} (w : X ⟶ X) (x : a ⟶ b) (y : b ⟶ c)
    (z : c ⟶ d) : 𝟙 w ×ₘ (x ≫ y ≫ z) = (𝟙 w ×ₘ x) ≫ (𝟙 w ×ₘ y) ≫ (𝟙 w ×ₘ z) :=
  Prod.ext (by simp) rfl

end ProductCells

section Tensor

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `⊗` applied to pairs `(x, θ)`, `(x, θ')` with heterogeneously equal second components (over equal
1-cells) gives heterogeneously equal 2-cells. Proof: `subst`, `cases`. -/
theorem tensor_map₂_heq_snd {X X' Y Y' : B} {a b : X ⟶ X'} (x : a ⟶ b) {c c' d d' : Y ⟶ Y'}
    {θ : c ⟶ d} {θ' : c' ⟶ d'} (hc : c = c') (hd : d = d') (h : HEq θ θ') :
    HEq ((tensorFun B).map₂ (x ×ₘ θ) : (a ⊗ₘ c) ⟶ (b ⊗ₘ d))
      ((tensorFun B).map₂ (x ×ₘ θ') : (a ⊗ₘ c') ⟶ (b ⊗ₘ d')) := by
  subst hc hd; cases h; rfl

/-- The mirror of `tensor_map₂_heq_snd`, for the first components. -/
theorem tensor_map₂_heq_fst {X X' Y Y' : B} {a a' b b' : X ⟶ X'} {θ : a ⟶ b} {θ' : a' ⟶ b'}
    {c d : Y ⟶ Y'} (x : c ⟶ d) (ha : a = a') (hb : b = b') (h : HEq θ θ') :
    HEq ((tensorFun B).map₂ (θ ×ₘ x) : (a ⊗ₘ c) ⟶ (b ⊗ₘ d))
      ((tensorFun B).map₂ (θ' ×ₘ x) : (a' ⊗ₘ c) ⟶ (b' ⊗ₘ d)) := by
  subst ha hb; cases h; rfl

/-- The composition constraint of `⊗ ∘ (⊗ × 1)` at `(a, b, c)`, `(a', b', c')` (node step 2):
`⊗(χ_{(a,b),(a',b')}, 1_{c ⊙ c'}) ; χ_{(a ⊗ b, c),(a' ⊗ b', c')}`. Proof: `Pseudofunctor.comp_mapComp` twice
and `Pseudofunctor.prod_mapComp` (`mathlib_pseudofunctor`, `def_pseudofunctor_prod`), with the constraint
of the strict `prodAssocInv` an identity (`eqToIso rfl`, `map₂_id`); written as a `show` since
`Pseudofunctor.comp` is not reducible. -/
theorem assocSource_mapComp_hom {X X' X'' Y Y' Y'' Z Z' Z'' : B} (a : X ⟶ X') (b : Y ⟶ Y')
    (c : Z ⟶ Z') (a' : X' ⟶ X'') (b' : Y' ⟶ Y'') (c' : Z' ⟶ Z'') :
    ((assocSource B (tensorFun B)).mapComp (a ×ₘ (b ×ₘ c)) (a' ×ₘ (b' ×ₘ c'))).hom =
      (tensorFun B).map₂ (((tensorFun B).mapComp (a ×ₘ b) (a' ×ₘ b')).hom ×ₘ 𝟙 (c ≫ c')) ≫
        ((tensorFun B).mapComp ((a ⊗ₘ b) ×ₘ c) ((a' ⊗ₘ b') ×ₘ c')).hom := by
  show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂
      (𝟙 (((a ×ₘ b) ×ₘ c) ≫ ((a' ×ₘ b') ×ₘ c')))) ≫ _ = _
  rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
  erw [Category.id_comp]
  rfl

/-- The inverse of the composition constraint of `⊗ ∘ (⊗ × 1)`:
`χ⁻¹_{(a ⊗ b, c),(a' ⊗ b', c')} ; ⊗(χ⁻¹_{(a,b),(a',b')}, 1_{c ⊙ c'})`. Proof as for `assocSource_mapComp_hom`. -/
theorem assocSource_mapComp_inv {X X' X'' Y Y' Y'' Z Z' Z'' : B} (a : X ⟶ X') (b : Y ⟶ Y')
    (c : Z ⟶ Z') (a' : X' ⟶ X'') (b' : Y' ⟶ Y'') (c' : Z' ⟶ Z'') :
    ((assocSource B (tensorFun B)).mapComp (a ×ₘ (b ×ₘ c)) (a' ×ₘ (b' ×ₘ c'))).inv =
      ((tensorFun B).mapComp ((a ⊗ₘ b) ×ₘ c) ((a' ⊗ₘ b') ×ₘ c')).inv ≫
        (tensorFun B).map₂ (((tensorFun B).mapComp (a ×ₘ b) (a' ×ₘ b')).inv ×ₘ 𝟙 (c ≫ c')) := by
  show _ ≫ (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂
      (𝟙 (((a ×ₘ b) ×ₘ c) ≫ ((a' ×ₘ b') ×ₘ c')))) = _
  rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
  erw [Category.comp_id]
  rfl

/-- The composition constraint of `⊗ ∘ (1 × ⊗)` at `(a, b, c)`, `(a', b', c')`:
`⊗(1_{a ⊙ a'}, χ_{(b,c),(b',c')}) ; χ_{(a, b ⊗ c),(a', b' ⊗ c')}`, by definition (`Pseudofunctor.comp`,
`Pseudofunctor.prod`, `Pseudofunctor.id`). -/
theorem assocTarget_mapComp_hom {X X' X'' Y Y' Y'' Z Z' Z'' : B} (a : X ⟶ X') (b : Y ⟶ Y')
    (c : Z ⟶ Z') (a' : X' ⟶ X'') (b' : Y' ⟶ Y'') (c' : Z' ⟶ Z'') :
    ((assocTarget B (tensorFun B)).mapComp (a ×ₘ (b ×ₘ c)) (a' ×ₘ (b' ×ₘ c'))).hom =
      (tensorFun B).map₂ (𝟙 (a ≫ a') ×ₘ ((tensorFun B).mapComp (b ×ₘ c) (b' ×ₘ c')).hom) ≫
        ((tensorFun B).mapComp (a ×ₘ (b ⊗ₘ c)) (a' ×ₘ (b' ⊗ₘ c'))).hom := rfl

/-- The inverse of the composition constraint of `⊗ ∘ (1 × ⊗)`, by definition. -/
theorem assocTarget_mapComp_inv {X X' X'' Y Y' Y'' Z Z' Z'' : B} (a : X ⟶ X') (b : Y ⟶ Y')
    (c : Z ⟶ Z') (a' : X' ⟶ X'') (b' : Y' ⟶ Y'') (c' : Z' ⟶ Z'') :
    ((assocTarget B (tensorFun B)).mapComp (a ×ₘ (b ×ₘ c)) (a' ×ₘ (b' ×ₘ c'))).inv =
      ((tensorFun B).mapComp (a ×ₘ (b ⊗ₘ c)) (a' ×ₘ (b' ⊗ₘ c'))).inv ≫
        (tensorFun B).map₂ (𝟙 (a ≫ a') ×ₘ ((tensorFun B).mapComp (b ×ₘ c) (b' ×ₘ c')).inv) := rfl

/-- `⊗ ∘ (⊗ × 1)` on 2-cells: `(α, β, γ) ↦ ⊗(⊗(α, β), γ)`, by definition. -/
theorem assocSource_map₂ {X X' Y Y' Z Z' : B} {a a' : X ⟶ X'} {b b' : Y ⟶ Y'} {c c' : Z ⟶ Z'}
    (α : a ⟶ a') (β : b ⟶ b') (γ : c ⟶ c') :
    (assocSource B (tensorFun B)).map₂ ((α ×ₘ (β ×ₘ γ) : (a ×ₘ (b ×ₘ c)) ⟶ (a' ×ₘ (b' ×ₘ c')))) =
      ((tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ β) ×ₘ γ) :
        ((a ⊗ₘ b) ⊗ₘ c) ⟶ ((a' ⊗ₘ b') ⊗ₘ c')) := rfl

/-- `⊗ ∘ (1 × ⊗)` on 2-cells: `(α, β, γ) ↦ ⊗(α, ⊗(β, γ))`, by definition. -/
theorem assocTarget_map₂ {X X' Y Y' Z Z' : B} {a a' : X ⟶ X'} {b b' : Y ⟶ Y'} {c c' : Z ⟶ Z'}
    (α : a ⟶ a') (β : b ⟶ b') (γ : c ⟶ c') :
    (assocTarget B (tensorFun B)).map₂ ((α ×ₘ (β ×ₘ γ) : (a ×ₘ (b ×ₘ c)) ⟶ (a' ×ₘ (b' ×ₘ c')))) =
      ((tensorFun B).map₂ (α ×ₘ (tensorFun B).map₂ (β ×ₘ γ)) :
        (a ⊗ₘ (b ⊗ₘ c)) ⟶ (a' ⊗ₘ (b' ⊗ₘ c'))) := rfl

/-- The interchanger written out: `Σ_{f,g} = χ⁻¹_{(f,U_Y),(U_{X'},g)} ; ⊗(r_f ; l_f⁻¹, l_g ; r_g⁻¹) ;
χ_{(U_X,g),(f,U_{Y'})}` (node step 1), by definition of `interchanger`. -/
theorem interchanger_hom {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (interchanger f g).hom =
      ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g)).inv ≫
        ((tensorFun B).map₂ (((ρ_ f).hom ≫ (λ_ f).inv) ×ₘ ((λ_ g).hom ≫ (ρ_ g).inv)) ≫
          ((tensorFun B).mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y')).hom) := rfl

end Tensor

end MonoidalBicategory

end Cattrace

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] [IsGrayMonoid B]

/-- In a Gray monoid the unitor pair `r_f ; l_f⁻¹ : f ⊙ U ⇒ U ⊙ f` is a cast (the unitors of the
2-category `B` are casts, `Bicategory.Strict.rightUnitor_eqToIso`, `leftUnitor_eqToIso`; `eqToHom_trans`). -/
theorem unitorPair_eqToHom {X X' : B} (f : X ⟶ X') :
    (ρ_ f).hom ≫ (λ_ f).inv =
      eqToHom ((Bicategory.Strict.comp_id f).trans (Bicategory.Strict.id_comp f).symm) := by
  rw [Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv, eqToHom_trans]

/-- In a Gray monoid the unitor pair `l_g ; r_g⁻¹ : U ⊙ g ⇒ g ⊙ U` is a cast. -/
theorem unitorPair'_eqToHom {X X' : B} (f : X ⟶ X') :
    (λ_ f).hom ≫ (ρ_ f).inv =
      eqToHom ((Bicategory.Strict.id_comp f).trans (Bicategory.Strict.comp_id f).symm) := by
  rw [Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv, eqToHom_trans]

/-- (GM4) `Σ_{f,k} ⊗ U_Z = Σ_{f,k ⊗ U_Z}`, as 2-cells between 1-cells that are equal by the cubical
equations (`comp_tensorHom_id`, `tensorHom_id_id_assoc`, `id_tensorHom_id_assoc`), hence stated
heterogeneously. Proof: both sides are built from tensorators and unitor pairs; `assocSource_eq`
identifies the tensorator of `⊗ ∘ (⊗ × 1)` with that of `⊗ ∘ (1 × ⊗)` (`mapComp_congr_heq`), i.e. `χ`
at `(((f, U_Y), U_Z), ((U_{X'}, k), U_Z))` with `χ` at `((f, (U_Y, U_Z)), (U_{X'}, (k, U_Z)))`, and the
cubical fields make the remaining tensorators casts; `⊗` of a unitor pair whiskered by `U_Z` is the
unitor pair of the whiskered 1-cells by `map₂_whisker_right`.

In Lean (see the module docstring): with `u₁ = (f, U_Y, U_Z)`, `v₁ = (U_{X'}, k, U_Z)`, `u₂ = (U_X, k, U_Z)`,
`v₂ = (f, U_{Y'}, U_Z)` and `θ = (r_f ; l_f⁻¹, l_k ; r_k⁻¹, 1_{U_Z ⊙ U_Z})`, the left side is
heterogeneously equal to `E (⊗ ∘ (⊗ × 1))` (`hL`: `comp_comp_mkHom_id`, `map₂_comp` split `⊗(Σ, 1)` into
three factors, which differ from those of `E` only by the cubical casts `tensor_mapComp_id_right` and by
`U_Z` versus `U_Z ⊙ U_Z`), and `E (⊗ ∘ (1 × ⊗))` to the right side (`hR`: the tensorators at
`(U_Y, U_Z), (k, U_Z)` and `(k, U_Z), (U_{Y'}, U_Z)` are casts, `U_Y ⊗ U_Z = U_{Y ⊗ Z}`, and the whiskered
unitor pair `⊗(l_k ; r_k⁻¹, 1)` and `l_{k ⊗ U_Z} ; r⁻¹_{k ⊗ U_Z}` are casts with equal domains). -/
theorem interchanger_tensorHom_id_heq {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') (Z : B) :
    HEq ((tensorFun B).map₂ ((interchanger f k).hom ×ₘ 𝟙 (𝟙 Z)) :
        ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ⊗ₘ 𝟙 Z ⟶ ((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')) ⊗ₘ 𝟙 Z)
      (interchanger f (k ⊗ₘ 𝟙 Z)).hom := by
  have hZ : 𝟙 Z = 𝟙 Z ≫ 𝟙 Z := (Category.comp_id _).symm
  have key := Pseudofunctor.interchangerLike_heq (IsGrayMonoid.assocSource_eq (B := B))
    (f ×ₘ (𝟙 Y ×ₘ 𝟙 Z)) (𝟙 X' ×ₘ (k ×ₘ 𝟙 Z)) (𝟙 X ×ₘ (k ×ₘ 𝟙 Z)) (f ×ₘ (𝟙 Y' ×ₘ 𝟙 Z))
    (((ρ_ f).hom ≫ (λ_ f).inv) ×ₘ (((λ_ k).hom ≫ (ρ_ k).inv) ×ₘ 𝟙 (𝟙 Z ≫ 𝟙 Z)))
  have hL : HEq ((tensorFun B).map₂ ((interchanger f k).hom ×ₘ 𝟙 (𝟙 Z)) :
        ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ⊗ₘ 𝟙 Z ⟶ ((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')) ⊗ₘ 𝟙 Z)
      (((assocSource B (tensorFun B)).mapComp (f ×ₘ (𝟙 Y ×ₘ 𝟙 Z)) (𝟙 X' ×ₘ (k ×ₘ 𝟙 Z))).inv ≫
        (assocSource B (tensorFun B)).map₂
          (((ρ_ f).hom ≫ (λ_ f).inv) ×ₘ (((λ_ k).hom ≫ (ρ_ k).inv) ×ₘ 𝟙 (𝟙 Z ≫ 𝟙 Z))) ≫
        ((assocSource B (tensorFun B)).mapComp (𝟙 X ×ₘ (k ×ₘ 𝟙 Z)) (f ×ₘ (𝟙 Y' ×ₘ 𝟙 Z))).hom) := by
    rw [assocSource_mapComp_inv, assocSource_mapComp_hom, assocSource_map₂,
      IsGrayMonoid.tensor_mapComp_id_right, IsGrayMonoid.tensor_mapComp_id_right, eqToIso.inv,
      eqToIso.hom, interchanger_hom, comp_comp_mkHom_id, PrelaxFunctor.map₂_comp,
      PrelaxFunctor.map₂_comp]
    refine heq_comp (comp_tensorHom_id _ _ _)
      (congrArg (fun c => ((f ≫ 𝟙 X') ⊗ₘ (𝟙 Y ≫ k)) ⊗ₘ c) hZ) (comp_tensorHom_id _ _ _)
      ((heq_eqToHom_comp_iff _ _ _).2 (tensor_map₂_heq_snd _ hZ hZ (heq_id hZ)))
      (heq_comp (congrArg (fun c => ((f ≫ 𝟙 X') ⊗ₘ (𝟙 Y ≫ k)) ⊗ₘ c) hZ)
        (congrArg (fun c => ((𝟙 X ≫ f) ⊗ₘ (k ≫ 𝟙 Y')) ⊗ₘ c) hZ) (comp_tensorHom_id _ _ _)
        (tensor_map₂_heq_snd _ hZ hZ (heq_id hZ))
        ((heq_comp_eqToHom_iff _ _ _).2 (tensor_map₂_heq_snd _ hZ hZ (heq_id hZ))))
  have hR : HEq
      (((assocTarget B (tensorFun B)).mapComp (f ×ₘ (𝟙 Y ×ₘ 𝟙 Z)) (𝟙 X' ×ₘ (k ×ₘ 𝟙 Z))).inv ≫
        (assocTarget B (tensorFun B)).map₂
          (((ρ_ f).hom ≫ (λ_ f).inv) ×ₘ (((λ_ k).hom ≫ (ρ_ k).inv) ×ₘ 𝟙 (𝟙 Z ≫ 𝟙 Z))) ≫
        ((assocTarget B (tensorFun B)).mapComp (𝟙 X ×ₘ (k ×ₘ 𝟙 Z)) (f ×ₘ (𝟙 Y' ×ₘ 𝟙 Z))).hom)
      (interchanger f (k ⊗ₘ 𝟙 Z)).hom := by
    rw [assocTarget_mapComp_inv, assocTarget_mapComp_hom, assocTarget_map₂,
      IsGrayMonoid.tensor_mapComp_id_right (𝟙 Y) k Z, IsGrayMonoid.tensor_mapComp_id_right k (𝟙 Y') Z,
      eqToIso.inv, eqToIso.hom, tensor_map₂_id_eqToHom, tensor_map₂_id_eqToHom, interchanger_hom]
    have e₂ : (𝟙 Y ≫ k) ⊗ₘ (𝟙 Z ≫ 𝟙 Z) = 𝟙 (Y ⊗ Z) ≫ (k ⊗ₘ 𝟙 Z) := by
      simp only [Category.id_comp, Category.comp_id]
    have e₃ : (k ≫ 𝟙 Y') ⊗ₘ (𝟙 Z ≫ 𝟙 Z) = (k ⊗ₘ 𝟙 Z) ≫ 𝟙 (Y' ⊗ Z) := by
      simp only [Category.comp_id]
    refine heq_comp (congrArg (fun g => (f ⊗ₘ g) ≫ (𝟙 X' ⊗ₘ (k ⊗ₘ 𝟙 Z))) (id_tensorHom_id Y Z))
      (congrArg (fun c => (f ≫ 𝟙 X') ⊗ₘ c) e₂)
      (congrArg (fun g => (𝟙 X ⊗ₘ (k ⊗ₘ 𝟙 Z)) ≫ (f ⊗ₘ g)) (id_tensorHom_id Y' Z))
      ((comp_eqToHom_heq_iff _ _ _).2
        (Pseudofunctor.mapComp_inv_heq _ (congrArg (fun g => f ×ₘ g) (id_tensorHom_id Y Z)) rfl))
      (heq_comp (congrArg (fun c => (f ≫ 𝟙 X') ⊗ₘ c) e₂) (congrArg (fun c => (𝟙 X ≫ f) ⊗ₘ c) e₃)
        (congrArg (fun g => (𝟙 X ⊗ₘ (k ⊗ₘ 𝟙 Z)) ≫ (f ⊗ₘ g)) (id_tensorHom_id Y' Z))
        (tensor_map₂_heq_snd _ e₂ e₃ ?_)
        ((eqToHom_comp_heq_iff _ _ _).2
          (Pseudofunctor.mapComp_hom_heq _ rfl (congrArg (fun g => f ×ₘ g) (id_tensorHom_id Y' Z)))))
    rw [unitorPair'_eqToHom, unitorPair'_eqToHom, tensor_map₂_eqToHom_id]
    exact heq_eqToHom_eqToHom e₂ _ _
  exact hL.trans (key.trans hR)

/-- (GM4) `U_Z ⊗ Σ_{f,k} = Σ_{U_Z ⊗ f,k}`; proof as for `interchanger_tensorHom_id_heq`, mirrored: here the
left side lives on the `⊗ ∘ (1 × ⊗)` side and the right side on the `⊗ ∘ (⊗ × 1)` side, with
`u₁ = (U_Z, f, U_Y)`, `v₁ = (U_Z, U_{X'}, k)`, `u₂ = (U_Z, U_X, k)`, `v₂ = (U_Z, f, U_{Y'})`,
`θ = (1_{U_Z ⊙ U_Z}, r_f ; l_f⁻¹, l_k ; r_k⁻¹)`, the cubical casts `tensor_mapComp_id_left`, `id_tensorHom_comp`
and `U_Z ⊗ U_X = U_{Z ⊗ X}`. -/
theorem id_tensorHom_interchanger_heq (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEq ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (interchanger f k).hom) :
        𝟙 Z ⊗ₘ ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ⟶ 𝟙 Z ⊗ₘ ((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')))
      (interchanger (𝟙 Z ⊗ₘ f) k).hom := by
  have hZ : 𝟙 Z = 𝟙 Z ≫ 𝟙 Z := (Category.comp_id _).symm
  have key := Pseudofunctor.interchangerLike_heq (IsGrayMonoid.assocSource_eq (B := B))
    (𝟙 Z ×ₘ (f ×ₘ 𝟙 Y)) (𝟙 Z ×ₘ (𝟙 X' ×ₘ k)) (𝟙 Z ×ₘ (𝟙 X ×ₘ k)) (𝟙 Z ×ₘ (f ×ₘ 𝟙 Y'))
    (𝟙 (𝟙 Z ≫ 𝟙 Z) ×ₘ (((ρ_ f).hom ≫ (λ_ f).inv) ×ₘ ((λ_ k).hom ≫ (ρ_ k).inv)))
  have hL : HEq ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (interchanger f k).hom) :
        𝟙 Z ⊗ₘ ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ⟶ 𝟙 Z ⊗ₘ ((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')))
      (((assocTarget B (tensorFun B)).mapComp (𝟙 Z ×ₘ (f ×ₘ 𝟙 Y)) (𝟙 Z ×ₘ (𝟙 X' ×ₘ k))).inv ≫
        (assocTarget B (tensorFun B)).map₂
          (𝟙 (𝟙 Z ≫ 𝟙 Z) ×ₘ (((ρ_ f).hom ≫ (λ_ f).inv) ×ₘ ((λ_ k).hom ≫ (ρ_ k).inv))) ≫
        ((assocTarget B (tensorFun B)).mapComp (𝟙 Z ×ₘ (𝟙 X ×ₘ k)) (𝟙 Z ×ₘ (f ×ₘ 𝟙 Y'))).hom) := by
    rw [assocTarget_mapComp_inv, assocTarget_mapComp_hom, assocTarget_map₂,
      IsGrayMonoid.tensor_mapComp_id_left, IsGrayMonoid.tensor_mapComp_id_left, eqToIso.inv,
      eqToIso.hom, interchanger_hom, id_mkHom_comp_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
    refine heq_comp (id_tensorHom_comp _ _ _)
      (congrArg (fun c => c ⊗ₘ ((f ≫ 𝟙 X') ⊗ₘ (𝟙 Y ≫ k))) hZ) (id_tensorHom_comp _ _ _)
      ((heq_eqToHom_comp_iff _ _ _).2 (tensor_map₂_heq_fst _ hZ hZ (heq_id hZ)))
      (heq_comp (congrArg (fun c => c ⊗ₘ ((f ≫ 𝟙 X') ⊗ₘ (𝟙 Y ≫ k))) hZ)
        (congrArg (fun c => c ⊗ₘ ((𝟙 X ≫ f) ⊗ₘ (k ≫ 𝟙 Y'))) hZ) (id_tensorHom_comp _ _ _)
        (tensor_map₂_heq_fst _ hZ hZ (heq_id hZ))
        ((heq_comp_eqToHom_iff _ _ _).2 (tensor_map₂_heq_fst _ hZ hZ (heq_id hZ))))
  have hR : HEq
      (((assocSource B (tensorFun B)).mapComp (𝟙 Z ×ₘ (f ×ₘ 𝟙 Y)) (𝟙 Z ×ₘ (𝟙 X' ×ₘ k))).inv ≫
        (assocSource B (tensorFun B)).map₂
          (𝟙 (𝟙 Z ≫ 𝟙 Z) ×ₘ (((ρ_ f).hom ≫ (λ_ f).inv) ×ₘ ((λ_ k).hom ≫ (ρ_ k).inv))) ≫
        ((assocSource B (tensorFun B)).mapComp (𝟙 Z ×ₘ (𝟙 X ×ₘ k)) (𝟙 Z ×ₘ (f ×ₘ 𝟙 Y'))).hom)
      (interchanger (𝟙 Z ⊗ₘ f) k).hom := by
    rw [assocSource_mapComp_inv, assocSource_mapComp_hom, assocSource_map₂,
      IsGrayMonoid.tensor_mapComp_id_left Z f (𝟙 X'), IsGrayMonoid.tensor_mapComp_id_left Z (𝟙 X) f,
      eqToIso.inv, eqToIso.hom, tensor_map₂_eqToHom_id, tensor_map₂_eqToHom_id, interchanger_hom]
    have e₂ : (𝟙 Z ≫ 𝟙 Z) ⊗ₘ (f ≫ 𝟙 X') = (𝟙 Z ⊗ₘ f) ≫ 𝟙 (Z ⊗ X') := by
      simp only [Category.comp_id]
    have e₃ : (𝟙 Z ≫ 𝟙 Z) ⊗ₘ (𝟙 X ≫ f) = 𝟙 (Z ⊗ X) ≫ (𝟙 Z ⊗ₘ f) := by
      simp only [Category.id_comp, Category.comp_id]
    refine heq_comp (congrArg (fun g => ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 Y) ≫ (g ⊗ₘ k)) (id_tensorHom_id Z X'))
      (congrArg (fun c => c ⊗ₘ (𝟙 Y ≫ k)) e₂)
      (congrArg (fun g => (g ⊗ₘ k) ≫ ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 Y')) (id_tensorHom_id Z X))
      ((comp_eqToHom_heq_iff _ _ _).2
        (Pseudofunctor.mapComp_inv_heq _ rfl (congrArg (fun g => g ×ₘ k) (id_tensorHom_id Z X'))))
      (heq_comp (congrArg (fun c => c ⊗ₘ (𝟙 Y ≫ k)) e₂) (congrArg (fun c => c ⊗ₘ (k ≫ 𝟙 Y')) e₃)
        (congrArg (fun g => (g ⊗ₘ k) ≫ ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 Y')) (id_tensorHom_id Z X))
        (tensor_map₂_heq_fst _ e₂ e₃ ?_)
        ((eqToHom_comp_heq_iff _ _ _).2
          (Pseudofunctor.mapComp_hom_heq _ (congrArg (fun g => g ×ₘ k) (id_tensorHom_id Z X)) rfl)))
    rw [unitorPair_eqToHom, unitorPair_eqToHom, tensor_map₂_id_eqToHom]
    exact heq_eqToHom_eqToHom e₂ _ _
  exact hL.trans (key.symm.trans hR)

/-- (GM4) `Σ_{f ⊗ U_Z,k} = Σ_{f,U_Z ⊗ k}`: the two interchangers across a middle 0-cell `Z` agree;
proof as for `interchanger_tensorHom_id_heq`, using `assocSource_eq` at the triple `(f, U_Z, k)`:
`u₁ = (f, U_Z, U_Y)`, `v₁ = (U_{X'}, U_Z, k)`, `u₂ = (U_X, U_Z, k)`, `v₂ = (f, U_Z, U_{Y'})`,
`θ = (r_f ; l_f⁻¹, 1_{U_Z ⊙ U_Z}, l_k ; r_k⁻¹)`; the left side is on the `⊗ ∘ (⊗ × 1)` side (casts
`tensor_mapComp_id_right`, `U_{X'} ⊗ U_Z = U_{X' ⊗ Z}`), the right side on the `⊗ ∘ (1 × ⊗)` side (casts
`tensor_mapComp_id_left`, `U_Z ⊗ U_Y = U_{Z ⊗ Y}`). -/
theorem interchanger_tensorHom_id_id_tensorHom_heq {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    HEq (interchanger (f ⊗ₘ 𝟙 Z) k).hom (interchanger f (𝟙 Z ⊗ₘ k)).hom := by
  have key := Pseudofunctor.interchangerLike_heq (IsGrayMonoid.assocSource_eq (B := B))
    (f ×ₘ (𝟙 Z ×ₘ 𝟙 Y)) (𝟙 X' ×ₘ (𝟙 Z ×ₘ k)) (𝟙 X ×ₘ (𝟙 Z ×ₘ k)) (f ×ₘ (𝟙 Z ×ₘ 𝟙 Y'))
    (((ρ_ f).hom ≫ (λ_ f).inv) ×ₘ (𝟙 (𝟙 Z ≫ 𝟙 Z) ×ₘ ((λ_ k).hom ≫ (ρ_ k).inv)))
  have hL : HEq (interchanger (f ⊗ₘ 𝟙 Z) k).hom
      (((assocSource B (tensorFun B)).mapComp (f ×ₘ (𝟙 Z ×ₘ 𝟙 Y)) (𝟙 X' ×ₘ (𝟙 Z ×ₘ k))).inv ≫
        (assocSource B (tensorFun B)).map₂
          (((ρ_ f).hom ≫ (λ_ f).inv) ×ₘ (𝟙 (𝟙 Z ≫ 𝟙 Z) ×ₘ ((λ_ k).hom ≫ (ρ_ k).inv))) ≫
        ((assocSource B (tensorFun B)).mapComp (𝟙 X ×ₘ (𝟙 Z ×ₘ k)) (f ×ₘ (𝟙 Z ×ₘ 𝟙 Y'))).hom) := by
    rw [assocSource_mapComp_inv, assocSource_mapComp_hom, assocSource_map₂,
      IsGrayMonoid.tensor_mapComp_id_right f (𝟙 X') Z, IsGrayMonoid.tensor_mapComp_id_right (𝟙 X) f Z,
      eqToIso.inv, eqToIso.hom, tensor_map₂_eqToHom_id, tensor_map₂_eqToHom_id, interchanger_hom]
    have e₂ : (f ⊗ₘ 𝟙 Z) ≫ 𝟙 (X' ⊗ Z) = (f ≫ 𝟙 X') ⊗ₘ (𝟙 Z ≫ 𝟙 Z) := by
      simp only [Category.comp_id]
    have e₃ : 𝟙 (X ⊗ Z) ≫ (f ⊗ₘ 𝟙 Z) = (𝟙 X ≫ f) ⊗ₘ (𝟙 Z ≫ 𝟙 Z) := by
      simp only [Category.id_comp, Category.comp_id]
    refine heq_comp (congrArg (fun g => ((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (g ⊗ₘ k)) (id_tensorHom_id X' Z).symm)
      (congrArg (fun c => c ⊗ₘ (𝟙 Y ≫ k)) e₂)
      (congrArg (fun g => (g ⊗ₘ k) ≫ ((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y')) (id_tensorHom_id X Z).symm)
      ((heq_comp_eqToHom_iff _ _ _).2
        (Pseudofunctor.mapComp_inv_heq _ rfl (congrArg (fun g => g ×ₘ k) (id_tensorHom_id X' Z).symm)))
      (heq_comp (congrArg (fun c => c ⊗ₘ (𝟙 Y ≫ k)) e₂) (congrArg (fun c => c ⊗ₘ (k ≫ 𝟙 Y')) e₃)
        (congrArg (fun g => (g ⊗ₘ k) ≫ ((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y')) (id_tensorHom_id X Z).symm)
        (tensor_map₂_heq_fst _ e₂ e₃ ?_)
        ((heq_eqToHom_comp_iff _ _ _).2
          (Pseudofunctor.mapComp_hom_heq _ (congrArg (fun g => g ×ₘ k) (id_tensorHom_id X Z).symm) rfl)))
    rw [unitorPair_eqToHom, unitorPair_eqToHom, tensor_map₂_eqToHom_id]
    exact heq_eqToHom_eqToHom e₂ _ _
  have hR : HEq
      (((assocTarget B (tensorFun B)).mapComp (f ×ₘ (𝟙 Z ×ₘ 𝟙 Y)) (𝟙 X' ×ₘ (𝟙 Z ×ₘ k))).inv ≫
        (assocTarget B (tensorFun B)).map₂
          (((ρ_ f).hom ≫ (λ_ f).inv) ×ₘ (𝟙 (𝟙 Z ≫ 𝟙 Z) ×ₘ ((λ_ k).hom ≫ (ρ_ k).inv))) ≫
        ((assocTarget B (tensorFun B)).mapComp (𝟙 X ×ₘ (𝟙 Z ×ₘ k)) (f ×ₘ (𝟙 Z ×ₘ 𝟙 Y'))).hom)
      (interchanger f (𝟙 Z ⊗ₘ k)).hom := by
    rw [assocTarget_mapComp_inv, assocTarget_mapComp_hom, assocTarget_map₂,
      IsGrayMonoid.tensor_mapComp_id_left Z (𝟙 Y) k, IsGrayMonoid.tensor_mapComp_id_left Z k (𝟙 Y'),
      eqToIso.inv, eqToIso.hom, tensor_map₂_id_eqToHom, tensor_map₂_id_eqToHom, interchanger_hom]
    have e₂ : (𝟙 Z ≫ 𝟙 Z) ⊗ₘ (𝟙 Y ≫ k) = 𝟙 (Z ⊗ Y) ≫ (𝟙 Z ⊗ₘ k) := by
      simp only [Category.id_comp, Category.comp_id]
    have e₃ : (𝟙 Z ≫ 𝟙 Z) ⊗ₘ (k ≫ 𝟙 Y') = (𝟙 Z ⊗ₘ k) ≫ 𝟙 (Z ⊗ Y') := by
      simp only [Category.comp_id]
    refine heq_comp (congrArg (fun g => (f ⊗ₘ g) ≫ (𝟙 X' ⊗ₘ (𝟙 Z ⊗ₘ k))) (id_tensorHom_id Z Y))
      (congrArg (fun c => (f ≫ 𝟙 X') ⊗ₘ c) e₂)
      (congrArg (fun g => (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ k)) ≫ (f ⊗ₘ g)) (id_tensorHom_id Z Y'))
      ((comp_eqToHom_heq_iff _ _ _).2
        (Pseudofunctor.mapComp_inv_heq _ (congrArg (fun g => f ×ₘ g) (id_tensorHom_id Z Y)) rfl))
      (heq_comp (congrArg (fun c => (f ≫ 𝟙 X') ⊗ₘ c) e₂) (congrArg (fun c => (𝟙 X ≫ f) ⊗ₘ c) e₃)
        (congrArg (fun g => (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ k)) ≫ (f ⊗ₘ g)) (id_tensorHom_id Z Y'))
        (tensor_map₂_heq_snd _ e₂ e₃ ?_)
        ((eqToHom_comp_heq_iff _ _ _).2
          (Pseudofunctor.mapComp_hom_heq _ rfl (congrArg (fun g => f ×ₘ g) (id_tensorHom_id Z Y')))))
    rw [unitorPair'_eqToHom, unitorPair'_eqToHom, tensor_map₂_id_eqToHom]
    exact heq_eqToHom_eqToHom e₂ _ _
  exact hL.trans (key.trans hR)

end Cattrace.MonoidalBicategory
