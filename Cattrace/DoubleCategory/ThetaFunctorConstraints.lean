import Cattrace.DoubleCategory.Theta
import Cattrace.DoubleCategory.CompanionComp
import Cattrace.DoubleCategory.CompanionMap
import Cattrace.DoubleCategory.CompanionUnit
import Cattrace.DoubleCategory.ThetaUnit
import Cattrace.DoubleCategory.Arrows

/-!
# The constraints of a double functor between companions are θ's

DAG node `lem_theta_double_functor_constraints` (a step Shulman omits: he suppresses the constraints
of `⊙` and of double functors, `smbicat.tex` lines 516-523). For a double functor `F : D → E`
(`Cattrace.DoubleFunctor`) and companions `c` of `f : A ⟶ B`, `d` of `g : B ⟶ C` (`Companion`):

1. `theta_mapComp`: the composition constraint `F_⊙ : F f̂ ⊙ F ĝ → F(f̂ ⊙ ĝ)` (`F.mapHcomp`) is the
   canonical isomorphism `θ` (Shulman's Lemma 3.8, `Companion.theta`) from the companion structure
   "composite of the transports", `(c.map F).comp (d.map F)` (Lemma 3.13 applied to Lemma 3.16), to
   the structure "transport of the composite", `(c.comp d).map F` (3.16 applied to 3.13).
2. `theta_mapUnit`: the unit constraint `F_U : U_{F A} → F(U_A)` (`F.mapUnit`) is `θ` from the unit
   structure `Companion.unit (F A)` (Lemma 3.12) to the transport `(Companion.unit A).map F`.

**Boundaries.** `(c.map F).comp (d.map F)` is a companion of `F f ≫ F g` and `(c.comp d).map F`
one of `F (f ≫ g)`; `Companion.unit (F A)` is a companion of `𝟙 (F A)` and `(Companion.unit A).map F`
one of `F (𝟙 A)`. `theta` compares two companions of one vertical 1-morphism, so one side is
transported along `F.map_comp`, resp. `F.map_id`, by `Companion.cast` of
`Cattrace.DoubleCategory.ThetaUnit`, which keeps the 1-cell `f̂` and composes the two squares with
identity squares over the new boundary. The transport changes nothing mathematically (the DAG node does not mention it, since in the node's prose the two
vertical morphisms are "the same").

**Proofs.** Both are the uniqueness clause of Lemma 3.8 (`Companion.theta_unique`, through the cast,
`theta_cast_eq`): the constraint, a globular isomorphism, satisfies Shulman's equation (3.9) for the
two structures. For `F_U` this is `F_U` then `F(U_{1_A})` then `F_U⁻¹ = U_{1_{F A}}`, i.e. `F(1) = 1`
and `F_U` then `F_U⁻¹ = 1`. For `F_⊙` the node's step 3 is the key lemma `compEta_map_vcomp_mapHcomp`:
`η^c` then `F_⊙ = η^t`, where `η^c` is the `η` of the composite of transports and `η^t` that of the
transport of the composite; then `η^c` then `F_⊙` then `ε^t = η^t` then `ε^t = U_{F(g ∘ f)}` by (C1) of
`(c.comp d).map F`, which is (3.9).

Consequences recorded in the node (not formalized here): with Lemmas 3.11, 3.14, 3.18
(`Companion.thetaHom_trans`, `theta_hcomp`, `Companion.map_theta`) every 2-cell built from the
constraints of the pseudofunctor `H(F)` between companion 1-cells is the θ between the syntactic
companion structures of its source and target; `lem_theta_tensorator` is the case `F = ⊗`.
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]

section CastCalculus

variable {A B C D E G : D₀} {M : Hor A B} {N : Hor C D} {P : Hor E G}

/-- A cast on the first factor of a vertical composite is absorbed into the boundary proofs. -/
theorem vcomp_cast_left {f f₁ : A ⟶ C} {g g₁ : B ⟶ D} {f' : C ⟶ E} {g' : D ⟶ G} {f'' : A ⟶ E}
    {g'' : B ⟶ G} (p : f = f₁) (q : g = g₁) (α : Sq f g M N) (β : Sq f' g' N P)
    (h : f₁ ≫ f' = f'') (k : g₁ ≫ g' = g'') (h' : f ≫ f' = f'') (k' : g ≫ g' = g'') :
    vcomp (Sq.cast p q α) β h k = vcomp α β h' k' := by
  subst p q; rfl

/-- A cast on the second factor of a vertical composite is absorbed into the boundary proofs. -/
theorem vcomp_cast_right {f : A ⟶ C} {g : B ⟶ D} {f' f₁' : C ⟶ E} {g' g₁' : D ⟶ G} {f'' : A ⟶ E}
    {g'' : B ⟶ G} (p : f' = f₁') (q : g' = g₁') (α : Sq f g M N) (β : Sq f' g' N P)
    (h : f ≫ f₁' = f'') (k : g ≫ g₁' = g'') (h' : f ≫ f' = f'') (k' : g ≫ g' = g'') :
    vcomp α (Sq.cast p q β) h k = vcomp α β h' k' := by
  subst p q; rfl

/-- Changing the boundary proofs of a vertical composite is a cast. -/
theorem vcomp_rewitness {f : A ⟶ C} {g : B ⟶ D} {f' : C ⟶ E} {g' : D ⟶ G} {a b : A ⟶ E}
    {c d : B ⟶ G} (α : Sq f g M N) (β : Sq f' g' N P) (h : f ≫ f' = a) (k : g ≫ g' = c)
    (h₀ : f ≫ f' = b) (k₀ : g ≫ g' = d) :
    vcomp α β h k = Sq.cast (h₀.symm.trans h) (k₀.symm.trans k) (vcomp α β h₀ k₀) := by
  subst h₀ k₀ h k; rfl


/-- The image of a square over a presented boundary is the cast of its literal image. -/
theorem _root_.Cattrace.DoubleFunctor.mapSq_eq_cast {E₀ : Type u₂} [Category.{v₂} E₀]
    [DoubleCategory.{w₂, v₂'} E₀] (F : DoubleFunctor D₀ E₀) {f : A ⟶ C} {g : B ⟶ D}
    (α : Sq f g M N) {f' : F.obj A ⟶ F.obj C} {g' : F.obj B ⟶ F.obj D} (hf : F.map f = f')
    (hg : F.map g = g') : F.mapSq α hf hg = Sq.cast hf hg (F.mapSq α rfl rfl) := by
  subst hf hg; rfl

end CastCalculus

namespace Companion

variable {A B : D₀}


/-- Uniqueness of `θ` across a transport (`Companion.cast` of `ThetaUnit`): a globular isomorphism
`i : f̂ ≅ f̂'` between a companion `c` of `f` and a companion `c'` of `f' = f` that satisfies (3.9), `η`
then `i` then `ε' = U_{f'}` (over the boundary `(f', f')` through `h`), is `θ_{c.cast h, c'}`. Proof:
`theta_unique` for `c.cast h`, whose `η` is `η` then `1_{f̂}` with the boundary carrying `h`; the identity
square cancels and the boundary change is a cast absorbed into the witnesses (`vcomp_rewitness`,
`vcomp_cast_left`). -/
theorem theta_cast_eq {f f' : A ⟶ B} (h : f = f') (c : Companion f) (c' : Companion f')
    (i : GlobularIso c.hat c'.hat)
    (hi : vcomp (vcomp c.η i.hom (Category.id_comp (𝟙 A)) (Category.comp_id f)) c'.ε
      (Category.id_comp f') ((Category.comp_id f).trans h) = unitSq f') :
    theta (c.cast h) c' = i := by
  refine (theta_unique (c.cast h) c' i ?_).symm
  show vcomp (vcomp (vcomp c.η (idSq c.hat) (Category.comp_id (𝟙 A)) ((Category.comp_id f).trans h))
      i.hom (Category.id_comp (𝟙 A)) (Category.comp_id f')) c'.ε (Category.id_comp f')
      (Category.comp_id f') = unitSq f'
  rw [DoubleCategory.vcomp_assoc c.η (idSq c.hat) i.hom (Category.comp_id (𝟙 A))
      ((Category.comp_id f).trans h) (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B))
      (Category.id_comp (𝟙 A)) (Category.comp_id f') (Category.id_comp (𝟙 A))
      ((Category.comp_id f).trans h),
    DoubleCategory.id_vcomp,
    vcomp_rewitness c.η i.hom (Category.id_comp (𝟙 A)) ((Category.comp_id f).trans h)
      (Category.id_comp (𝟙 A)) (Category.comp_id f),
    vcomp_cast_left _ _ _ _ _ _ (Category.id_comp f') ((Category.comp_id f).trans h)]
  exact hi


/-- A cast of the identity square of `U_A` along `p : 𝟙 A = a` (in both slots) is `U_a`. -/
theorem _root_.Cattrace.DoubleCategory.cast_idSq_unit_eq_unitSq {a : A ⟶ A} (p : 𝟙 A = a) :
    Sq.cast p p (idSq (DoubleCategoryStruct.unit A)) = unitSq a := by
  subst p; exact (DoubleCategory.unitSq_id A).symm

variable {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀] (F : DoubleFunctor D₀ E₀)

/-- **The unit constraint is a θ** (node `lem_theta_double_functor_constraints` (2)): `F_U : U_{F A} →
F(U_A)` is the canonical isomorphism from the unit companion structure of `𝟙 (F A)` (Lemma 3.12,
transported along `𝟙 (F A) = F (𝟙 A)`) to the transport along `F` of the unit structure of `𝟙 A`
(Lemma 3.16). Proof: (3.9) for `F_U` reads `U_{1_{F A}}` then `F_U` then `F(U_{1_A})` then `F_U⁻¹ =
U_{F(1_A)}`; `U_{1} = 1`, `F(1) = 1` (`mapSq_idSq_eq`) and `F_U` then `F_U⁻¹ = 1` leave the identity
square, transported along `F (𝟙 A) = 𝟙`, which is `U_{F(1_A)}`. -/
theorem theta_mapUnit (A : D₀) :
    theta ((Companion.unit (F.obj A)).cast (F.map_id A).symm) ((Companion.unit A).map F) =
      F.mapUnit A := by
  apply theta_cast_eq
  show vcomp (vcomp (unitSq (𝟙 (F.obj A))) (F.mapUnit A).hom _ _)
      (vcomp (F.mapSq (unitSq (𝟙 A)) rfl (F.map_id A)) (F.mapUnit A).inv _ _) _ _ =
    unitSq (F.map (𝟙 A))
  rw [DoubleCategory.unitSq_id (F.obj A), DoubleCategory.id_vcomp, DoubleCategory.unitSq_id A,
    F.mapSq_idSq_eq (DoubleCategoryStruct.unit A) rfl (F.map_id A) (F.map_id A).symm rfl,
    DoubleCategory.vcomp_assoc (idSq _) (idSq _) (F.mapUnit A).inv _ _ (Category.id_comp _)
      (Category.id_comp _) _ _ ((Category.id_comp _).trans (F.map_id A).symm) (Category.id_comp _),
    DoubleCategory.id_vcomp,
    vcomp_rewitness (idSq _) (F.mapUnit A).inv _ _ (Category.id_comp _) (Category.id_comp _),
    DoubleCategory.id_vcomp,
    vcomp_cast_right _ _ (F.mapUnit A).hom (F.mapUnit A).inv _ _
      ((Category.id_comp _).trans (F.map_id A).symm) ((Category.id_comp _).trans (F.map_id A).symm),
    vcomp_rewitness (F.mapUnit A).hom (F.mapUnit A).inv _ _ (Category.id_comp _) (Category.id_comp _),
    (F.mapUnit A).hom_inv_id', cast_idSq_unit_eq_unitSq]

/-- **The node's step 3** (the composition constraint composed with the `η` of the composite of
transports): for companions `c` of `f : A ⟶ B` and `d` of `g : B ⟶ C`, `η^c` then `F_⊙ = η^t`, where
`η^c = l_{U_{F A}}⁻¹` then `(η^F_f ⊙ₘ U_{F f})` then `(1 ⊙ₘ η^F_g)` is the `η` of `(c.map F).comp (d.map F)`
(`Companion.compEta` of the transported structures, `η^F = F_U` then `F(η)`), and
`η^t = F_U` then `F(l_{U_A}⁻¹` then `(η_f ⊙ₘ U_f)` then `(1 ⊙ₘ η_g))` is the `η` of `(c.comp d).map F`
(`Companion.mapEta` of the composite structure), transported along `F (f ≫ g) = F f ≫ F g`.

PROOF (the node's step 3). By the interchange law, `(η^F_f ⊙ₘ U_{F f})` then `(1 ⊙ₘ η^F_g) = η^F_f ⊙ₘ
(U_{F f}` then `η^F_g)`. The naturality of `F_U` in vertical 1-morphisms (`mapUnit_naturality`) gives
`U_{F f}` then `F_U = F_U` then `F(U_f)`, so `U_{F f}` then `η^F_g = F_U` then `F(U_f` then `η_g)`
(`mapSq_vcomp'`); hence the row is `(F_U` then `F(η_f)) ⊙ₘ (F_U` then `F(U_f` then `η_g)) =
(F_U ⊙ₘ F_U)` then `(F(η_f) ⊙ₘ F(U_f` then `η_g))` (interchange). The naturality of `F_⊙` in squares
(`mapHcomp_naturality'` at the boundaries `(𝟙, F f, F(f ≫ g))`) gives `(F(η_f) ⊙ₘ F(U_f` then `η_g))`
then `F_⊙ = F_⊙` then `F(η_f ⊙ₘ (U_f` then `η_g))`, and `η_f ⊙ₘ (U_f` then `η_g) = (η_f ⊙ₘ U_f)` then
`(1 ⊙ₘ η_g)` by the interchange law in `D` (with `η_f` then `1 = η_f`). Finally `l_{U_{F A}}⁻¹` then
`(F_U ⊙ₘ F_U)` then `F_⊙ = F_U` then `F(l_{U_A}⁻¹)`: `F_U ⊙ₘ F_U = (1 ⊙ₘ F_U)` then `(F_U ⊙ₘ 1)`
(interchange), `l⁻¹` then `(1 ⊙ₘ F_U) = F_U` then `l_{F U_A}⁻¹` (naturality of `l` for the globular
square `F_U`, `leftUnitor_naturality_g`), and `(F_U ⊙ₘ 1)` then `F_⊙` then `F(l_{U_A}) = l_{F U_A}`
(`map_leftUnitor'`), i.e. `l_{F U_A}⁻¹` then `(F_U ⊙ₘ 1)` then `F_⊙ = F(l_{U_A}⁻¹)`. Assembling,
`η^c` then `F_⊙ = F_U` then `F(l_{U_A}⁻¹)` then `F((η_f ⊙ₘ U_f)` then `(1 ⊙ₘ η_g)) = F_U` then
`F(compEta c d) = η^t` (`mapSq_vcomp'`), the boundaries matched by the cast along `F.map_comp`.
The Lean proof is this pasting in the witnessed `vcomp` calculus: `hUB` (the unit block), `hβ` (the
right column), `he` (the interchange in `D`), `hR` (the cast on the right side), and the assembly. -/
theorem compEta_map_vcomp_mapHcomp {A B C : D₀} {f : A ⟶ B} {g : B ⟶ C} (c : Companion f)
    (d : Companion g) :
    vcomp ((c.map F).compEta (d.map F)) (F.mapHcomp c.hat d.hat).hom
        (Category.id_comp (𝟙 (F.obj A))) (Category.comp_id (F.map f ≫ F.map g)) =
      Sq.cast rfl (F.map_comp f g) ((c.comp d).mapEta F) := by
  -- (a) The unit block `l⁻¹ then (F_U ⊙ₘ F_U) then F_⊙ = F_U then F(l_{U_A}⁻¹)`.
  have hUB : vcomp (leftUnitor (DoubleCategoryStruct.unit (F.obj A))).inv
      (vcomp (hcompSq (F.mapUnit A).hom (F.mapUnit A).hom)
        (F.mapHcomp (DoubleCategoryStruct.unit A) (DoubleCategoryStruct.unit A)).hom
        (Category.id_comp _) (Category.id_comp _)) (Category.id_comp _) (Category.id_comp _) =
      vcomp (F.mapUnit A).hom (F.mapG (leftUnitor (DoubleCategoryStruct.unit A)).inv)
        (Category.id_comp _) (Category.id_comp _) := by
    show gcomp _ (gcomp _ _) = gcomp _ _
    have h1 : hcompSq (F.mapUnit A).hom (F.mapUnit A).hom =
        gcomp (hcompSq (idSq (DoubleCategoryStruct.unit (F.obj A))) (F.mapUnit A).hom)
          (hcompSq (F.mapUnit A).hom (idSq (F.mapHor (DoubleCategoryStruct.unit A)))) := by
      rw [← hcompSq_gcomp, id_gcomp, gcomp_id]
    have h2 : gcomp (leftUnitor (DoubleCategoryStruct.unit (F.obj A))).inv
        (hcompSq (idSq (DoubleCategoryStruct.unit (F.obj A))) (F.mapUnit A).hom) =
        gcomp (F.mapUnit A).hom (leftUnitor (F.mapHor (DoubleCategoryStruct.unit A))).inv := by
      have hn := leftUnitor_naturality_g (F.mapUnit A).hom
      rw [DoubleCategory.unitSq_id] at hn
      rw [(leftUnitor _).eq_gcomp_inv_of_gcomp_hom_eq hn, gcomp_assoc,
        (leftUnitor _).inv_gcomp_hom_gcomp]
    have h3 : gcomp (hcompSq (F.mapUnit A).hom (idSq (F.mapHor (DoubleCategoryStruct.unit A))))
        (F.mapHcomp (DoubleCategoryStruct.unit A) (DoubleCategoryStruct.unit A)).hom =
        gcomp (leftUnitor (F.mapHor (DoubleCategoryStruct.unit A))).hom
          (F.mapG (leftUnitor (DoubleCategoryStruct.unit A)).inv) := by
      have hL := F.map_leftUnitor' (DoubleCategoryStruct.unit A)
      rw [← gcomp_assoc] at hL
      exact (F.mapGlobularIso (leftUnitor (DoubleCategoryStruct.unit A))).eq_gcomp_inv_of_gcomp_hom_eq hL
    rw [h1, gcomp_assoc, h3, ← gcomp_assoc (leftUnitor _).inv, h2, gcomp_assoc,
      (leftUnitor _).inv_gcomp_hom_gcomp]
  -- (b) The right column: `U_{F f} then η^F_g = F_U then F(U_f then η_g)`.
  have hβ : vcomp (unitSq (F.map f)) (d.mapEta F) (Category.comp_id _) rfl =
      vcomp (F.mapUnit A).hom
        (F.mapSq (vcomp (unitSq f) d.η (Category.comp_id f) rfl) rfl (F.map_comp f g))
        (Category.id_comp _) (Category.id_comp _) := by
    unfold mapEta
    rw [← DoubleCategory.vcomp_assoc (unitSq (F.map f)) (F.mapUnit B).hom
        (F.mapSq d.η (F.map_id B) rfl) (Category.comp_id _) (Category.comp_id _)
        (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) rfl (Category.comp_id _) rfl,
      F.mapUnit_naturality f,
      DoubleCategory.vcomp_assoc (F.mapUnit A).hom (F.mapSq (unitSq f) rfl rfl)
        (F.mapSq d.η (F.map_id B) rfl) (Category.id_comp _) (Category.id_comp _)
        (Category.comp_id _) rfl (Category.comp_id _) rfl (Category.id_comp _) (Category.id_comp _),
      ← F.mapSq_vcomp' (unitSq f) d.η (Category.comp_id f) rfl rfl rfl (F.map_id B) rfl
        (Category.comp_id _) rfl rfl (F.map_comp f g)]
  -- (c) The interchange in `D`: `η_f ⊙ₘ (U_f then η_g) = (η_f ⊙ₘ U_f) then (1 ⊙ₘ η_g)`.
  have he : hcompSq c.η (vcomp (unitSq f) d.η (Category.comp_id f) rfl) =
      vcomp (hcompSq c.η (unitSq f)) (hcompSq (idSq c.hat) d.η) (Category.id_comp (𝟙 A)) rfl := by
    rw [← DoubleCategory.hcompSq_vcomp c.η (unitSq f) (idSq c.hat) d.η (Category.id_comp (𝟙 A))
      (Category.comp_id f) rfl, DoubleCategory.vcomp_id]
  -- (d) The right side: the cast moves into the boundary proofs of `F(compEta c d)`.
  have hR : Sq.cast rfl (F.map_comp f g) ((c.comp d).mapEta F) =
      vcomp (F.mapUnit A).hom (F.mapSq (c.compEta d) (F.map_id A) (F.map_comp f g))
        (Category.id_comp _) (Category.id_comp _) := by
    show Sq.cast rfl (F.map_comp f g) (vcomp (F.mapUnit A).hom
      (F.mapSq (c.compEta d) (F.map_id A) rfl) (Category.id_comp _) (Category.id_comp _)) = _
    rw [F.mapSq_eq_cast (c.compEta d) (F.map_id A) rfl, Sq.cast_vcomp,
      vcomp_cast_right (F.map_id A) rfl (F.mapUnit A).hom (F.mapSq (c.compEta d) rfl rfl) _ _
        ((Category.id_comp _).trans (F.map_id A)) ((Category.id_comp _).trans (F.map_comp f g)),
      F.mapSq_eq_cast (c.compEta d) (F.map_id A) (F.map_comp f g),
      vcomp_cast_right (F.map_id A) (F.map_comp f g) (F.mapUnit A).hom
        (F.mapSq (c.compEta d) rfl rfl) _ _
        ((Category.id_comp _).trans (F.map_id A)) ((Category.id_comp _).trans (F.map_comp f g))]
  -- (e) Assembly on the left side.
  rw [hR]
  unfold compEta
  dsimp only [Companion.map_η, Companion.map_hat]
  rw [← DoubleCategory.hcompSq_vcomp (c.mapEta F) (unitSq (F.map f)) (idSq (F.mapHor c.hat))
      (d.mapEta F) (Category.id_comp _) (Category.comp_id _) rfl,
    DoubleCategory.vcomp_id, hβ]
  unfold mapEta
  rw [DoubleCategory.hcompSq_vcomp (F.mapUnit A).hom (F.mapUnit A).hom
      (F.mapSq c.η (F.map_id A) rfl)
      (F.mapSq (vcomp (unitSq f) d.η (Category.comp_id f) rfl) rfl (F.map_comp f g))
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    DoubleCategory.vcomp_assoc (leftUnitor _).inv _ (F.mapHcomp c.hat d.hat).hom
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
      (Category.id_comp _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _),
    DoubleCategory.vcomp_assoc (hcompSq (F.mapUnit A).hom (F.mapUnit A).hom) _
      (F.mapHcomp c.hat d.hat).hom (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (Category.id_comp _)
      (Category.id_comp _),
    F.mapHcomp_naturality' c.η (vcomp (unitSq f) d.η (Category.comp_id f) rfl) (F.map_id A) rfl
      (F.map_comp f g),
    ← DoubleCategory.vcomp_assoc (hcompSq (F.mapUnit A).hom (F.mapUnit A).hom)
      (F.mapHcomp _ _).hom _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _),
    ← DoubleCategory.vcomp_assoc (leftUnitor _).inv _ _ (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _),
    hUB,
    DoubleCategory.vcomp_assoc (F.mapUnit A).hom _ _ (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _)]
  unfold DoubleFunctor.mapG
  rw [← F.mapSq_vcomp' (leftUnitor (DoubleCategoryStruct.unit A)).inv
      (hcompSq c.η (vcomp (unitSq f) d.η (Category.comp_id f) rfl)) (Category.id_comp _)
      (Category.id_comp _) (F.map_id A) (F.map_id A) (F.map_id A) (F.map_comp f g)
      (Category.id_comp _) (Category.id_comp _) (F.map_id A) (F.map_comp f g),
    he]

/-- **The composition constraint is a θ** (node `lem_theta_double_functor_constraints` (1); Shulman
suppresses it, lines 516-523): `F_⊙ : F f̂ ⊙ F ĝ → F(f̂ ⊙ ĝ)` is the canonical isomorphism from the
companion structure "composite of the transports" `(c.map F).comp (d.map F)` (Lemma 3.13 of Lemma
3.16, a companion of `F f ≫ F g`, transported along `F f ≫ F g = F (f ≫ g)`) to the structure
"transport of the composite" `(c.comp d).map F` (3.16 of 3.13). Proof: (3.9) is `η^c` then `F_⊙` then
`ε^t = η^t` then `ε^t` (`compEta_map_vcomp_mapHcomp`) `= U_{F(f ≫ g)}` ((C1) of `(c.comp d).map F`,
`Companion.map_vcomp_eq`), and `theta_unique` (`theta_cast_eq`). For `F = ⊗` this is the tensorator
clause of `lem_theta_tensorator`. -/
theorem theta_mapComp {A B C : D₀} {f : A ⟶ B} {g : B ⟶ C} (c : Companion f) (d : Companion g) :
    theta (((c.map F).comp (d.map F)).cast (F.map_comp f g).symm) ((c.comp d).map F) =
      F.mapHcomp c.hat d.hat := by
  apply theta_cast_eq
  show vcomp (vcomp ((c.map F).compEta (d.map F)) (F.mapHcomp c.hat d.hat).hom _ _)
      ((c.comp d).mapEps F) _ _ = unitSq (F.map (f ≫ g))
  rw [compEta_map_vcomp_mapHcomp]
  exact (vcomp_cast_left rfl (F.map_comp f g) _ _ _ _ (Category.id_comp _)
    (Category.comp_id _)).trans ((c.comp d).map_vcomp_eq F)

end Companion

end Cattrace.DoubleCategory
