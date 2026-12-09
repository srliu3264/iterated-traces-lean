import Cattrace.DoubleCategory.Functor
import Cattrace.DoubleCategory.Companion

/-!
# Double functors preserve companions and conjoints

DAG node `shulman_symmetric_3_16`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Lemma 3.16
(`thm:comp-func`, statement lines 963-967, proof lines 969-981): a functor `F : D → E` between double
categories carries a companion `f̂` of `f : A → B` to a companion `F(f̂)` of `F(f)`, with the defining
2-morphisms `F(ε_f)` then `F_U⁻¹ : F(f̂) → F(U_B) → U_{F B}` (over `(F f, 1)`) and `F_U` then
`F(η_f) : U_{F A} → F(U_A) → F(f̂)` (over `(1, F f)`); "the axioms (3.2) follow directly from those
for `f̂`". The companion structure so obtained is "the companion structure transported by `F`" of the
later nodes (`shulman_symmetric_3_17`, `3_18`, `3_19`, `lem_companion_transport_functorial`,
`lem_theta_double_functor_constraints`, `shulman_symmetric_4_6`, `4_9`). Conjoints are companions in
`D^{h·op}` (Definition 3.1, lines 598-602), so `F` carries conjoints to conjoints by the same squares
with the roles of the unitors exchanged (`Conjoint.map`).

The bicategorical analogue in Mathlib is `CategoryTheory.Pseudofunctor.mapAdjunction` (a
pseudofunctor preserves adjunctions); Mathlib has no double categories, so nothing is reused beyond
`CategoryTheory.Functor`.

## Conventions (those of `Cattrace.DoubleCategory.Basic`, `Functor`, `Companion`)

* `F.mapSq α hf hg` is the image of a square over the boundary named by the proofs `hf : F.map f = f'`,
  `hg : F.map g = g'`; the squares `F(ε_f)`, `F(η_f)` are taken over `(F f, 𝟙)` and `(𝟙, F f)` through
  `F.map_id`, so that `ε`, `η` have the boundaries `Companion (F.map f)` asks for without a cast.
* `F_U = F.mapUnit A : U_{F A} ≅ F(U_A)` and `F_⊙ = F.mapHcomp M N : F M ⊙ F N ≅ F(M ⊙ N)` are
  Shulman's directions (`Functor.lean`); `ε` uses `(F.mapUnit B).inv`, `η` uses `(F.mapUnit A).hom`.
* The two equations (C1), (C2) of the transported structure are the named theorems
  `Companion.map_vcomp_eq`, `Companion.map_hcomp_eq` (and `Conjoint.map_vcomp_eq`,
  `Conjoint.map_hcomp_eq`), which the definitions `Companion.map`, `Conjoint.map` refer to
  (`AGENTS.md` §5: a proof a definition needs is a named theorem of its own).

## Proof (the node's two steps)

* (C1): `η` then `ε = F_U` then `F(η_f)` then `F(ε_f)` then `F_U⁻¹ = F_U` then `F(η_f` then `ε_f)` then
  `F_U⁻¹` (`F₁` is a functor, `DoubleFunctor.mapSq_vcomp'`) `= F_U` then `F(U_f)` then `F_U⁻¹` ((C1) for
  `f̂`) `= U_{F f}` then `F_U` then `F_U⁻¹` (naturality of `F_U`, `DoubleFunctor.mapUnit_naturality`)
  `= U_{F f}`.
* (C2): `η ⊙ₘ ε = (F_U ⊙ₘ 1)` then `(F(η_f) ⊙ₘ F(ε_f))` then `(1 ⊙ₘ F_U⁻¹)` (interchange,
  `DoubleCategory.hcompSq_vcomp`, with `η = F_U` then `F(η_f)` then `1` and `ε = 1` then `F(ε_f)` then
  `F_U⁻¹`); `F(η_f) ⊙ₘ F(ε_f) = F_⊙` then `F(η_f ⊙ₘ ε_f)` then `F_⊙⁻¹` (naturality of `F_⊙`,
  `DoubleFunctor.mapHcomp_naturality`, at the boundaries `(𝟙, F f, 𝟙)`), and `η_f ⊙ₘ ε_f = l_f̂` then
  `r_f̂⁻¹` ((C2) for `f̂`); the unit axioms `DoubleFunctor.map_leftUnitor`, `map_rightUnitor` identify
  `(F_U ⊙ₘ 1)` then `F_⊙` then `F(l_f̂)` with `l_{F f̂}` and `(1 ⊙ₘ F_U)` then `F_⊙` then `F(r_f̂)` with
  `r_{F f̂}`, so that, after cancelling the inverse pairs, `η ⊙ₘ ε = l_{F f̂}` then `r_{F f̂}⁻¹`.
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

/-! ### A small calculus of globular squares

Private helpers in `gcomp` form over `Basic.lean`'s `gcomp_id`, `id_gcomp`, `gcomp_assoc`:
cancellation of an inverse pair inside a chain, moving a globular isomorphism across an equation,
and the inverse pairs obtained by whiskering a globular isomorphism with an identity square.
(G3's module of Lemma 3.8 states a public cancellation calculus in `vcomp` form, and `Functor.lean`
has `hcompSq_gcomp` and its unit forms; these four are the inverse-pair facts the proofs below need and
neither states.) -/

section GlobularCalculus

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀] {A B C : D₀}

/-- Cancelling an inverse pair at the head of a chain: `p` then (`q` then `y`) is `y` when `p` then
`q` is the identity. -/
private theorem gcomp_gcomp_of_eq_idSq {M N P : Hor A B} {p : Sq (𝟙 A) (𝟙 B) M N}
    {q : Sq (𝟙 A) (𝟙 B) N M} (h : gcomp p q = idSq M) (y : Sq (𝟙 A) (𝟙 B) M P) :
    gcomp p (gcomp q y) = y := by
  rw [← gcomp_assoc, h]
  exact DoubleCategory.id_vcomp y

/-- Moving a globular isomorphism to the other side: from `x` then `e = y` follows
`x = y` then `e⁻¹`. -/
private theorem eq_gcomp_inv_of_gcomp_hom_eq {M N P : Hor A B} (e : GlobularIso N P)
    {x : Sq (𝟙 A) (𝟙 B) M N} {y : Sq (𝟙 A) (𝟙 B) M P} (h : gcomp x e.hom = y) :
    x = gcomp y e.inv := by
  rw [← h, gcomp_assoc, e.hom_inv_id]
  exact (DoubleCategory.vcomp_id x).symm

/-- `(1_M ⊙ₘ e⁻¹)` then `(1_M ⊙ₘ e)` is the identity, by interchange. -/
private theorem gcomp_idSq_hcompSq_inv_hom {M : Hor A B} {N N' : Hor B C} (e : GlobularIso N N') :
    gcomp (hcompSq (idSq M) e.inv) (hcompSq (idSq M) e.hom) = idSq (hcomp M N') := by
  rw [gcomp, ← DoubleCategory.hcompSq_vcomp (idSq M) e.inv (idSq M) e.hom (Category.id_comp _)
    (Category.id_comp _) (Category.id_comp _), DoubleCategory.id_vcomp]
  exact (congrArg (hcompSq (idSq M)) e.inv_hom_id).trans (DoubleCategory.hcompSq_id M N')

/-- `(e⁻¹ ⊙ₘ 1_N)` then `(e ⊙ₘ 1_N)` is the identity, by interchange. -/
private theorem gcomp_hcompSq_idSq_inv_hom {M M' : Hor A B} {N : Hor B C} (e : GlobularIso M M') :
    gcomp (hcompSq e.inv (idSq N)) (hcompSq e.hom (idSq N)) = idSq (hcomp M' N) := by
  rw [gcomp, ← DoubleCategory.hcompSq_vcomp e.inv (idSq N) e.hom (idSq N) (Category.id_comp _)
    (Category.id_comp _) (Category.id_comp _), DoubleCategory.id_vcomp]
  exact (congrArg (fun x => hcompSq x (idSq N)) e.inv_hom_id).trans
    (DoubleCategory.hcompSq_id M' N)

end GlobularCalculus

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]

namespace Companion

variable (F : DoubleFunctor D₀ E₀) {A B : D₀} {f : A ⟶ B} (c : Companion f)

/-- The square `ε` of the transported companion: `F(ε_f)` then `F_U⁻¹ : F(f̂) → F(U_B) → U_{F B}`,
over `(F f, 𝟙 (F B))` (Shulman, proof of Lemma 3.16, the first diagram, lines 970-975). -/
def mapEps : Sq (F.map f) (𝟙 (F.obj B)) (F.mapHor c.hat) (unit (F.obj B)) :=
  vcomp (F.mapSq c.ε rfl (F.map_id B)) (F.mapUnit B).inv (Category.comp_id _) (Category.id_comp _)

/-- The square `η` of the transported companion: `F_U` then `F(η_f) : U_{F A} → F(U_A) → F(f̂)`,
over `(𝟙 (F A), F f)` (Shulman, proof of Lemma 3.16, the second diagram, lines 976-980). -/
def mapEta : Sq (𝟙 (F.obj A)) (F.map f) (unit (F.obj A)) (F.mapHor c.hat) :=
  vcomp (F.mapUnit A).hom (F.mapSq c.η (F.map_id A) rfl) (Category.id_comp _) (Category.id_comp _)

/-- (C1) for the transported structure (Shulman, Lemma 3.16, "the axioms (3.2) follow directly from
those for `f̂`"): `η` then `ε` is `U_{F f}`, over the boundary `(F f, F f)` given by the unit laws of
`E₀`. Proof: `F_U` then `F(η_f)` then `F(ε_f)` then `F_U⁻¹ = F_U` then `F(η_f` then `ε_f)` then `F_U⁻¹`
(`F₁` is a functor) `= F_U` then `F(U_f)` then `F_U⁻¹` ((C1) for `f̂`) `= U_{F f}` then `F_U` then
`F_U⁻¹` (naturality of `F_U`) `= U_{F f}`. -/
theorem map_vcomp_eq :
    vcomp (c.mapEta F) (c.mapEps F) (Category.id_comp (F.map f)) (Category.comp_id (F.map f)) =
      unitSq (F.map f) := by
  unfold mapEta mapEps
  -- F_U then (F η then (F ε then F_U⁻¹))
  rw [DoubleCategory.vcomp_assoc _ _ _ _ _ (Category.id_comp (F.map f))
    (Category.comp_id (F.map f)) _ _ (Category.id_comp (F.map f)) (Category.id_comp (F.map f))]
  -- F_U then ((F η then F ε) then F_U⁻¹)
  rw [← DoubleCategory.vcomp_assoc (F.mapSq c.η (F.map_id A) rfl) (F.mapSq c.ε rfl (F.map_id B))
    (F.mapUnit B).inv (Category.id_comp (F.map f)) (Category.comp_id (F.map f))
    (Category.comp_id (F.map f)) (Category.id_comp (𝟙 _)) (Category.comp_id (F.map f))
    (Category.comp_id (F.map f)) (Category.id_comp (F.map f)) (Category.comp_id (F.map f))]
  -- F η then F ε = F (η then ε) = F (U_f)
  rw [← F.mapSq_vcomp' c.η c.ε (Category.id_comp f) (Category.comp_id f) (F.map_id A) rfl rfl
    (F.map_id B) (Category.id_comp (F.map f)) (Category.comp_id (F.map f)) rfl rfl, c.vcomp_eq]
  -- (F_U then F (U_f)) then F_U⁻¹ = (U_{F f} then F_U) then F_U⁻¹
  rw [← DoubleCategory.vcomp_assoc (F.mapUnit A).hom (F.mapSq (unitSq f) rfl rfl) (F.mapUnit B).inv
    (Category.id_comp (F.map f)) (Category.id_comp (F.map f)) (Category.comp_id (F.map f))
    (Category.comp_id (F.map f)) (Category.comp_id (F.map f)) (Category.comp_id (F.map f))
    (Category.id_comp (F.map f)) (Category.id_comp (F.map f)), ← F.mapUnit_naturality f]
  -- U_{F f} then (F_U then F_U⁻¹) = U_{F f}
  rw [DoubleCategory.vcomp_assoc (unitSq (F.map f)) (F.mapUnit B).hom (F.mapUnit B).inv
    (Category.comp_id (F.map f)) (Category.comp_id (F.map f)) (Category.id_comp (𝟙 _))
    (Category.id_comp (𝟙 _)) (Category.comp_id (F.map f)) (Category.comp_id (F.map f))
    (Category.comp_id (F.map f)) (Category.comp_id (F.map f))]
  exact (congrArg (fun x => vcomp (unitSq (F.map f)) x (Category.comp_id _) (Category.comp_id _))
    (F.mapUnit B).hom_inv_id).trans (DoubleCategory.vcomp_id _)

/-- (C2) for the transported structure (Shulman, Lemma 3.16): `η ⊙ₘ ε = l_{F f̂}` then `r_{F f̂}⁻¹`
as globular squares `U_{F A} ⊙ F f̂ → F f̂ ⊙ U_{F B}`. Proof: by interchange `η ⊙ₘ ε = (F_U ⊙ₘ 1)`
then `(F(η_f) ⊙ₘ F(ε_f))` then `(1 ⊙ₘ F_U⁻¹)`; by the naturality of `F_⊙`, `F(η_f) ⊙ₘ F(ε_f) = F_⊙`
then `F(η_f ⊙ₘ ε_f)` then `F_⊙⁻¹ = F_⊙` then `F(l_f̂)` then `F(r_f̂⁻¹)` then `F_⊙⁻¹` ((C2) for `f̂`); the
unit axioms of `F` give `(F_U ⊙ₘ 1)` then `F_⊙` then `F(l_f̂) = l_{F f̂}` and `(1 ⊙ₘ F_U)` then `F_⊙`
then `F(r_f̂) = r_{F f̂}`, whence `F(r_f̂⁻¹)` then `F_⊙⁻¹` then `(1 ⊙ₘ F_U⁻¹) = r_{F f̂}⁻¹`. -/
theorem map_hcomp_eq :
    hcompSq (c.mapEta F) (c.mapEps F) =
      gcomp (leftUnitor (F.mapHor c.hat)).hom (rightUnitor (F.mapHor c.hat)).inv := by
  -- the three layers: η = (F_U then F η) then 1, ε = (1 then F ε) then F_U⁻¹
  have hη : c.mapEta F =
      vcomp (vcomp (F.mapUnit A).hom (F.mapSq c.η (F.map_id A) rfl) (Category.id_comp (𝟙 _))
        (Category.id_comp (F.map f))) (idSq (F.mapHor c.hat)) (Category.comp_id (𝟙 _))
        (Category.comp_id (F.map f)) :=
    (DoubleCategory.vcomp_id _).symm
  have hε : c.mapEps F =
      vcomp (vcomp (idSq (F.mapHor c.hat)) (F.mapSq c.ε rfl (F.map_id B))
        (Category.id_comp (F.map f)) (Category.id_comp (𝟙 _))) (F.mapUnit B).inv
        (Category.comp_id (F.map f)) (Category.id_comp (𝟙 _)) := by
    unfold mapEps
    rw [DoubleCategory.id_vcomp]
  -- F η ⊙ₘ F ε = F_⊙ then (F l then F r⁻¹) then F_⊙⁻¹, by the naturality of F_⊙ and (C2) for f̂
  have hmid : hcompSq (F.mapSq c.η (F.map_id A) rfl) (F.mapSq c.ε rfl (F.map_id B)) =
      gcomp (gcomp (F.mapHcomp (unit A) c.hat).hom
        (gcomp (F.mapSq (leftUnitor c.hat).hom (F.map_id A) (F.map_id B))
          (F.mapSq (rightUnitor c.hat).inv (F.map_id A) (F.map_id B))))
        (F.mapHcomp c.hat (unit B)).inv := by
    apply eq_gcomp_inv_of_gcomp_hom_eq
    -- F(η ⊙ₘ ε) = F(l then r⁻¹) = F l then F r⁻¹
    have h2 : F.mapSq (hcompSq c.η c.ε) (F.map_id A) (F.map_id B) =
        gcomp (F.mapSq (leftUnitor c.hat).hom (F.map_id A) (F.map_id B))
          (F.mapSq (rightUnitor c.hat).inv (F.map_id A) (F.map_id B)) := by
      rw [c.hcomp_eq]
      exact F.mapSq_vcomp' (leftUnitor c.hat).hom (rightUnitor c.hat).inv (Category.id_comp (𝟙 A))
        (Category.id_comp (𝟙 B)) (F.map_id A) (F.map_id B) (F.map_id A) (F.map_id B)
        (Category.id_comp (𝟙 _)) (Category.id_comp (𝟙 _)) (F.map_id A) (F.map_id B)
    rw [← h2]
    exact F.mapHcomp_naturality' c.η c.ε (F.map_id A) rfl (F.map_id B)
  have hFr : gcomp (F.mapSq (rightUnitor c.hat).inv (F.map_id A) (F.map_id B))
      (F.mapSq (rightUnitor c.hat).hom (F.map_id A) (F.map_id B)) = idSq (F.mapHor c.hat) :=
    (F.mapGlobularIso (rightUnitor c.hat)).inv_hom_id
  rw [hη, hε, DoubleCategory.hcompSq_vcomp, DoubleCategory.hcompSq_vcomp, hmid]
  -- move r_{F f̂}⁻¹ to the left: η ⊙ₘ ε then r_{F f̂} = l_{F f̂}, both unitors expanded by F's unit axioms
  apply eq_gcomp_inv_of_gcomp_hom_eq
  rw [← F.map_rightUnitor c.hat, ← F.map_leftUnitor c.hat]
  simp only [gcomp_assoc]
  rw [gcomp_gcomp_of_eq_idSq (gcomp_idSq_hcompSq_inv_hom (F.mapUnit B)),
    gcomp_gcomp_of_eq_idSq (F.mapHcomp c.hat (unit B)).inv_hom_id, hFr, gcomp_id]

/-- **Shulman, Lemma 3.16** (`thm:comp-func`, lines 963-982): a double functor `F : D → E` carries a
companion `(f̂, ε_f, η_f)` of `f : A ⟶ B` to the companion `(F f̂, F(ε_f)` then `F_U⁻¹, F_U` then
`F(η_f))` of `F f` — the companion structure transported by `F`. The two equations are
`Companion.map_vcomp_eq` and `Companion.map_hcomp_eq`. -/
def map : Companion (F.map f) where
  hat := F.mapHor c.hat
  ε := c.mapEps F
  η := c.mapEta F
  vcomp_eq := c.map_vcomp_eq F
  hcomp_eq := c.map_hcomp_eq F

@[simp] theorem map_hat : (c.map F).hat = F.mapHor c.hat := rfl
@[simp] theorem map_ε : (c.map F).ε = c.mapEps F := rfl
@[simp] theorem map_η : (c.map F).η = c.mapEta F := rfl

end Companion

namespace Conjoint

variable (F : DoubleFunctor D₀ E₀) {A B : D₀} {f : A ⟶ B} (c : Conjoint f)

/-- The square `ε'` of the transported conjoint: `F(ε'_f)` then `F_U⁻¹ : F(f̌) → F(U_B) → U_{F B}`,
over `(𝟙 (F B), F f)` (Lemma 3.16 in `D^{h·op}`). -/
def mapEps : Sq (𝟙 (F.obj B)) (F.map f) (F.mapHor c.check) (unit (F.obj B)) :=
  vcomp (F.mapSq c.ε' (F.map_id B) rfl) (F.mapUnit B).inv (Category.id_comp _) (Category.comp_id _)

/-- The square `η'` of the transported conjoint: `F_U` then `F(η'_f) : U_{F A} → F(U_A) → F(f̌)`,
over `(F f, 𝟙 (F A))` (Lemma 3.16 in `D^{h·op}`). -/
def mapEta : Sq (F.map f) (𝟙 (F.obj A)) (unit (F.obj A)) (F.mapHor c.check) :=
  vcomp (F.mapUnit A).hom (F.mapSq c.η' rfl (F.map_id A)) (Category.id_comp _) (Category.id_comp _)

/-- (C1') for the transported conjoint: `η'` then `ε'` is `U_{F f}`. The proof of
`Companion.map_vcomp_eq` with the sides exchanged. -/
theorem map_vcomp_eq :
    vcomp (c.mapEta F) (c.mapEps F) (Category.comp_id (F.map f)) (Category.id_comp (F.map f)) =
      unitSq (F.map f) := by
  unfold mapEta mapEps
  rw [DoubleCategory.vcomp_assoc _ _ _ _ _ (Category.comp_id (F.map f))
    (Category.id_comp (F.map f)) _ _ (Category.id_comp (F.map f)) (Category.id_comp (F.map f))]
  rw [← DoubleCategory.vcomp_assoc (F.mapSq c.η' rfl (F.map_id A)) (F.mapSq c.ε' (F.map_id B) rfl)
    (F.mapUnit B).inv (Category.comp_id (F.map f)) (Category.id_comp (F.map f))
    (Category.id_comp (𝟙 _)) (Category.comp_id (F.map f)) (Category.comp_id (F.map f))
    (Category.comp_id (F.map f)) (Category.comp_id (F.map f)) (Category.id_comp (F.map f))]
  rw [← F.mapSq_vcomp' c.η' c.ε' (Category.comp_id f) (Category.id_comp f) rfl (F.map_id A)
    (F.map_id B) rfl (Category.comp_id (F.map f)) (Category.id_comp (F.map f)) rfl rfl, c.vcomp_eq]
  rw [← DoubleCategory.vcomp_assoc (F.mapUnit A).hom (F.mapSq (unitSq f) rfl rfl) (F.mapUnit B).inv
    (Category.id_comp (F.map f)) (Category.id_comp (F.map f)) (Category.comp_id (F.map f))
    (Category.comp_id (F.map f)) (Category.comp_id (F.map f)) (Category.comp_id (F.map f))
    (Category.id_comp (F.map f)) (Category.id_comp (F.map f)), ← F.mapUnit_naturality f]
  rw [DoubleCategory.vcomp_assoc (unitSq (F.map f)) (F.mapUnit B).hom (F.mapUnit B).inv
    (Category.comp_id (F.map f)) (Category.comp_id (F.map f)) (Category.id_comp (𝟙 _))
    (Category.id_comp (𝟙 _)) (Category.comp_id (F.map f)) (Category.comp_id (F.map f))
    (Category.comp_id (F.map f)) (Category.comp_id (F.map f))]
  exact (congrArg (fun x => vcomp (unitSq (F.map f)) x (Category.comp_id _) (Category.comp_id _))
    (F.mapUnit B).hom_inv_id).trans (DoubleCategory.vcomp_id _)

/-- (C2') for the transported conjoint: `ε' ⊙ₘ η' = r_{F f̌}` then `l_{F f̌}⁻¹` as globular squares
`F f̌ ⊙ U_{F A} → U_{F B} ⊙ F f̌`. The proof of `Companion.map_hcomp_eq` with `l` and `r` exchanged:
`ε' ⊙ₘ η' = (1 ⊙ₘ F_U)` then `(F(ε'_f) ⊙ₘ F(η'_f))` then `(F_U⁻¹ ⊙ₘ 1)`, the middle factor is `F_⊙`
then `F(r_f̌)` then `F(l_f̌⁻¹)` then `F_⊙⁻¹`, and the unit axioms of `F` finish. -/
theorem map_hcomp_eq :
    hcompSq (c.mapEps F) (c.mapEta F) =
      gcomp (rightUnitor (F.mapHor c.check)).hom (leftUnitor (F.mapHor c.check)).inv := by
  -- the three layers: ε' = (1 then F ε') then F_U⁻¹, η' = (F_U then F η') then 1
  have hε : c.mapEps F =
      vcomp (vcomp (idSq (F.mapHor c.check)) (F.mapSq c.ε' (F.map_id B) rfl)
        (Category.id_comp (𝟙 _)) (Category.id_comp (F.map f))) (F.mapUnit B).inv
        (Category.id_comp (𝟙 _)) (Category.comp_id (F.map f)) := by
    unfold mapEps
    rw [DoubleCategory.id_vcomp]
  have hη : c.mapEta F =
      vcomp (vcomp (F.mapUnit A).hom (F.mapSq c.η' rfl (F.map_id A)) (Category.id_comp (F.map f))
        (Category.id_comp (𝟙 _))) (idSq (F.mapHor c.check)) (Category.comp_id (F.map f))
        (Category.comp_id (𝟙 _)) :=
    (DoubleCategory.vcomp_id _).symm
  -- F ε' ⊙ₘ F η' = F_⊙ then (F r then F l⁻¹) then F_⊙⁻¹
  have hmid : hcompSq (F.mapSq c.ε' (F.map_id B) rfl) (F.mapSq c.η' rfl (F.map_id A)) =
      gcomp (gcomp (F.mapHcomp c.check (unit A)).hom
        (gcomp (F.mapSq (rightUnitor c.check).hom (F.map_id B) (F.map_id A))
          (F.mapSq (leftUnitor c.check).inv (F.map_id B) (F.map_id A))))
        (F.mapHcomp (unit B) c.check).inv := by
    apply eq_gcomp_inv_of_gcomp_hom_eq
    -- F(ε' ⊙ₘ η') = F(r then l⁻¹) = F r then F l⁻¹
    have h2 : F.mapSq (hcompSq c.ε' c.η') (F.map_id B) (F.map_id A) =
        gcomp (F.mapSq (rightUnitor c.check).hom (F.map_id B) (F.map_id A))
          (F.mapSq (leftUnitor c.check).inv (F.map_id B) (F.map_id A)) := by
      rw [c.hcomp_eq]
      exact F.mapSq_vcomp' (rightUnitor c.check).hom (leftUnitor c.check).inv
        (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 A)) (F.map_id B) (F.map_id A) (F.map_id B)
        (F.map_id A) (Category.id_comp (𝟙 _)) (Category.id_comp (𝟙 _)) (F.map_id B) (F.map_id A)
    rw [← h2]
    exact F.mapHcomp_naturality' c.ε' c.η' (F.map_id B) rfl (F.map_id A)
  have hFl : gcomp (F.mapSq (leftUnitor c.check).inv (F.map_id B) (F.map_id A))
      (F.mapSq (leftUnitor c.check).hom (F.map_id B) (F.map_id A)) = idSq (F.mapHor c.check) :=
    (F.mapGlobularIso (leftUnitor c.check)).inv_hom_id
  rw [hε, hη, DoubleCategory.hcompSq_vcomp, DoubleCategory.hcompSq_vcomp, hmid]
  apply eq_gcomp_inv_of_gcomp_hom_eq
  rw [← F.map_leftUnitor c.check, ← F.map_rightUnitor c.check]
  simp only [gcomp_assoc]
  rw [gcomp_gcomp_of_eq_idSq (gcomp_hcompSq_idSq_inv_hom (F.mapUnit B)),
    gcomp_gcomp_of_eq_idSq (F.mapHcomp (unit B) c.check).inv_hom_id, hFl, gcomp_id]

/-- **Shulman, Lemma 3.16** for conjoints (Definition 3.1, lines 598-602: a conjoint is a companion
in `D^{h·op}`, and a double functor `D → E` is one `D^{h·op} → E^{h·op}`): `F` carries a conjoint
`(f̌, ε'_f, η'_f)` of `f` to the conjoint `(F f̌, F(ε'_f)` then `F_U⁻¹, F_U` then `F(η'_f))` of `F f`.
The two equations are `Conjoint.map_vcomp_eq` and `Conjoint.map_hcomp_eq`. -/
def map : Conjoint (F.map f) where
  check := F.mapHor c.check
  ε' := c.mapEps F
  η' := c.mapEta F
  vcomp_eq := c.map_vcomp_eq F
  hcomp_eq := c.map_hcomp_eq F

@[simp] theorem map_check : (c.map F).check = F.mapHor c.check := rfl
@[simp] theorem map_ε' : (c.map F).ε' = c.mapEps F := rfl
@[simp] theorem map_η' : (c.map F).η' = c.mapEta F := rfl

end Conjoint

end Cattrace.DoubleCategory
