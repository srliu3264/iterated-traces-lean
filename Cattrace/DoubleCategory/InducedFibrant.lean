import Cattrace.DoubleCategory.Induced
import Cattrace.DoubleCategory.Fibrant

/-!
# Fibrancy transfers along the induced double category

DAG node `lem_double_category_induced_fibrant`. Let `D` be a fibrant double category on `D₀` with
chosen companions and conjoints (Shulman, *Constructing symmetric monoidal bicategories*,
`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`, Definition 3.4,
lines 618-621, in the chosen form of `Cattrace.DoubleCategory.Fibrant`, node
`def_fibrant_double_category`) and `G : E₀ ⥤ D₀` a functor. The induced double category `G*D` on `E₀`
(`Cattrace.DoubleCategory.induced`, node `def_double_category_induced`) is fibrant: the companion of
a vertical 1-morphism `f : A ⟶ B` of `E₀` is the chosen companion `(Ĝf, ε, η)` of `G f` in `D`, its
1-cell `Ĝf : G A ⇸ G B` read as a 1-cell `A ⇸ B` of `G*D` and its two squares, over `(G f, 𝟙 (G B))`
and `(𝟙 (G A), G f)` in `D`, moved to the boundaries `(G f, G (𝟙 B))` and `(G (𝟙 A), G f)` of `G*D`'s
companion squares along `G.map_id` (`Sq.transport`, the cast-free boundary move of `Induced.lean`);
likewise its conjoint. The transfer along a re-indexing functor is in no source (by agent): Shulman's
`Mod` has rings as objects and needs none.

## The equations

(C1) in `G*D` is the vertical composite of `η` and `ε` with `G*D`'s boundary witnesses
`G (𝟙 A) ≫ G f = G f`, `G f ≫ G (𝟙 B) = G f`; after the two transports are absorbed
(`vcomp_transport_transport`, `Sq.transport_rfl`) it is `D`'s composite of `η` and `ε` over `(G f, G f)`,
which is `U_{G f} = U_f` by (C1) in `D`: `Companion.induced_vcomp_eq`. (C2) in `G*D` compares
`η ⊙ₘ ε` with `l` then `r⁻¹` where `G*D`'s unitors are `D`'s transported along `G.map_id`
(`GlobularIso.induced`); both sides are transports of the two sides of (C2) in `D` (`hcompSq_transport`,
`gcomp_transport`): `Companion.induced_hcomp_eq`. The conjoint equations (C1'), (C2') are the same with
`ε'`, `η'` in place of `ε`, `η`: `Conjoint.induced_vcomp_eq`, `Conjoint.induced_hcomp_eq`. The boundary
witnesses are proofs and never matter; nothing is cast, and `G (𝟙 A) ≡ 𝟙 (G A)` is not needed
definitionally (the same discipline as `Induced.lean`; `Companion.cast` is not used, since it moves the
vertical 1-morphism, not the boundary of a square).

## What is defined

* `Companion.inducedEps`, `Companion.inducedEta`: the two transported squares, typed as squares of `G*D`.
* `Companion.induced c : Companion f` in `G*D` for `c : Companion (G.map f)` in `D`, with the rfl API
  `induced_hat`, `induced_ε`, `induced_η`.
* `Conjoint.inducedEps`, `Conjoint.inducedEta`, `Conjoint.induced c : Conjoint f` in `G*D` for
  `c : Conjoint (G.map f)`, with `induced_check`, `induced_ε'`, `induced_η'`.
* `Fibrant.induced G : Fibrant E₀` over `induced G`, when `D₀` is fibrant: the chosen companion and
  conjoint of `f` are `Companion.induced` and `Conjoint.induced` of the chosen ones of `G.map f`
  (`Fibrant.companion_induced`, `conjoint_induced`, and `hat_induced`, `check_induced`, `hatEps_induced`,
  … by `rfl`, after `Cattrace.DoubleCategory.ProdCompanion`'s `Fibrant.prod`). A `def`, not an instance,
  like `induced G` itself: a concrete carrier makes it its instance.

**Use.** `Mod_alg(k)` on `AlgCat k` (node `def_mod_alg_double_category`, `Cattrace.Bimod.modAlgDoubleCategory
:= induced inverse` from `Mod(ModuleCat k)` on `Mon (ModuleCat k)`) is fibrant by
`Fibrant.induced inverse` from G3's instance `Cattrace.Bimod.modDoubleCategoryFibrant : Fibrant (Mon C)`
(`Cattrace.Bicategory.Bimod.ModFibrant`, node `lem_mod_double_category_fibrant`): the companion of a
`k`-algebra homomorphism `f : A → B` is the base-change bimodule `_A B_B` (`baseChangeLeft (inverse.map f).hom`)
and its conjoint `_B B_A`, as in Shulman's Examples 3.6 for rings. That instance is one line in the
module of `def_mod_alg_double_category`, which this module does not import.

## Conventions

Those of `Cattrace.DoubleCategory.Basic` and `Induced`: `induced G` is semireducible and not an instance,
so every statement about `G*D` either names its operations as projections (`(induced G).vcomp`,
`(induced G).hcompSq`, `(induced G).leftUnitor`) or is stated under `letI := induced G`, and the `@`-form
`@Companion E₀ _ (induced G) A B f` names the instance in a type. Universes as in `Induced.lean`.
-/

universe w₁ v₁' v₁ u₁ v₂ u₂

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] (G : E₀ ⥤ D₀)

variable {A B : E₀} {f : A ⟶ B}

/-! ### Companions -/

namespace Companion

section Induced

variable (c : Companion (G.map f))

/-- The square `ε` of the induced companion: `c.ε : Ĝf → U_{G B}` over `(G f, 𝟙 (G B))` in `D`, moved to
the boundary `(G f, G (𝟙 B))` along `G.map_id`, which is the type of `G*D`'s square over `(f, 𝟙 B)`. -/
def inducedEps : (DoubleCategory.induced G).Sq f (𝟙 B) c.hat ((DoubleCategory.induced G).unit B) :=
  c.ε.transport rfl (G.map_id B).symm

/-- The square `η` of the induced companion: `c.η : U_{G A} → Ĝf` over `(𝟙 (G A), G f)` in `D`, moved to
the boundary `(G (𝟙 A), G f)` along `G.map_id`, which is the type of `G*D`'s square over `(𝟙 A, f)`. -/
def inducedEta : (DoubleCategory.induced G).Sq (𝟙 A) f ((DoubleCategory.induced G).unit A) c.hat :=
  c.η.transport (G.map_id A).symm rfl

theorem inducedEps_def : inducedEps G c = c.ε.transport rfl (G.map_id B).symm := rfl

theorem inducedEta_def : inducedEta G c = c.η.transport (G.map_id A).symm rfl := rfl

/-- (C1) in `G*D` (node step 2): `η` then `ε`, over `G*D`'s boundary witnesses `G (𝟙 A) ≫ G f = G f` and
`G f ≫ G (𝟙 B) = G f`, is `U_f = U_{G f}`. The two transports are absorbed into the composite
(`vcomp_transport_transport`, `Sq.transport_rfl`), which is then `D`'s composite over `(G f, G f)`, and
(C1) for `c` finishes; the witnesses are proofs and never matter. -/
theorem induced_vcomp_eq :
    (DoubleCategory.induced G).vcomp (inducedEta G c) (inducedEps G c) (Category.id_comp f)
        (Category.comp_id f) =
      (DoubleCategory.induced G).unitSq f :=
  (vcomp_transport_transport (D₀ := D₀) c.η c.ε (G.map_id A).symm rfl rfl (G.map_id B).symm _ _
      (Category.id_comp _) (Category.comp_id _) rfl rfl).trans
    ((Sq.transport_rfl _).trans c.vcomp_eq)

/-- (C2) in `G*D` (node step 2): `η ⊙ₘ ε = l_{Ĝf}` then `r_{Ĝf}⁻¹` as globular squares of `G*D`, whose
unitors are `D`'s transported along `G.map_id` (`GlobularIso.induced`). The left side is the transport of
`η ⊙ₘ ε` (`hcompSq_transport`), the right side the transport of `l` then `r⁻¹` (`gcomp_transport`), and
(C2) for `c` identifies the two squares being transported. -/
theorem induced_hcomp_eq :
    letI := DoubleCategory.induced G
    hcompSq (inducedEta G c) (inducedEps G c) =
      gcomp ((DoubleCategory.induced G).leftUnitor c.hat).hom
        ((DoubleCategory.induced G).rightUnitor c.hat).inv :=
  (hcompSq_transport (D₀ := D₀) c.η c.ε (G.map_id A).symm rfl (G.map_id B).symm).trans
    ((congrArg (fun x => Sq.transport x (G.map_id A).symm (G.map_id B).symm) c.hcomp_eq).trans
      (gcomp_transport (D₀ := D₀) (DoubleCategory.leftUnitor c.hat).hom
        (DoubleCategory.rightUnitor c.hat).inv (G.map_id A).symm (G.map_id B).symm _ _).symm)

/-- **The induced companion** (node steps 1-2): a companion `c = (Ĝf, ε, η)` of `G f` in `D` is a
companion of `f` in `G*D`, with the same 1-cell `Ĝf : G A ⇸ G B` read as `A ⇸ B` and the squares `ε`, `η`
moved to `G*D`'s boundaries along `G.map_id` (`inducedEps`, `inducedEta`); (C1) is `induced_vcomp_eq`,
(C2) is `induced_hcomp_eq`. Nothing is cast. -/
def induced : @Companion E₀ _ (DoubleCategory.induced G) A B f :=
  letI := DoubleCategory.induced G
  { hat := c.hat
    ε := inducedEps G c
    η := inducedEta G c
    vcomp_eq := induced_vcomp_eq G c
    hcomp_eq := induced_hcomp_eq G c }

@[simp] theorem induced_hat :
    @Companion.hat E₀ _ (DoubleCategory.induced G) A B f (induced G c) = c.hat := rfl

@[simp] theorem induced_ε :
    @Companion.ε E₀ _ (DoubleCategory.induced G) A B f (induced G c) = inducedEps G c := rfl

@[simp] theorem induced_η :
    @Companion.η E₀ _ (DoubleCategory.induced G) A B f (induced G c) = inducedEta G c := rfl

end Induced

end Companion

/-! ### Conjoints -/

namespace Conjoint

section Induced

variable (c : Conjoint (G.map f))

/-- The square `ε'` of the induced conjoint: `c.ε' : Ǧf → U_{G B}` over `(𝟙 (G B), G f)` in `D`, moved to
the boundary `(G (𝟙 B), G f)` along `G.map_id`, the type of `G*D`'s square over `(𝟙 B, f)`. -/
def inducedEps : (DoubleCategory.induced G).Sq (𝟙 B) f c.check ((DoubleCategory.induced G).unit B) :=
  c.ε'.transport (G.map_id B).symm rfl

/-- The square `η'` of the induced conjoint: `c.η' : U_{G A} → Ǧf` over `(G f, 𝟙 (G A))` in `D`, moved to
the boundary `(G f, G (𝟙 A))` along `G.map_id`, the type of `G*D`'s square over `(f, 𝟙 A)`. -/
def inducedEta : (DoubleCategory.induced G).Sq f (𝟙 A) ((DoubleCategory.induced G).unit A) c.check :=
  c.η'.transport rfl (G.map_id A).symm

theorem inducedEps_def : inducedEps G c = c.ε'.transport (G.map_id B).symm rfl := rfl

theorem inducedEta_def : inducedEta G c = c.η'.transport rfl (G.map_id A).symm := rfl

/-- (C1') in `G*D` (node step 3): `η'` then `ε'` over `G*D`'s witnesses `G f ≫ G (𝟙 B) = G f`,
`G (𝟙 A) ≫ G f = G f` is `U_f = U_{G f}`; the transports are absorbed (`vcomp_transport_transport`,
`Sq.transport_rfl`) and (C1') for `c` finishes. -/
theorem induced_vcomp_eq :
    (DoubleCategory.induced G).vcomp (inducedEta G c) (inducedEps G c) (Category.comp_id f)
        (Category.id_comp f) =
      (DoubleCategory.induced G).unitSq f :=
  (vcomp_transport_transport (D₀ := D₀) c.η' c.ε' rfl (G.map_id A).symm (G.map_id B).symm rfl _ _
      (Category.comp_id _) (Category.id_comp _) rfl rfl).trans
    ((Sq.transport_rfl _).trans c.vcomp_eq)

/-- (C2') in `G*D` (node step 3): `ε' ⊙ₘ η' = r_{Ǧf}` then `l_{Ǧf}⁻¹` as globular squares of `G*D`; both
sides are transports along `G.map_id` of the two sides of (C2') in `D` (`hcompSq_transport`,
`gcomp_transport`). -/
theorem induced_hcomp_eq :
    letI := DoubleCategory.induced G
    hcompSq (inducedEps G c) (inducedEta G c) =
      gcomp ((DoubleCategory.induced G).rightUnitor c.check).hom
        ((DoubleCategory.induced G).leftUnitor c.check).inv :=
  (hcompSq_transport (D₀ := D₀) c.ε' c.η' (G.map_id B).symm rfl (G.map_id A).symm).trans
    ((congrArg (fun x => Sq.transport x (G.map_id B).symm (G.map_id A).symm) c.hcomp_eq).trans
      (gcomp_transport (D₀ := D₀) (DoubleCategory.rightUnitor c.check).hom
        (DoubleCategory.leftUnitor c.check).inv (G.map_id B).symm (G.map_id A).symm _ _).symm)

/-- **The induced conjoint** (node step 3, "conjoints dually"): a conjoint `c = (Ǧf, ε', η')` of `G f` in
`D` is a conjoint of `f` in `G*D`, with the same 1-cell `Ǧf : G B ⇸ G A` read as `B ⇸ A` and the squares
moved to `G*D`'s boundaries along `G.map_id` (`inducedEps`, `inducedEta`); (C1') is `induced_vcomp_eq`,
(C2') is `induced_hcomp_eq`. -/
def induced : @Conjoint E₀ _ (DoubleCategory.induced G) A B f :=
  letI := DoubleCategory.induced G
  { check := c.check
    ε' := inducedEps G c
    η' := inducedEta G c
    vcomp_eq := induced_vcomp_eq G c
    hcomp_eq := induced_hcomp_eq G c }

@[simp] theorem induced_check :
    @Conjoint.check E₀ _ (DoubleCategory.induced G) A B f (induced G c) = c.check := rfl

@[simp] theorem induced_ε' :
    @Conjoint.ε' E₀ _ (DoubleCategory.induced G) A B f (induced G c) = inducedEps G c := rfl

@[simp] theorem induced_η' :
    @Conjoint.η' E₀ _ (DoubleCategory.induced G) A B f (induced G c) = inducedEta G c := rfl

end Induced

end Conjoint

/-! ### Fibrancy of the induced double category -/

namespace Fibrant

section Induced

variable [Fibrant.{w₁, v₁', v₁, u₁} D₀]

/-- **`G*D` is fibrant** (the node; Shulman, Definition 3.4, in the chosen form of `Fibrant`): the chosen
companion of a vertical 1-morphism `f : A ⟶ B` of `E₀` is `Companion.induced` of the chosen companion of
`G f` in `D`, and its chosen conjoint `Conjoint.induced` of the chosen conjoint of `G f`. A `def` over the
`def` `induced G`, not an instance (it would apply to every `E₀`); a concrete carrier makes both its
instances, as `Mod_alg(k)` on `AlgCat k` does along `inverse : AlgCat k ⥤ Mon (ModuleCat k)` from
`Cattrace.Bimod.modDoubleCategoryFibrant`. -/
@[instance_reducible] def induced : @Fibrant E₀ _ (DoubleCategory.induced G) :=
  letI := DoubleCategory.induced G
  { companion := fun f => Companion.induced G (Fibrant.companion (G.map f))
    conjoint := fun f => Conjoint.induced G (Fibrant.conjoint (G.map f)) }

variable (f)

/-- The chosen companion of `f` in `G*D` is the induced one of the chosen companion of `G f`. -/
theorem companion_induced :
    @Fibrant.companion E₀ _ (DoubleCategory.induced G) (induced G) A B f =
      Companion.induced G (Fibrant.companion (G.map f)) := rfl

/-- The chosen conjoint of `f` in `G*D` is the induced one of the chosen conjoint of `G f`. -/
theorem conjoint_induced :
    @Fibrant.conjoint E₀ _ (DoubleCategory.induced G) (induced G) A B f =
      Conjoint.induced G (Fibrant.conjoint (G.map f)) := rfl

/-- `f̂` in `G*D` is `Ĝf` in `D`. -/
@[simp] theorem hat_induced : @hat E₀ _ (DoubleCategory.induced G) (induced G) A B f = hat (G.map f) := rfl

/-- `f̌` in `G*D` is `Ǧf` in `D`. -/
@[simp] theorem check_induced :
    @check E₀ _ (DoubleCategory.induced G) (induced G) A B f = check (G.map f) := rfl

/-- `ε_f` in `G*D` is `ε_{G f}` moved to `(G f, G (𝟙 B))`. -/
@[simp] theorem hatEps_induced :
    @hatEps E₀ _ (DoubleCategory.induced G) (induced G) A B f =
      (hatEps (G.map f)).transport rfl (G.map_id B).symm := rfl

/-- `η_f` in `G*D` is `η_{G f}` moved to `(G (𝟙 A), G f)`. -/
@[simp] theorem hatEta_induced :
    @hatEta E₀ _ (DoubleCategory.induced G) (induced G) A B f =
      (hatEta (G.map f)).transport (G.map_id A).symm rfl := rfl

/-- `ε'_f` in `G*D` is `ε'_{G f}` moved to `(G (𝟙 B), G f)`. -/
@[simp] theorem checkEps_induced :
    @checkEps E₀ _ (DoubleCategory.induced G) (induced G) A B f =
      (checkEps (G.map f)).transport (G.map_id B).symm rfl := rfl

/-- `η'_f` in `G*D` is `η'_{G f}` moved to `(G f, G (𝟙 A))`. -/
@[simp] theorem checkEta_induced :
    @checkEta E₀ _ (DoubleCategory.induced G) (induced G) A B f =
      (checkEta (G.map f)).transport rfl (G.map_id A).symm := rfl

end Induced

end Fibrant

end Cattrace.DoubleCategory
