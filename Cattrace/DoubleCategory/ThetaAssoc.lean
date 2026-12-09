import Cattrace.DoubleCategory.Theta
import Cattrace.DoubleCategory.CompanionComp
import Cattrace.DoubleCategory.ThetaHComp
import Cattrace.DoubleCategory.ThetaFunctorConstraints

/-!
# The associator of `⊙` between companions is a `θ`

DAG node `lem_theta_assoc_associator` (clause (A) of `lem_theta_assoc`; Shulman, *Constructing
symmetric monoidal bicategories*, `smbicat.tex`: not in the source, since the associativity
constraints of `⊙` are suppressed by the strictification convention of lines 512-523; the proof is
the pattern of Lemma 3.15, proof lines 942-960, with the associator in place of the unitor).

Let `D` be a double category, `f : A ⟶ B`, `g : B ⟶ C`, `h : C ⟶ E` vertical 1-morphisms with
companions `c = (f̂, ε_f, η_f)`, `d`, `k`. The associator `a : (f̂ ⊙ ĝ) ⊙ ĥ ≅ f̂ ⊙ (ĝ ⊙ ĥ)` of `H(D)`
is the canonical isomorphism `θ` of Lemma 3.8 between the two iterated composite companion
structures of Lemma 3.13 (`Companion.comp` of `Cattrace.DoubleCategory.CompanionComp`): the
structure `(c.comp d).comp k` on `(f̂ ⊙ ĝ) ⊙ ĥ`, a companion of `(f ≫ g) ≫ h` read as a companion of
`f ≫ (g ≫ h)` through the associativity of `D₀` (`Companion.cast`), and `c.comp (d.comp k)` on
`f̂ ⊙ (ĝ ⊙ ĥ)`.

* `Companion.compEta_assoc`: `η_{(fg)h}` then `a = η_{f(gh)}` (with the boundary cast);
* `Companion.theta_assoc`: the `GlobularIso` form, `θ_{((c ⊙ d) ⊙ k).cast, c ⊙ (d ⊙ k)} = a`;
* `Companion.thetaHom_assoc`: the square form, `thetaHom … = a.hom`, and `thetaHom_assoc_inv` for
  the inverse `a.inv = θ` in the other direction.

Proof (the node's steps). By the uniqueness of Lemma 3.8 in the cast form (`theta_cast_eq` of
`Cattrace.DoubleCategory.ThetaFunctorConstraints`) it suffices to check (3.9) for `a`:
`η_{(fg)h}` then `a` then `ε_{f(gh)} = U_{f ≫ (g ≫ h)}`. Unfolding Lemma 3.13 twice (`compEta_eq` of
`ThetaHComp`), `η_{(fg)h} = l⁻¹` then `((l⁻¹` then `(η_f ⊙ₘ (U_f` then `η_g))) ⊙ₘ (U_{f ≫ g}` then `η_h))`
and `η_{f(gh)} = l⁻¹` then `(η_f ⊙ₘ (U_f` then `(l⁻¹` then `(η_g ⊙ₘ (U_g` then `η_h)))))`: by the interchange
law both are the same pasting of `η_f`, `U_f`, `η_g`, `U_g`, `η_h` with `l⁻¹`'s, bracketed to the left
resp. to the right; the associator of `D` is natural in all squares (`associator_naturality`), `U`
is a functor (`unitSq_comp`), `l` is natural at `U_f`, and `(l_{U}⁻¹ ⊙ₘ 1)` then `a = 1 ⊙ₘ l_{U}⁻¹` by
the triangle with `l_U = r_U` (Mathlib's `triangle_assoc_comp_right_inv` and `unitors_equal` in
`H(D)`). Hence `η_{(fg)h}` then `a = η_{f(gh)}`, and (3.9) for `a` is (C1) of `c.comp (d.comp k)`
(`Companion.vcomp_eq`). Componentwise instances: `Cattrace.DoubleCategory.Hat`'s `hatComp_assoc`
(the associativity of the composition constraint of the hat) and `HatWhisker`'s `chi_assoc`.

Conventions as in `Basic`, `Companion`, `Theta`: `vcomp α β hf hg` with the boundary witnesses
explicit; the witnesses never matter (proof irrelevance), only the boundary types do.
-/

universe w v' v u

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀]

namespace Companion

variable {A B C E : D₀} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ E} (c : Companion f) (d : Companion g)
  (k : Companion h)

/-- **The associator carries `η_{(fg)h}` to `η_{f(gh)}`** (the node's steps 1-3): `η_{(fg)h}` then
`a_{f̂,ĝ,ĥ}` is `η_{f(gh)}` with its boundary `(𝟙 A, f ≫ (g ≫ h))` recast to `(𝟙 A, (f ≫ g) ≫ h)`.
Both are the pasting `l_{U_A}⁻¹` then `(1 ⊙ₘ l_{U_A}⁻¹)` then `(η_f ⊙ₘ ((U_f` then `η_g) ⊙ₘ (U_{f ≫ g}` then
`η_h)))`: on the left by `compEta_eq` twice, the interchange law, the naturality of the associator at
the three columns and the triangle `(l⁻¹ ⊙ₘ 1)` then `a = 1 ⊙ₘ l⁻¹` at the units; on the right by
`compEta_eq` twice, the naturality of `l` at `U_f`, the interchange law and `U_{f ≫ g} = U_f` then
`U_g`, the boundary cast absorbed into the witnesses (`Sq.cast_vcomp`, `Sq.cast_hcompSq`). -/
theorem compEta_assoc :
    vcomp ((c.comp d).compEta k) (associator c.hat d.hat k.hat).hom (Category.id_comp (𝟙 A))
        (Category.comp_id ((f ≫ g) ≫ h)) =
      Sq.cast rfl (Category.assoc f g h).symm (c.compEta (d.comp k)) := by
  -- (a) the triangle at the unit, `(l⁻¹ ⊙ₘ 1) then a = 1 ⊙ₘ l⁻¹` (Mathlib, with `l_U = r_U`)
  have htri : vcomp (hcompSq (leftUnitor (DoubleCategoryStruct.unit A)).inv (idSq (DoubleCategoryStruct.unit A)))
      (associator (DoubleCategoryStruct.unit A) (DoubleCategoryStruct.unit A) (DoubleCategoryStruct.unit A)).hom (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 A)) =
      hcompSq (idSq (DoubleCategoryStruct.unit A)) (leftUnitor (DoubleCategoryStruct.unit A)).inv := by
    have h1 := Bicategory.triangle_assoc_comp_right_inv (𝟙 (Horizontal.mk A)) (𝟙 (Horizontal.mk A))
    rw [show Bicategory.rightUnitor (𝟙 (Horizontal.mk A)) =
        Bicategory.leftUnitor (𝟙 (Horizontal.mk A)) from (Iso.ext Bicategory.unitors_equal).symm] at h1
    exact h1
  -- (b) the naturality of `l` at `U_f`: `l_{U_A}⁻¹ then (U_f ⊙ₘ U_f) = U_f then l_{U_B}⁻¹`
  have hl : vcomp (leftUnitor (DoubleCategoryStruct.unit A)).inv (hcompSq (unitSq f) (unitSq f)) (Category.id_comp f)
      (Category.id_comp f) =
      vcomp (unitSq f) (leftUnitor (DoubleCategoryStruct.unit B)).inv (Category.comp_id f) (Category.comp_id f) :=
    (leftUnitor (DoubleCategoryStruct.unit A)).inv_vcomp_eq_vcomp_inv (leftUnitor (DoubleCategoryStruct.unit B)) (DoubleCategory.leftUnitor_naturality (unitSq f))
  -- (c) the left side: `η_{(fg)h} = l⁻¹ then ((l⁻¹ ⊙ₘ 1) then ((η_f ⊙ₘ col_g) ⊙ₘ col_h))`
  have h2 := DoubleCategory.hcompSq_vcomp (leftUnitor (DoubleCategoryStruct.unit A)).inv (idSq (DoubleCategoryStruct.unit A)) (hcompSq c.η (vcomp (unitSq f) d.η (Category.comp_id f) rfl)) (vcomp (unitSq (f ≫ g)) k.η (Category.comp_id (f ≫ g)) rfl)
    (Category.id_comp (𝟙 A)) (Category.id_comp (f ≫ g)) (Category.id_comp ((f ≫ g) ≫ h))
  rw [DoubleCategory.id_vcomp] at h2
  have hL : (c.comp d).compEta k = vcomp (leftUnitor (DoubleCategoryStruct.unit A)).inv (vcomp (hcompSq (leftUnitor (DoubleCategoryStruct.unit A)).inv (idSq (DoubleCategoryStruct.unit A))) (hcompSq (hcompSq c.η (vcomp (unitSq f) d.η (Category.comp_id f) rfl)) (vcomp (unitSq (f ≫ g)) k.η (Category.comp_id (f ≫ g)) rfl)) (Category.id_comp (𝟙 A)) (Category.id_comp ((f ≫ g) ≫ h))) (Category.id_comp (𝟙 A)) (Category.id_comp ((f ≫ g) ≫ h)) := by
    rw [compEta_eq (c.comp d) k, comp_η, compEta_eq c d]
    exact congrArg (fun z => vcomp (leftUnitor (DoubleCategoryStruct.unit A)).inv z (Category.id_comp (𝟙 A)) (Category.id_comp ((f ≫ g) ≫ h))) h2
  -- (d) the right column of `η_{f(gh)}`, recast: `U_f then η_{gh} = l⁻¹ then (col_g ⊙ₘ col_h)`
  have hcol : vcomp (unitSq f) (d.compEta k) (Category.comp_id f) (Category.assoc f g h).symm =
      vcomp (leftUnitor (DoubleCategoryStruct.unit A)).inv (hcompSq (vcomp (unitSq f) d.η (Category.comp_id f) rfl) (vcomp (unitSq (f ≫ g)) k.η (Category.comp_id (f ≫ g)) rfl)) (Category.id_comp f) (Category.id_comp ((f ≫ g) ≫ h)) := by
    rw [compEta_eq d k,
      ← DoubleCategory.vcomp_assoc (unitSq f) (leftUnitor (DoubleCategoryStruct.unit B)).inv (hcompSq d.η (vcomp (unitSq g) k.η (Category.comp_id g) rfl)) (Category.comp_id f)
        (Category.comp_id f) (Category.id_comp (𝟙 B)) (Category.id_comp (g ≫ h)) (Category.comp_id f)
        (Category.assoc f g h).symm (Category.comp_id f) (Category.assoc f g h).symm,
      ← hl,
      DoubleCategory.vcomp_assoc (leftUnitor (DoubleCategoryStruct.unit A)).inv (hcompSq (unitSq f) (unitSq f)) (hcompSq d.η (vcomp (unitSq g) k.η (Category.comp_id g) rfl))
        (Category.id_comp f) (Category.id_comp f) (Category.comp_id f) (Category.assoc f g h).symm (Category.comp_id f)
        (Category.assoc f g h).symm (Category.id_comp f) (Category.id_comp ((f ≫ g) ≫ h)),
      ← DoubleCategory.hcompSq_vcomp (unitSq f) (unitSq f) d.η (vcomp (unitSq g) k.η (Category.comp_id g) rfl) (Category.comp_id f) rfl
        (Category.assoc f g h).symm,
      ← DoubleCategory.vcomp_assoc (unitSq f) (unitSq g) k.η rfl rfl (Category.comp_id g) rfl
        (Category.comp_id (f ≫ g)) rfl rfl (Category.assoc f g h).symm,
      ← DoubleCategory.unitSq_comp (rfl : f ≫ g = f ≫ g)]
  -- (e) the right side: `η_{f(gh)}` recast is `l⁻¹ then ((1 ⊙ₘ l⁻¹) then (η_f ⊙ₘ (col_g ⊙ₘ col_h)))`
  have h3 := DoubleCategory.hcompSq_vcomp (idSq (DoubleCategoryStruct.unit A)) (leftUnitor (DoubleCategoryStruct.unit A)).inv c.η (hcompSq (vcomp (unitSq f) d.η (Category.comp_id f) rfl) (vcomp (unitSq (f ≫ g)) k.η (Category.comp_id (f ≫ g)) rfl))
    (Category.id_comp (𝟙 A)) (Category.id_comp f) (Category.id_comp ((f ≫ g) ≫ h))
  rw [DoubleCategory.id_vcomp] at h3
  have hR : Sq.cast rfl (Category.assoc f g h).symm (c.compEta (d.comp k)) = vcomp (leftUnitor (DoubleCategoryStruct.unit A)).inv (vcomp (hcompSq (idSq (DoubleCategoryStruct.unit A)) (leftUnitor (DoubleCategoryStruct.unit A)).inv) (hcompSq c.η (hcompSq (vcomp (unitSq f) d.η (Category.comp_id f) rfl) (vcomp (unitSq (f ≫ g)) k.η (Category.comp_id (f ≫ g)) rfl))) (Category.id_comp (𝟙 A)) (Category.id_comp ((f ≫ g) ≫ h))) (Category.id_comp (𝟙 A)) (Category.id_comp ((f ≫ g) ≫ h)) := by
    rw [compEta_eq c (d.comp k), Sq.cast_vcomp,
      ← vcomp_cast_right rfl (Category.assoc f g h).symm (leftUnitor (DoubleCategoryStruct.unit A)).inv
        (hcompSq c.η (vcomp (unitSq f) (d.comp k).η (Category.comp_id f) rfl)) (Category.id_comp (𝟙 A)) (Category.id_comp ((f ≫ g) ≫ h)) _ _,
      ← Sq.cast_hcompSq rfl rfl (Category.assoc f g h).symm c.η (vcomp (unitSq f) (d.comp k).η (Category.comp_id f) rfl),
      Sq.cast_rfl, Sq.cast_vcomp, comp_η]
    exact (congrArg (fun z => vcomp (leftUnitor (DoubleCategoryStruct.unit A)).inv (hcompSq c.η z) (Category.id_comp (𝟙 A)) (Category.id_comp ((f ≫ g) ≫ h))) hcol).trans
      (congrArg (fun z => vcomp (leftUnitor (DoubleCategoryStruct.unit A)).inv z (Category.id_comp (𝟙 A)) (Category.id_comp ((f ≫ g) ≫ h))) h3)
  -- (f) assembly: reassociate, the naturality of `a` at the three columns, the triangle
  have hmain : vcomp (vcomp (leftUnitor (DoubleCategoryStruct.unit A)).inv (vcomp (hcompSq (leftUnitor (DoubleCategoryStruct.unit A)).inv (idSq (DoubleCategoryStruct.unit A))) (hcompSq (hcompSq c.η (vcomp (unitSq f) d.η (Category.comp_id f) rfl)) (vcomp (unitSq (f ≫ g)) k.η (Category.comp_id (f ≫ g)) rfl)) (Category.id_comp (𝟙 A)) (Category.id_comp ((f ≫ g) ≫ h))) (Category.id_comp (𝟙 A)) (Category.id_comp ((f ≫ g) ≫ h))) (associator c.hat d.hat k.hat).hom (Category.id_comp (𝟙 A)) (Category.comp_id ((f ≫ g) ≫ h)) =
      vcomp (leftUnitor (DoubleCategoryStruct.unit A)).inv (vcomp (hcompSq (idSq (DoubleCategoryStruct.unit A)) (leftUnitor (DoubleCategoryStruct.unit A)).inv) (hcompSq c.η (hcompSq (vcomp (unitSq f) d.η (Category.comp_id f) rfl) (vcomp (unitSq (f ≫ g)) k.η (Category.comp_id (f ≫ g)) rfl))) (Category.id_comp (𝟙 A)) (Category.id_comp ((f ≫ g) ≫ h))) (Category.id_comp (𝟙 A)) (Category.id_comp ((f ≫ g) ≫ h)) := by
    rw [DoubleCategory.vcomp_assoc (leftUnitor (DoubleCategoryStruct.unit A)).inv (vcomp (hcompSq (leftUnitor (DoubleCategoryStruct.unit A)).inv (idSq (DoubleCategoryStruct.unit A))) (hcompSq (hcompSq c.η (vcomp (unitSq f) d.η (Category.comp_id f) rfl)) (vcomp (unitSq (f ≫ g)) k.η (Category.comp_id (f ≫ g)) rfl)) (Category.id_comp (𝟙 A)) (Category.id_comp ((f ≫ g) ≫ h))) (associator c.hat d.hat k.hat).hom (Category.id_comp (𝟙 A)) (Category.id_comp ((f ≫ g) ≫ h)) (Category.id_comp (𝟙 A))
        (Category.comp_id ((f ≫ g) ≫ h)) (Category.id_comp (𝟙 A)) (Category.comp_id ((f ≫ g) ≫ h)) (Category.id_comp (𝟙 A)) (Category.id_comp ((f ≫ g) ≫ h)),
      DoubleCategory.vcomp_assoc (hcompSq (leftUnitor (DoubleCategoryStruct.unit A)).inv (idSq (DoubleCategoryStruct.unit A))) (hcompSq (hcompSq c.η (vcomp (unitSq f) d.η (Category.comp_id f) rfl)) (vcomp (unitSq (f ≫ g)) k.η (Category.comp_id (f ≫ g)) rfl)) (associator c.hat d.hat k.hat).hom
        (Category.id_comp (𝟙 A)) (Category.id_comp ((f ≫ g) ≫ h)) (Category.id_comp (𝟙 A)) (Category.comp_id ((f ≫ g) ≫ h)) (Category.id_comp (𝟙 A)) (Category.comp_id ((f ≫ g) ≫ h)) (Category.id_comp (𝟙 A)) (Category.id_comp ((f ≫ g) ≫ h)),
      DoubleCategory.associator_naturality c.η (vcomp (unitSq f) d.η (Category.comp_id f) rfl) (vcomp (unitSq (f ≫ g)) k.η (Category.comp_id (f ≫ g)) rfl),
      ← DoubleCategory.vcomp_assoc (hcompSq (leftUnitor (DoubleCategoryStruct.unit A)).inv (idSq (DoubleCategoryStruct.unit A)))
        (associator (DoubleCategoryStruct.unit A) (DoubleCategoryStruct.unit A) (DoubleCategoryStruct.unit A)).hom (hcompSq c.η (hcompSq (vcomp (unitSq f) d.η (Category.comp_id f) rfl) (vcomp (unitSq (f ≫ g)) k.η (Category.comp_id (f ≫ g)) rfl))) (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 A)) (Category.id_comp ((f ≫ g) ≫ h)) (Category.id_comp (𝟙 A)) (Category.id_comp ((f ≫ g) ≫ h)) (Category.id_comp (𝟙 A)) (Category.id_comp ((f ≫ g) ≫ h)),
      htri]
  rw [hR]
  exact (congrArg (fun z => vcomp z (associator c.hat d.hat k.hat).hom (Category.id_comp (𝟙 A)) (Category.comp_id ((f ≫ g) ≫ h))) hL).trans hmain

/-- **The associator of `⊙` is a `θ`, `GlobularIso` form** (DAG node `lem_theta_assoc_associator`,
clause (A) of `lem_theta_assoc`): `a_{f̂,ĝ,ĥ} : (f̂ ⊙ ĝ) ⊙ ĥ ≅ f̂ ⊙ (ĝ ⊙ ĥ)` is `θ` from the iterated
composite structure `(c.comp d).comp k` of Lemma 3.13, read as a companion of `f ≫ (g ≫ h)` through
the associativity of `D₀` (`Companion.cast`), to the iterated composite structure `c.comp (d.comp k)`.
Proof: `theta_cast_eq` (the uniqueness of Lemma 3.8 across the cast) and (3.9) for `a`:
`η_{(fg)h}` then `a` then `ε_{f(gh)} = η_{f(gh)}` then `ε_{f(gh)}` (`compEta_assoc`, the cast absorbed
into the witnesses by `vcomp_cast_left`) `= U_{f ≫ (g ≫ h)}` ((C1) of `c.comp (d.comp k)`,
`Companion.vcomp_eq`). -/
theorem theta_assoc :
    theta (((c.comp d).comp k).cast (Category.assoc f g h)) (c.comp (d.comp k)) =
      associator c.hat d.hat k.hat := by
  apply theta_cast_eq
  show vcomp (vcomp ((c.comp d).compEta k) (associator c.hat d.hat k.hat).hom _ _)
      (c.compEps (d.comp k)) _ _ = unitSq (f ≫ g ≫ h)
  rw [compEta_assoc]
  exact (vcomp_cast_left rfl (Category.assoc f g h).symm _ _ _ _ (Category.id_comp _)
    (Category.comp_id _)).trans ((c.comp (d.comp k)).vcomp_eq)

/-- **The associator of `⊙` is a `θ`, square form**: `θ_{((f̂ ⊙ ĝ) ⊙ ĥ).cast, f̂ ⊙ (ĝ ⊙ ĥ)} = a.hom`
(the `hom` of `theta_assoc`; the types agree by `Companion.cast_hat` and `Companion.comp_hat`, both
`rfl`). Componentwise instances: `Hat.hatComp_assoc`, `HatWhisker.chi_assoc`. -/
theorem thetaHom_assoc :
    thetaHom (((c.comp d).comp k).cast (Category.assoc f g h)) (c.comp (d.comp k)) =
      (associator c.hat d.hat k.hat).hom :=
  congrArg GlobularIso.hom (theta_assoc c d k)

/-- The inverse clause: `θ_{f̂ ⊙ (ĝ ⊙ ĥ), ((f̂ ⊙ ĝ) ⊙ ĥ).cast} = a.inv` (the `inv` of `theta_assoc`,
`theta`'s inverse being `θ` in the other direction). -/
theorem thetaHom_assoc_inv :
    thetaHom (c.comp (d.comp k)) (((c.comp d).comp k).cast (Category.assoc f g h)) =
      (associator c.hat d.hat k.hat).inv :=
  congrArg GlobularIso.inv (theta_assoc c d k)

end Companion

end Cattrace.DoubleCategory
