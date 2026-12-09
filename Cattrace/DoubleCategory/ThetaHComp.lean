import Cattrace.DoubleCategory.Theta
import Cattrace.DoubleCategory.CompanionComp

/-!
# Horizontal composition of the canonical isomorphisms `θ`

DAG node `shulman_symmetric_3_14`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Lemma 3.14
(`thm:theta-compose-horiz`, statement lines 862-867, proof lines 869-932). Let `f : A ⟶ B` have two
companions `c = (f̂, ε_f, η_f)`, `c' = (f̂', ε_f', η_f')` and `g : B ⟶ C` two companions `d = (ĝ, ε_g, η_g)`,
`d' = (ĝ', ε_g', η_g')`. Then, as globular squares `f̂ ⊙ ĝ → f̂' ⊙ ĝ'`,
`θ_{f̂,f̂'} ⊙ₘ θ_{ĝ,ĝ'} = θ_{f̂ ⊙ ĝ, f̂' ⊙ ĝ'}`, the right side for the composite companion structures of
Lemma 3.13 (`Cattrace.DoubleCategory.Companion.comp`, module `CompanionComp`) on `f̂ ⊙ ĝ` and on
`f̂' ⊙ ĝ'` (`Companion.theta_hcomp`). Composition is diagrammatic (`f̂ ⊙ ĝ : A ⇸ C`); Shulman writes
the same lemma as `θ_{ĝ,ĝ'} ⊙ θ_{f̂,f̂'} = θ_{ĝ ⊙ f̂, ĝ' ⊙ f̂'}`. With Lemma 3.10 (`θ_{f̂,f̂} = 1`) follow the
whiskering clauses of the node: `θ_{f̂,f̂'} ⊙ₘ 1_{ĝ} = θ_{f̂ ⊙ ĝ, f̂' ⊙ ĝ}` and `1_{f̂} ⊙ₘ θ_{ĝ,ĝ'} = θ_{f̂ ⊙ ĝ, f̂ ⊙ ĝ'}`
(`theta_hcomp_idSq`, `idSq_hcomp_theta`).

## The proof

Not Shulman's four pastings (the node's steps 2-5, which compare both sides through the
coherence of `H(D)`), but the uniqueness clause of Lemma 3.8 (`Companion.thetaHom_unique`): it
suffices that `θ_{f̂,f̂'} ⊙ₘ θ_{ĝ,ĝ'}` satisfies (3.9) for the composite structures,
`η_{fg}` then `(θ ⊙ₘ θ)` then `ε'_{fg} = U_{f ≫ g}`. With `CompanionComp`'s squares
`η_{fg} = l_{U_A}⁻¹` then `(η_f ⊙ₘ U_f)` then `(1_{f̂} ⊙ₘ η_g)` and `ε'_{fg} = (ε_f' ⊙ₘ 1_{ĝ'})` then `(U_g ⊙ₘ ε_g')`
then `l_{U_C}`, the interchange law (`hcompSq_vcomp`, four times) collapses the middle into one
horizontal composite of two vertical ones, `(η_f` then `θ` then `ε_f'` then `U_g) ⊙ₘ (U_f` then `η_g` then `θ`
then `ε_g')`; the two (3.9)'s of `c, c'` and of `d, d'` (`thetaHom_spec`) and the functoriality of `U`
(`unitSq_comp`) turn both into `U_{f ≫ g}`; and `l_{U_A}⁻¹` then `(U_{f ≫ g} ⊙ₘ U_{f ≫ g})` then `l_{U_C} =
U_{f ≫ g}` is the naturality of `l` for `U_{f ≫ g}`. The node's coherence step is thereby avoided; the
same route proves the dual statement for conjoints once `Conjoint.comp`'s equations are in.

Conventions as in `Basic`, `Companion`, `Theta`. The `sorryAx` that `#print axioms` shows on the
theorems comes only through the named `sorry` `Companion.comp_hcomp_eq` of `CompanionComp`
((C2) for the composite structure), which `thetaHom_unique` uses as the hypothesis (C2) of the
composite companions; nothing here is `sorry`.
-/

universe w v' v u

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀]

namespace Companion

variable {A B C : D₀} {f : A ⟶ B} {g : B ⟶ C}

/-- `CompanionComp`'s `compEta` with its middle collapsed by the interchange law:
`η_{fg} = l_{U_A}⁻¹` then `(η_f ⊙ₘ (U_f` then `η_g))`. -/
theorem compEta_eq (c : Companion f) (d : Companion g) :
    c.compEta d = vcomp (leftUnitor (unit A)).inv
      (hcompSq c.η (vcomp (unitSq f) d.η (Category.comp_id f) rfl))
      (Category.id_comp (𝟙 A)) (Category.id_comp (f ≫ g)) := by
  unfold compEta
  rw [← hcompSq_vcomp c.η (unitSq f) (idSq c.hat) d.η (Category.id_comp (𝟙 A)) (Category.comp_id f)
    rfl, vcomp_id]

/-- `CompanionComp`'s `compEps` with its middle collapsed by the interchange law:
`ε_{fg} = ((ε_f` then `U_g) ⊙ₘ ε_g)` then `l_{U_C}`. -/
theorem compEps_eq (c : Companion f) (d : Companion g) :
    c.compEps d = vcomp (hcompSq (vcomp c.ε (unitSq g) rfl (Category.id_comp g)) d.ε)
      (leftUnitor (unit C)).hom (Category.comp_id (f ≫ g)) (Category.id_comp (𝟙 C)) := by
  unfold compEps
  rw [← hcompSq_vcomp c.ε (idSq d.hat) (unitSq g) d.ε rfl (Category.id_comp g)
    (Category.id_comp (𝟙 C)), id_vcomp]

/-- (3.9) for `θ_{f̂,f̂'} ⊙ₘ θ_{ĝ,ĝ'}` and the composite structures: `η_{fg}` then `(θ ⊙ₘ θ)` then `ε'_{fg} =
U_{f ≫ g}`. The interchange law collapses the middle into `(η_f` then `θ_{f̂,f̂'}` then `ε_f'` then `U_g) ⊙ₘ
(U_f` then `η_g` then `θ_{ĝ,ĝ'}` then `ε_g') = U_{f ≫ g} ⊙ₘ U_{f ≫ g}` by the two (3.9)'s and `unitSq_comp`, and
`l_{U_A}⁻¹` then `(U_{f ≫ g} ⊙ₘ U_{f ≫ g})` then `l_{U_C} = U_{f ≫ g}` by the naturality of `l`. -/
theorem compEta_vcomp_hcompSq_thetaHom_vcomp_compEps (c c' : Companion f) (d d' : Companion g) :
    vcomp (vcomp (c.compEta d) (hcompSq (thetaHom c c') (thetaHom d d')) (Category.id_comp (𝟙 A))
      (Category.comp_id (f ≫ g))) (c'.compEps d') (Category.id_comp (f ≫ g))
      (Category.comp_id (f ≫ g)) = unitSq (f ≫ g) := by
  rw [compEta_eq, compEps_eq,
    -- l⁻¹ then ((η_f ⊙ X) then (θ ⊙ θ))
    vcomp_assoc (leftUnitor (unit A)).inv (hcompSq c.η (vcomp (unitSq f) d.η (Category.comp_id f) rfl))
      (hcompSq (thetaHom c c') (thetaHom d d')) (Category.id_comp (𝟙 A)) (Category.id_comp (f ≫ g))
      (Category.id_comp (𝟙 A)) (Category.comp_id (f ≫ g)) (Category.id_comp (𝟙 A))
      (Category.comp_id (f ≫ g)) (Category.id_comp (𝟙 A)) (Category.id_comp (f ≫ g)),
    -- interchange: (η_f then θ) ⊙ (X then θ)
    ← hcompSq_vcomp c.η (vcomp (unitSq f) d.η (Category.comp_id f) rfl) (thetaHom c c')
      (thetaHom d d') (Category.id_comp (𝟙 A)) (Category.comp_id f) (Category.comp_id (f ≫ g)),
    -- (l⁻¹ then P) then (Q then l) = l⁻¹ then (P then (Q then l))
    vcomp_assoc (leftUnitor (unit A)).inv
      (hcompSq (vcomp c.η (thetaHom c c') (Category.id_comp (𝟙 A)) (Category.comp_id f))
        (vcomp (vcomp (unitSq f) d.η (Category.comp_id f) rfl) (thetaHom d d') (Category.comp_id f)
          (Category.comp_id (f ≫ g))))
      (vcomp (hcompSq (vcomp c'.ε (unitSq g) rfl (Category.id_comp g)) d'.ε) (leftUnitor (unit C)).hom
        (Category.comp_id (f ≫ g)) (Category.id_comp (𝟙 C)))
      (Category.id_comp (𝟙 A)) (Category.id_comp (f ≫ g)) (Category.id_comp (f ≫ g))
      (Category.comp_id (f ≫ g)) (Category.id_comp (f ≫ g)) (Category.comp_id (f ≫ g))
      (Category.id_comp (f ≫ g)) (Category.id_comp (f ≫ g)),
    -- P then (Q then l) = (P then Q) then l
    ← vcomp_assoc
      (hcompSq (vcomp c.η (thetaHom c c') (Category.id_comp (𝟙 A)) (Category.comp_id f))
        (vcomp (vcomp (unitSq f) d.η (Category.comp_id f) rfl) (thetaHom d d') (Category.comp_id f)
          (Category.comp_id (f ≫ g))))
      (hcompSq (vcomp c'.ε (unitSq g) rfl (Category.id_comp g)) d'.ε) (leftUnitor (unit C)).hom
      (Category.id_comp (f ≫ g)) (Category.comp_id (f ≫ g)) (Category.comp_id (f ≫ g))
      (Category.id_comp (𝟙 C)) (Category.comp_id (f ≫ g)) (Category.comp_id (f ≫ g))
      (Category.id_comp (f ≫ g)) (Category.comp_id (f ≫ g)),
    -- interchange: ((η_f then θ) then Y) ⊙ ((X then θ) then ε_g')
    ← hcompSq_vcomp (vcomp c.η (thetaHom c c') (Category.id_comp (𝟙 A)) (Category.comp_id f))
      (vcomp (vcomp (unitSq f) d.η (Category.comp_id f) rfl) (thetaHom d d') (Category.comp_id f)
        (Category.comp_id (f ≫ g)))
      (vcomp c'.ε (unitSq g) rfl (Category.id_comp g)) d'.ε (Category.id_comp (f ≫ g)) rfl
      (Category.comp_id (f ≫ g)),
    -- the first column: ((η_f then θ) then ε_f') then U_g = U_f then U_g
    ← vcomp_assoc (vcomp c.η (thetaHom c c') (Category.id_comp (𝟙 A)) (Category.comp_id f)) c'.ε
      (unitSq g) (Category.id_comp f) (Category.comp_id f) rfl (Category.id_comp g) rfl rfl
      (Category.id_comp (f ≫ g)) rfl,
    thetaHom_spec c c',
    -- the second column: U_f then ((η_g then θ) then ε_g') = U_f then U_g
    vcomp_assoc (unitSq f) d.η (thetaHom d d') (Category.comp_id f) rfl (Category.id_comp (𝟙 B))
      (Category.comp_id g) (Category.comp_id f) (Category.comp_id (f ≫ g)) (Category.comp_id f) rfl,
    vcomp_assoc (unitSq f) (vcomp d.η (thetaHom d d') (Category.id_comp (𝟙 B)) (Category.comp_id g))
      d'.ε (Category.comp_id f) rfl (Category.id_comp g) (Category.comp_id g) rfl
      (Category.comp_id (f ≫ g)) rfl rfl,
    thetaHom_spec d d', ← unitSq_comp (rfl : f ≫ g = f ≫ g),
    leftUnitor_naturality (unitSq (f ≫ g)), (leftUnitor (unit A)).inv_vcomp_hom_vcomp]

/-- **Shulman's Lemma 3.14** (node `shulman_symmetric_3_14`): `θ_{f̂,f̂'} ⊙ₘ θ_{ĝ,ĝ'} = θ_{f̂ ⊙ ĝ, f̂' ⊙ ĝ'}`
as globular squares `f̂ ⊙ ĝ → f̂' ⊙ ĝ'`, the right side for the composite companion structures
`Companion.comp` of Lemma 3.13. By the uniqueness clause of Lemma 3.8 applied to the composite
structures, since the left side satisfies their (3.9)
(`compEta_vcomp_hcompSq_thetaHom_vcomp_compEps`). -/
theorem theta_hcomp (c c' : Companion f) (d d' : Companion g) :
    hcompSq (thetaHom c c') (thetaHom d d') = thetaHom (c.comp d) (c'.comp d') :=
  thetaHom_unique (c.comp d) (c'.comp d') (hcompSq (thetaHom c c') (thetaHom d d'))
    (compEta_vcomp_hcompSq_thetaHom_vcomp_compEps c c' d d')

/-- Lemma 3.14 for the bundled isomorphisms: the globular isomorphism with `hom = θ ⊙ₘ θ` and
`inv = θ⁻¹ ⊙ₘ θ⁻¹` is `theta (comp c d) (comp c' d')`. -/
theorem theta_hcomp_iso (c c' : Companion f) (d d' : Companion g) :
    theta (c.comp d) (c'.comp d') =
      { hom := hcompSq (thetaHom c c') (thetaHom d d')
        inv := hcompSq (thetaHom c' c) (thetaHom d' d)
        hom_inv_id := by rw [theta_hcomp, theta_hcomp]; exact thetaHom_hom_inv_id _ _
        inv_hom_id := by rw [theta_hcomp, theta_hcomp]; exact thetaHom_hom_inv_id _ _ } :=
  GlobularIso.ext (theta_hcomp c c' d d').symm

/-- The whiskering clause of the node (with Lemma 3.10): `θ_{f̂,f̂'} ⊙ₘ 1_{ĝ} = θ_{f̂ ⊙ ĝ, f̂' ⊙ ĝ}`, both
composite structures built with the same structure `d` on `ĝ`. -/
theorem theta_hcomp_idSq (c c' : Companion f) (d : Companion g) :
    hcompSq (thetaHom c c') (idSq d.hat) = thetaHom (c.comp d) (c'.comp d) := by
  rw [← thetaHom_self d, theta_hcomp]

/-- The whiskering clause of the node (with Lemma 3.10): `1_{f̂} ⊙ₘ θ_{ĝ,ĝ'} = θ_{f̂ ⊙ ĝ, f̂ ⊙ ĝ'}`, both
composite structures built with the same structure `c` on `f̂`. -/
theorem idSq_hcomp_theta (c : Companion f) (d d' : Companion g) :
    hcompSq (idSq c.hat) (thetaHom d d') = thetaHom (c.comp d) (c.comp d') := by
  rw [← thetaHom_self c, theta_hcomp]

end Companion

end Cattrace.DoubleCategory
