import Cattrace.DoubleCategory.Theta
import Cattrace.DoubleCategory.CompanionMap

/-!
# Double functors preserve the canonical isomorphisms θ

DAG node `shulman_symmetric_3_18`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Lemma 3.18
(`thm:theta-func`, statement lines 1007-1011, proof lines 1013-1049): for a double functor `F : D → E`
and two companions `f̂`, `f̂'` of `f : A → B` in `D`, `F(θ_{f̂,f̂'}) = θ_{F(f̂), F(f̂')}`, the right side for the
companion structures transported by `F` (Lemma 3.16, `Cattrace.DoubleCategory.CompanionMap`,
`Companion.map`). Shulman's proof: "Using the axioms of a pseudo double functor and the definition of the
2-morphisms in Lemma 3.16", the three-step pasting of lines 1013-1049.

Used by `shulman_symmetric_3_19` (tensors of θ's: the lemma for `F = ⊗ : D × D → D`),
`lem_theta_tensorator`, `shulman_symmetric_4_9`, `lem_hat_coherence` and
`lem_theta_double_functor_constraints`.

## Conventions (those of `Cattrace.DoubleCategory.Basic`, `Functor`, `Theta`, `CompanionMap`)

* `θ_{f̂,f̂'}` is `Companion.theta c c' : GlobularIso c.hat c'.hat` (Lemma 3.8, `Theta.lean`), whose
  forward square is `thetaHom c c' = l_{f̂}⁻¹` then `(η' ⊙ₘ ε)` then `r_{f̂'}` (the composite (eq:theta),
  line 735, with the unitors written out).
* `F(α)` for a globular square `α` is `F.mapG α = F.mapSq α (F.map_id A) (F.map_id B)`, the square over
  `(𝟙 (F A), 𝟙 (F B))` (`Functor.lean`); `F(e)` for a globular isomorphism is `F.mapGlobularIso e`, with
  `(F.mapGlobularIso e).hom = F.mapG e.hom` by `rfl`.
* The transported companions are `c.map F`, `c'.map F : Companion (F.map f)` with squares
  `mapEps = F(ε)` then `F_U⁻¹` and `mapEta = F_U` then `F(η)`; `F_U = F.mapUnit`, `F_⊙ = F.mapHcomp`
  in Shulman's directions.
* Composition is diagrammatic (`gcomp α β` is "`α` then `β`"); `M ⊙ N` and `α ⊙ₘ β` are the horizontal
  composites in diagrammatic order (Shulman's `N ⊙ M`, `β ⊙ α`).

The statement is given in two forms: `Companion.map_theta` on the forward squares (the node's
`F(θ_{f̂,f̂'}) = θ_{F f̂, F f̂'}` as squares `F f̂ → F f̂'` over `(𝟙, 𝟙)`), and `Companion.mapGlobularIso_theta`
on the globular isomorphisms, which follows from the first by `GlobularIso.ext`. Both are proved; the
module has no `sorry`, and `#print axioms` of both theorems gives `propext`, `Classical.choice`,
`Quot.sound` only (checked 2026-11-12 with `tools/lean_file.sh` on a scratch copy).
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]

namespace Companion

variable (F : DoubleFunctor D₀ E₀) {A B : D₀} {f : A ⟶ B} (c c' : Companion f)

/-- **Shulman, Lemma 3.18** (`thm:theta-func`, lines 1007-1049; DAG node `shulman_symmetric_3_18`):
a double functor preserves the canonical isomorphisms between companions. For `F : D → E` and two
companions `c = (f̂, ε, η)`, `c' = (f̂', ε', η')` of `f : A ⟶ B`, the image `F(θ_{f̂,f̂'})` of the square
`θ_{f̂,f̂'}` (over `(𝟙 (F A), 𝟙 (F B))`) is the square `θ_{F f̂, F f̂'}` of the companion structures
`c.map F`, `c'.map F` transported by `F` (Lemma 3.16).

**Proof** (the node's two steps; Shulman's three pastings, lines 1013-1049, "Using the axioms of a
pseudo double functor and the definition of the 2-morphisms in Lemma 3.16").

1. Unfold `θ_{f̂,f̂'} = l_{f̂}⁻¹` then `(η' ⊙ₘ ε)` then `r_{f̂'}` (`thetaHom`, the formula of Lemma 3.8).
   Since `F₁` is a functor on squares (`mapG_gcomp`), `F(θ) = F(l_{f̂}⁻¹)` then `F(η' ⊙ₘ ε)` then
   `F(r_{f̂'})`, and by the naturality of `F_⊙` in squares (`mapHcomp_naturality'` at the boundaries
   `(𝟙, F f, 𝟙)`), `F(η' ⊙ₘ ε) = F_⊙⁻¹` then `(F(η') ⊙ₘ F(ε))` then `F_⊙`, with `F_⊙` at `(U_A, f̂)` on the
   left and at `(f̂', U_B)` on the right: Shulman's second pasting (line 1024).
2. Unfold `θ_{F f̂, F f̂'} = l_{F f̂}⁻¹` then `((F_U` then `F(η')) ⊙ₘ (F(ε)` then `F_U⁻¹))` then `r_{F f̂'}`
   (`thetaHom` for `c.map F`, `c'.map F`, with `mapEta`, `mapEps`). By the interchange law
   (`hcompSq_vcomp`, after padding `F_U` then `F(η')` with `1` behind and `F(ε)` then `F_U⁻¹` with `1`
   in front), the middle is `(F_U ⊙ₘ 1)` then `(F(η') ⊙ₘ F(ε))` then `(1 ⊙ₘ F_U⁻¹)`. The unit axioms of
   the double functor identify the outer parts: `l_{F f̂}⁻¹` then `(F_U ⊙ₘ 1)` then `F_⊙ = F(l_{f̂}⁻¹)`,
   because `(F_U ⊙ₘ 1)` then `F_⊙` then `F(l_{f̂}) = l_{F f̂}` (`map_leftUnitor'`), and `(1 ⊙ₘ F_U⁻¹)` then
   `r_{F f̂'} = F_⊙` then `F(r_{f̂'})`, because `(1 ⊙ₘ F_U)` then `F_⊙` then `F(r_{f̂'}) = r_{F f̂'}`
   (`map_rightUnitor'`): Shulman's third pasting (line 1036). Hence `θ_{F f̂, F f̂'}` is the composite of
   step 1, i.e. `F(θ_{f̂,f̂'})`.

The Lean proof below is this computation in `gcomp` form: `hmid` is step 1 (the naturality of `F_⊙`),
`hR` the interchange of step 2, `hK1`, `hK2` the two unit axioms of `F` solved for the inverses, and the
assembly re-associates. `#print axioms`: `propext`, `Classical.choice`, `Quot.sound` only. -/
theorem map_theta :
    F.mapG (theta c c').hom = (theta (c.map F) (c'.map F)).hom := by
  -- Step 1: `F(η' ⊙ₘ ε) = F_⊙⁻¹` then `(F η' ⊙ₘ F ε)` then `F_⊙`, by the naturality of `F_⊙` in squares
  -- (Shulman's second pasting, line 1024).
  have hmid : F.mapG (hcompSq c'.η c.ε) =
      gcomp (F.mapHcomp (unit A) c.hat).inv
        (gcomp (hcompSq (F.mapSq c'.η (F.map_id A) rfl) (F.mapSq c.ε rfl (F.map_id B)))
          (F.mapHcomp c'.hat (unit B)).hom) := by
    have hn : gcomp (hcompSq (F.mapSq c'.η (F.map_id A) rfl) (F.mapSq c.ε rfl (F.map_id B)))
        (F.mapHcomp c'.hat (unit B)).hom =
        gcomp (F.mapHcomp (unit A) c.hat).hom (F.mapG (hcompSq c'.η c.ε)) :=
      F.mapHcomp_naturality' c'.η c.ε (F.map_id A) rfl (F.map_id B)
    rw [hn]
    exact ((F.mapHcomp (unit A) c.hat).inv_gcomp_hom_gcomp _).symm
  -- Step 2, the interchange: the transported squares padded with identities (as in
  -- `Companion.map_hcomp_eq`), so that `(F_U then F η') ⊙ₘ (F ε then F_U⁻¹)` splits into three layers.
  have hη : c'.mapEta F =
      vcomp (vcomp (F.mapUnit A).hom (F.mapSq c'.η (F.map_id A) rfl) (Category.id_comp (𝟙 _))
        (Category.id_comp (F.map f))) (idSq (F.mapHor c'.hat)) (Category.comp_id (𝟙 _))
        (Category.comp_id (F.map f)) :=
    (DoubleCategory.vcomp_id _).symm
  have hε : c.mapEps F =
      vcomp (vcomp (idSq (F.mapHor c.hat)) (F.mapSq c.ε rfl (F.map_id B))
        (Category.id_comp (F.map f)) (Category.id_comp (𝟙 _))) (F.mapUnit B).inv
        (Category.comp_id (F.map f)) (Category.id_comp (𝟙 _)) := by
    unfold mapEps
    rw [DoubleCategory.id_vcomp]
  have hR : hcompSq (c'.mapEta F) (c.mapEps F) =
      gcomp (gcomp (hcompSq (F.mapUnit A).hom (idSq (F.mapHor c.hat)))
        (hcompSq (F.mapSq c'.η (F.map_id A) rfl) (F.mapSq c.ε rfl (F.map_id B))))
        (hcompSq (idSq (F.mapHor c'.hat)) (F.mapUnit B).inv) := by
    rw [hη, hε, DoubleCategory.hcompSq_vcomp, DoubleCategory.hcompSq_vcomp]
  -- Step 2, the left unit axiom of `F` solved for the inverses:
  -- `l_{F f̂}⁻¹` then `(F_U ⊙ₘ 1) = F(l_{f̂}⁻¹)` then `F_⊙⁻¹` (Shulman's third pasting, line 1036).
  have hK1 : gcomp (leftUnitor (F.mapHor c.hat)).inv
        (hcompSq (F.mapUnit A).hom (idSq (F.mapHor c.hat))) =
      gcomp (F.mapG (leftUnitor c.hat).inv) (F.mapHcomp (unit A) c.hat).inv := by
    have hT : gcomp (hcompSq (F.mapUnit A).hom (idSq (F.mapHor c.hat)))
        ((F.mapHcomp (unit A) c.hat).trans (F.mapGlobularIso (leftUnitor c.hat))).hom =
        (leftUnitor (F.mapHor c.hat)).hom := F.map_leftUnitor' c.hat
    calc gcomp (leftUnitor (F.mapHor c.hat)).inv
          (hcompSq (F.mapUnit A).hom (idSq (F.mapHor c.hat)))
        = gcomp (leftUnitor (F.mapHor c.hat)).inv
            (gcomp (gcomp (hcompSq (F.mapUnit A).hom (idSq (F.mapHor c.hat)))
              ((F.mapHcomp (unit A) c.hat).trans (F.mapGlobularIso (leftUnitor c.hat))).hom)
              ((F.mapHcomp (unit A) c.hat).trans (F.mapGlobularIso (leftUnitor c.hat))).inv) := by
          rw [GlobularIso.gcomp_hom_gcomp_inv]
      _ = gcomp (leftUnitor (F.mapHor c.hat)).inv (gcomp (leftUnitor (F.mapHor c.hat)).hom
            ((F.mapHcomp (unit A) c.hat).trans (F.mapGlobularIso (leftUnitor c.hat))).inv) := by
          rw [hT]
      _ = ((F.mapHcomp (unit A) c.hat).trans (F.mapGlobularIso (leftUnitor c.hat))).inv :=
          (leftUnitor (F.mapHor c.hat)).inv_gcomp_hom_gcomp _
      _ = gcomp (F.mapG (leftUnitor c.hat).inv) (F.mapHcomp (unit A) c.hat).inv := rfl
  -- the right unit axiom of `F` solved for the inverse: `(1 ⊙ₘ F_U⁻¹)` then `r_{F f̂'} = F_⊙` then `F(r_{f̂'})`.
  have hK2 : gcomp (hcompSq (idSq (F.mapHor c'.hat)) (F.mapUnit B).inv)
        (rightUnitor (F.mapHor c'.hat)).hom =
      gcomp (F.mapHcomp c'.hat (unit B)).hom (F.mapG (rightUnitor c'.hat).hom) := by
    rw [← F.map_rightUnitor' c'.hat, ← gcomp_assoc, ← DoubleCategory.hcompSq_idSq_gcomp,
      (F.mapUnit B).inv_hom_id, DoubleCategory.hcompSq_id, id_gcomp]
  -- Assembly: both sides unfolded by the formula of Lemma 3.8, then re-associated.
  show F.mapG (gcomp (gcomp (leftUnitor c.hat).inv (hcompSq c'.η c.ε)) (rightUnitor c'.hat).hom) =
    gcomp (gcomp (leftUnitor (F.mapHor c.hat)).inv (hcompSq (c'.mapEta F) (c.mapEps F)))
      (rightUnitor (F.mapHor c'.hat)).hom
  rw [F.mapG_gcomp, F.mapG_gcomp, hmid, hR]
  simp only [gcomp_assoc]
  rw [hK2, ← gcomp_assoc (leftUnitor (F.mapHor c.hat)).inv, hK1, gcomp_assoc]

/-- Shulman, Lemma 3.18, as an equation of globular isomorphisms `F f̂ ≅ F f̂'`:
`F(θ_{f̂,f̂'}) = θ_{F f̂, F f̂'}` (`F.mapGlobularIso` of Lemma 3.8's isomorphism against Lemma 3.8's
isomorphism for the transported structures). From `map_theta` by `GlobularIso.ext`: a globular
isomorphism is determined by its forward square. -/
theorem mapGlobularIso_theta :
    F.mapGlobularIso (theta c c') = theta (c.map F) (c'.map F) :=
  GlobularIso.ext (map_theta F c c')

end Companion

end Cattrace.DoubleCategory
