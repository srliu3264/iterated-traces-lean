import Cattrace.DoubleCategory.ThetaMap
import Cattrace.DoubleCategory.ProdTheta
import Cattrace.DoubleCategory.CompanionTensor

/-!
# Tensors of the canonical isomorphisms θ (Shulman's Lemma 3.19)

DAG node `shulman_symmetric_3_19`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Lemma 3.19
(`thm:theta-ten`, statement lines 1052-1057, proof lines 1059-1106): "Suppose that `D` is a monoidal
double category, that `f : A → B` has companions `f̂` and `f̂'`, and that `g : C → D` has companions `ĝ`
and `ĝ'`. Then `θ_{f̂,f̂'} ⊗ θ_{ĝ,ĝ'} = θ_{f̂ ⊗ ĝ, f̂' ⊗ ĝ'}`. — This follows from Lemma 3.18 in the same way
that Lemma 3.17 follows from Lemma 3.16." (Shulman's `D` for the target of `g` is `E` here, `D` being
the double category.)

The left side is the tensor of the monoidal category `D₁` on two globular squares, `tensorG`
(`Cattrace.DoubleCategory.Monoidal`), a square `f̂ ⊗ ĝ → f̂' ⊗ ĝ'` over `(𝟙 (A ⊗ C), 𝟙 (B ⊗ E))`
(through `𝟙 A ⊗ₘ 𝟙 C = 𝟙 (A ⊗ C)`). The right side is `θ` (Lemma 3.8, `Companion.theta`,
`Companion.thetaHom`) for the tensor companion structures of Lemma 3.17 on `f̂ ⊗ ĝ` and `f̂' ⊗ ĝ'`
(`Companion.tensor`, `Cattrace.DoubleCategory.CompanionTensor`), companions of `f ⊗ₘ g`.

## Proof, "the same way that Lemma 3.17 follows from Lemma 3.16" (the node's steps 1-5)

1. `⊗ : D × D → D` is a double functor with `F_U = u`, `F_⊙ = x`: `MonoidalDoubleCategory.tensorFunctor D₀`
   (`Cattrace.DoubleCategory.MonoidalPseudomonoid`), and on a pair of globular squares it is the tensor of
   `D₁`: `tensorFunctor_mapG : (tensorFunctor D₀).mapG α = tensorG α.1 α.2` (`rfl`).
2. A companion in `D × D` is a pair of companions: `Companion.prod c d` is a companion of `(f, g)`
   (`Cattrace.DoubleCategory.ProdCompanion`); likewise `c'.prod d'`.
3. `θ` in `D × D` is computed componentwise: `Companion.thetaHom_prod : thetaHom (c.prod d) (c'.prod d')
   = (thetaHom c c', thetaHom d d')` (`Cattrace.DoubleCategory.ProdTheta`, by the uniqueness clause of
   Lemma 3.8 in `D × D`).
4. The structures transported along `⊗` (Lemma 3.16, `Companion.map`) from the pair companions are the
   tensor structures of Lemma 3.17, by definition: `Companion.tensor c d := (c.prod d).map (tensorFunctor D₀)`
   (`Companion.tensor_eq_map`, `rfl`).
5. Lemma 3.18 (`Companion.map_theta`, `Cattrace.DoubleCategory.ThetaMap`) for `F = ⊗` and the two pair
   companions: `⊗(θ_{(f̂,ĝ),(f̂',ĝ')}) = θ_{⊗(f̂,ĝ), ⊗(f̂',ĝ')}`. By 1 and 3 the left side is
   `tensorG (thetaHom c c') (thetaHom d d') = θ_{f̂,f̂'} ⊗ θ_{ĝ,ĝ'}`; by 4 the right side is
   `thetaHom (c.tensor d) (c'.tensor d') = θ_{f̂ ⊗ ĝ, f̂' ⊗ ĝ'}`.

So `Companion.theta_tensor` is `map_theta (tensorFunctor D₀) (c.prod d) (c'.prod d')` with the two
rewrites `thetaHom_prod` and `tensorFunctor_mapG`; `Companion.theta_tensor_iso` is the bundled form
`(θ_{f̂,f̂'}).tensor (θ_{ĝ,ĝ'}) = θ_{f̂ ⊗ ĝ, f̂' ⊗ ĝ'}` (`GlobularIso.tensor`, `GlobularIso.ext`).

The node's last sentence (its step 6, not in Shulman): with Lemma 3.12's canonical companion
`U_A` of `1_A` (`Companion.unit A`, both squares `1_{U_A}`) and Lemma 3.10 (`thetaHom_self`,
`θ_{U_A,U_A} = 1_{U_A}`), `1_{U_A} ⊗ θ_{ĝ,ĝ'} = θ_{U_A ⊗ ĝ, U_A ⊗ ĝ'}` (`Companion.theta_unitTensor`) and
`θ_{f̂,f̂'} ⊗ 1_{U_C} = θ_{f̂ ⊗ U_C, f̂' ⊗ U_C}` (`Companion.theta_tensorUnit`), the right sides for the tensor
structures `Companion.unitTensor A d` on `U_A ⊗ ĝ` (a companion of `𝟙 A ⊗ₘ g`) and
`Companion.tensorUnit c C` on `f̂ ⊗ U_C` (a companion of `f ⊗ₘ 𝟙 C`): Stay's "`A ⊗ Γ`" and "`Γ ⊗ C`" of a
`θ` are `θ`'s (used by `lem_theta_tensorator`, `lem_theta_assoc`, `shulman_symmetric_5_1`).

Everything here is proved; the module has no `sorry`, and `#print axioms` of the four theorems gives
`propext`, `Classical.choice`, `Quot.sound` only (checked 2026-11-12 with `tools/lean_file.sh` on a
scratch copy). Shulman's commented-out direct proof (lines 1060-1107, four pastings from the naturality
of `x`, `u` and the axioms (4b), (4c)) is not followed.

Mathlib (v4.35.0) has no double categories and no companions (the searches recorded in the node and in
`def_companion`, `def_double_category`); nothing here is in Mathlib.

Conventions are those of `Basic`, `Companion`, `Monoidal`, `CompanionTensor`: `M ⊗ₕ N` the tensor of
horizontal 1-cells, `tensorG α β` the tensor of globular squares, `idSq M = 1_M`, `unit A = U_A`.
-/

universe w v' v u

open CategoryTheory
open scoped MonoidalCategory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct MonoidalDoubleCategory

variable {D₀ : Type u} [Category.{v} D₀] [MonoidalCategory D₀] [DoubleCategory.{w, v'} D₀]
  [MonoidalDoubleCategory.{w, v'} D₀]

namespace Companion

variable {A B C E : D₀} {f : A ⟶ B} {g : C ⟶ E}

/-- **Shulman's Lemma 3.19** (`thm:theta-ten`, lines 1052-1057; node `shulman_symmetric_3_19`), as
squares: for companions `c = f̂`, `c' = f̂'` of `f : A ⟶ B` and `d = ĝ`, `d' = ĝ'` of `g : C ⟶ E` in a
monoidal double category, `θ_{f̂,f̂'} ⊗ θ_{ĝ,ĝ'} = θ_{f̂ ⊗ ĝ, f̂' ⊗ ĝ'}`: the tensor (`tensorG`, the tensor of
`D₁` on globular squares, over `(𝟙 (A ⊗ C), 𝟙 (B ⊗ E))`) of the two canonical squares of Lemma 3.8 is the
canonical square between the tensor companion structures of Lemma 3.17 (`Companion.tensor`) on `f̂ ⊗ ĝ`
and `f̂' ⊗ ĝ'`.

**Proof** (Shulman, line 1059: "This follows from Lemma 3.18 in the same way that Lemma 3.17 follows
from Lemma 3.16"). Lemma 3.18 (`map_theta`) for the double functor `⊗ : D × D → D` (`tensorFunctor D₀`)
and the pair companions `(f̂, ĝ) = c.prod d`, `(f̂', ĝ') = c'.prod d'` of `(f, g)` in `D × D` says
`⊗(θ_{(f̂,ĝ),(f̂',ĝ')}) = θ_{⊗(f̂,ĝ), ⊗(f̂',ĝ')}` for the transported structures of Lemma 3.16. On the left,
`θ` in `D × D` is the pair `(θ_{f̂,f̂'}, θ_{ĝ,ĝ'})` (`thetaHom_prod`, Lemma 3.8's uniqueness in `D × D`)
and `⊗` on a pair of globular squares is their tensor (`tensorFunctor_mapG`); on the right, the transported
structures are by definition the tensor structures of Lemma 3.17 (`tensor_eq_map`, `rfl`). -/
theorem theta_tensor (c c' : Companion f) (d d' : Companion g) :
    tensorG (thetaHom c c') (thetaHom d d') = thetaHom (c.tensor d) (c'.tensor d') := by
  have h := map_theta (tensorFunctor D₀) (Companion.prod (g := ((f, g) : (A, C) ⟶ (B, E))) c d)
    (Companion.prod (g := ((f, g) : (A, C) ⟶ (B, E))) c' d')
  change (tensorFunctor D₀).mapG (thetaHom (Companion.prod (g := ((f, g) : (A, C) ⟶ (B, E))) c d)
      (Companion.prod (g := ((f, g) : (A, C) ⟶ (B, E))) c' d')) =
    thetaHom (c.tensor d) (c'.tensor d') at h
  rw [thetaHom_prod, tensorFunctor_mapG] at h
  exact h

/-- Shulman's Lemma 3.19 as an equation of globular isomorphisms `f̂ ⊗ ĝ ≅ f̂' ⊗ ĝ'`:
`θ_{f̂,f̂'} ⊗ θ_{ĝ,ĝ'} = θ_{f̂ ⊗ ĝ, f̂' ⊗ ĝ'}` with the tensor `GlobularIso.tensor` of Lemma 3.8's isomorphisms
(`Companion.theta`) against Lemma 3.8's isomorphism for the tensor structures. From `theta_tensor` by
`GlobularIso.ext`: a globular isomorphism is determined by its forward square. -/
theorem theta_tensor_iso (c c' : Companion f) (d d' : Companion g) :
    (theta c c').tensor (theta d d') = theta (c.tensor d) (c'.tensor d') :=
  GlobularIso.ext (theta_tensor c c' d d')

/-- The node's last sentence, first half (Stay's "`A ⊗ Γ`" of a `θ` is a `θ`): for companions `d = ĝ`,
`d' = ĝ'` of `g : C ⟶ E`, `1_{U_A} ⊗ θ_{ĝ,ĝ'} = θ_{U_A ⊗ ĝ, U_A ⊗ ĝ'}`, the right side for the tensor
structures of Lemma 3.17 on `U_A ⊗ ĝ` and `U_A ⊗ ĝ'` as companions of `𝟙 A ⊗ₘ g`
(`Companion.unitTensor A d = (Companion.unit A).tensor d`, with squares `(1_{U_A} ⊗ ε_g)` then `u⁻¹` and
`u` then `(1_{U_A} ⊗ η_g)`).

**Proof.** Lemma 3.19 (`theta_tensor`) with `f = 𝟙 A` and `f̂ = f̂' = U_A`, Lemma 3.12's canonical
companion structure `(1_{U_A}, 1_{U_A})` of `1_A` (`Companion.unit A`, `CompanionUnit`), gives
`θ_{U_A,U_A} ⊗ θ_{ĝ,ĝ'} = θ_{U_A ⊗ ĝ, U_A ⊗ ĝ'}`, and `θ_{U_A,U_A} = 1_{U_A}` by Lemma 3.10 (`thetaHom_self`). -/
theorem theta_unitTensor (A : D₀) (d d' : Companion g) :
    tensorG (idSq (DoubleCategoryStruct.unit A)) (thetaHom d d') =
      thetaHom (unitTensor A d) (unitTensor A d') := by
  have h := theta_tensor (Companion.unit A) (Companion.unit A) d d'
  rw [thetaHom_self] at h
  exact h

/-- The node's last sentence, second half (Stay's "`Γ ⊗ C`" of a `θ` is a `θ`): for companions `c = f̂`,
`c' = f̂'` of `f : A ⟶ B`, `θ_{f̂,f̂'} ⊗ 1_{U_C} = θ_{f̂ ⊗ U_C, f̂' ⊗ U_C}`, the right side for the tensor
structures of Lemma 3.17 on `f̂ ⊗ U_C` and `f̂' ⊗ U_C` as companions of `f ⊗ₘ 𝟙 C`
(`Companion.tensorUnit c C = c.tensor (Companion.unit C)`).

**Proof.** Lemma 3.19 (`theta_tensor`) with `g = 𝟙 C` and `ĝ = ĝ' = U_C` (Lemma 3.12's structure
`Companion.unit C`), and `θ_{U_C,U_C} = 1_{U_C}` by Lemma 3.10 (`thetaHom_self`). -/
theorem theta_tensorUnit (c c' : Companion f) (C : D₀) :
    tensorG (thetaHom c c') (idSq (DoubleCategoryStruct.unit C)) =
      thetaHom (tensorUnit c C) (tensorUnit c' C) := by
  have h := theta_tensor c c' (Companion.unit C) (Companion.unit C)
  rw [thetaHom_self] at h
  exact h

end Companion

end Cattrace.DoubleCategory
