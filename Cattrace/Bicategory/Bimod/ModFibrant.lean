import Cattrace.Bicategory.Bimod.ModDoubleCategory
import Cattrace.Bicategory.Bimod.BaseChange
import Cattrace.DoubleCategory.Fibrant

/-!
# The double category `Mod(C)` is fibrant

DAG node `lem_mod_double_category_fibrant`. Source: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Definition 3.1 (companion, conjoint, their
equations (3.2); lines 539-612), Definition 3.4 (fibrant, line 618), Examples 3.6 ("In `Mod`, the companion of a ring homomorphism
`f : A → B` is `B` regarded as an `A`-`B`-bimodule via `f` on the left, and dually for its conjoint"; `1004.0993.txt` line 424); the paper
`iterated_traces.tex` lines 2397-2406 ("The companions and conjoints are the base change objects"), its enriched analogue.

Let `C` be a monoidal category with coequalizers preserved by tensoring on either side. `Cattrace.Bimod.modDoubleCategoryFibrant :
Fibrant (Mon C)` (`Cattrace.DoubleCategory.Fibrant`, `def_fibrant_double_category`: chosen companion and conjoint for every vertical
1-morphism) over `Mod(C)` (`Cattrace.Bimod.modDoubleCategory`, `def_mod_double_category`): for a monoid homomorphism `f : A ⟶ B` of `Mon C`,
* the companion `f̂ := _A B_B = baseChangeLeft f.hom ∈ Bimod A B` (`Cattrace.Bicategory.Bimod.BaseChange`, `def_bimod_base_change`: object
  `B.X`, left action `(f.hom ▷ B.X) ≫ μ`, right action `μ`), with the squares `ε : f̂ → U_B` over `(f, 𝟙 B)` the identity `𝟙 B.X` (left
  equivariance over `f`: `(f ▷ B.X) ≫ μ = (f ⊗ₘ 𝟙) ≫ μ`, "f(a) b = f(a) · b") and `η : U_A → f̂` over `(𝟙 A, f)` the morphism `f.hom`
  (equivariances: `μ_A ≫ f = (f ⊗ₘ f) ≫ μ_B`, `IsMonHom.mul_hom`, read with the two actions of `f̂`: "f(a a') = f(a) f(a')");
* the conjoint `f̌ := _B B_A = baseChangeRight f.hom ∈ Bimod B A` (object `B.X`, left action `μ`, right action `(B.X ◁ f.hom) ≫ μ`), with
  `ε' : f̌ → U_B` over `(𝟙 B, f)` the identity and `η' : U_A → f̌` over `(f, 𝟙 A)` the morphism `f.hom`;
* (C1), (C1'): `η` then `ε` is `U_f`, the square `f.hom` over `(f, f)` (`Square.ext`: `f.hom ≫ 𝟙 = f.hom`);
* (C2): `η ⊙ ε : U_A ⊙ f̂ → f̂ ⊙ U_B` is `l_f̂` then `r_f̂⁻¹`, and (C2'): `ε' ⊙ η' : f̌ ⊙ U_A → U_B ⊙ f̌` is `r_f̌` then `l_f̌⁻¹`: equalities of
  morphisms out of the coequalizers `(U_A ⊙ f̂).X`, `(f̌ ⊙ U_A).X`, checked after the projection `π` (`coequalizer.hom_ext`): `π ≫ (η ⊙ ε) =
  (f ▷ B.X) ≫ π'` (`π_squareTensor`, `lem_bimod_square_tensor_descends`), `π ≫ l_f̂.hom = f̂.actLeft`, `π' ≫ r_f̂.hom = f̂.actRight`
  (G1's `π_leftUnitorBimod_hom_hom`, `π_rightUnitorBimod_hom_hom`, `lem_mod_double_category_constraints_natural`), and the identity
  `f̂.actLeft = (f ▷ B.X) ≫ f̂.actRight` of the base-change actions (definitional); on generators `a ⊗ b ↦ f(a) ⊗ b ↦ f(a) b` and
  `a ⊗ b ↦ f(a) b ↦ f(a) b ⊗ 1`, equal in `B ⊗_B B`. Dually for the conjoint with `f̌.actRight = (B.X ◁ f) ≫ f̌.actLeft`.
For `f = 𝟙 A` the companion and the conjoint are the regular bimodule (`baseChangeLeft_id`, `baseChangeRight_id`) with all four squares
the identity. For `C = ModuleCat k` this is the fibrancy of the double category of `k`-algebras, algebra maps, bimodules and equivariant
maps, which `thm_morita_symmetric_monoidal` uses through `shulman_symmetric_5_1`. Everything is proved; no `sorry`.

## Conventions
Composition is diagrammatic; `M ⊙ N = M.tensorBimod N` (Shulman's `N ⊙ M`); a square's boundary morphisms are morphisms of `Mon C` used
through `.hom`; `Companion.hcomp_eq` and `Conjoint.hcomp_eq` are stated with the unit isomorphisms as `Cattrace.DoubleCategory.Companion`
fixes them (Shulman's Remark 3.3).
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace Cattrace.Bimod

open Cattrace.DoubleCategory DoubleCategoryStruct

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable {A B : Mon C}

/-- **ε, the first companion square** (node step 3): `ε : f̂ → U_B` over `(f, 𝟙 B)` is the identity of `B.X`; left equivariance over `f`
is `(f ▷ B.X) ≫ μ = (f ⊗ₘ 𝟙) ≫ μ` ("f(a) b = f(a) · b"), right equivariance over `𝟙 B` is `μ ≫ 𝟙 = (𝟙 ⊗ₘ 𝟙) ≫ μ`. -/
def companionEps (f : A ⟶ B) : Square f (𝟙 B) (baseChangeLeft f.hom) (_root_.Bimod.regular B) where
  hom := 𝟙 B.X
  left_act_hom := by
    show (f.hom ▷ B.X ≫ MonObj.mul) ≫ 𝟙 B.X = (f.hom ⊗ₘ 𝟙 B.X) ≫ (MonObj.mul : B.X ⊗ B.X ⟶ B.X)
    rw [tensorHom_id, Category.comp_id]
  right_act_hom := by
    show (MonObj.mul : B.X ⊗ B.X ⟶ B.X) ≫ 𝟙 B.X = (𝟙 B.X ⊗ₘ 𝟙 B.X) ≫ MonObj.mul
    simp

/-- **η, the second companion square** (node step 4): `η : U_A → f̂` over `(𝟙 A, f)` is `f.hom`; both equivariances are
`μ_A ≫ f = (f ⊗ₘ f) ≫ μ_B` (`IsMonHom.mul_hom`) read with the two actions of `f̂` ("f(a a') = f(a) f(a')"). -/
def companionEta (f : A ⟶ B) : Square (𝟙 A) f (_root_.Bimod.regular A) (baseChangeLeft f.hom) where
  hom := f.hom
  left_act_hom := by
    show (MonObj.mul : A.X ⊗ A.X ⟶ A.X) ≫ f.hom = (𝟙 A.X ⊗ₘ f.hom) ≫ (f.hom ▷ B.X ≫ MonObj.mul)
    rw [id_tensorHom, ← Category.assoc, ← tensorHom_def']
    exact IsMonHom.mul_hom f.hom
  right_act_hom := by
    show (MonObj.mul : A.X ⊗ A.X ⟶ A.X) ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ MonObj.mul
    exact IsMonHom.mul_hom f.hom

/-- **ε', the first conjoint square** (node step 8): `ε' : f̌ → U_B` over `(𝟙 B, f)` is the identity of `B.X` ("b · a = b f(a)"). -/
def conjointEps (f : A ⟶ B) : Square (𝟙 B) f (baseChangeRight f.hom) (_root_.Bimod.regular B) where
  hom := 𝟙 B.X
  left_act_hom := by
    show (MonObj.mul : B.X ⊗ B.X ⟶ B.X) ≫ 𝟙 B.X = (𝟙 B.X ⊗ₘ 𝟙 B.X) ≫ MonObj.mul
    simp
  right_act_hom := by
    show (B.X ◁ f.hom ≫ MonObj.mul) ≫ 𝟙 B.X = (𝟙 B.X ⊗ₘ f.hom) ≫ (MonObj.mul : B.X ⊗ B.X ⟶ B.X)
    rw [id_tensorHom, Category.comp_id]

/-- **η', the second conjoint square** (node step 9): `η' : U_A → f̌` over `(f, 𝟙 A)` is `f.hom`; both equivariances are
`IsMonHom.mul_hom` read with the two actions of `f̌`. -/
def conjointEta (f : A ⟶ B) : Square f (𝟙 A) (_root_.Bimod.regular A) (baseChangeRight f.hom) where
  hom := f.hom
  left_act_hom := by
    show (MonObj.mul : A.X ⊗ A.X ⟶ A.X) ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ MonObj.mul
    exact IsMonHom.mul_hom f.hom
  right_act_hom := by
    show (MonObj.mul : A.X ⊗ A.X ⟶ A.X) ≫ f.hom = (f.hom ⊗ₘ 𝟙 A.X) ≫ (B.X ◁ f.hom ≫ MonObj.mul)
    rw [tensorHom_id, ← Category.assoc, ← tensorHom_def]
    exact IsMonHom.mul_hom f.hom

/-- **(C2) on the underlying morphisms** (node steps 6-7): `η ⊙ ε`, the map of coequalizers `(U_A ⊙ f̂).X → (f̂ ⊙ U_B).X` induced by
`η.hom ⊗ ε.hom = f ⊗ 𝟙`, is `l_f̂.hom ≫ r_f̂.inv` as a morphism of `C`. Proof: after the coequalizer projection `π` (`coequalizer.hom_ext`),
`π ≫ (η ⊙ ε) = (f ⊗ 𝟙) ≫ π'` (`π_squareTensor`), `π ≫ l_f̂.hom = f̂.actLeft` (`π_leftUnitorBimod_hom_hom`), and
`(f ⊗ 𝟙) ≫ π' = ((f ⊗ 𝟙) ≫ π' ≫ r_f̂.hom) ≫ r_f̂.inv = ((f ⊗ 𝟙) ≫ f̂.actRight) ≫ r_f̂.inv = f̂.actLeft ≫ r_f̂.inv`
(`π_rightUnitorBimod_hom_hom`, and `(f ⊗ 𝟙) ≫ f̂.actRight = (f ▷ B.X) ≫ μ = f̂.actLeft`, the identity of the base-change actions). On
generators: `a ⊗ b ↦ f(a) ⊗ b ↦ f(a) b` and `a ⊗ b ↦ f(a) b ↦ f(a) b ⊗ 1`, equal in `B ⊗_B B`. -/
theorem companion_hcomp_hom (f : A ⟶ B) :
    squareTensor (companionEta f).hom (companionEps f).hom (companionEta f).right_act_hom
        (companionEps f).left_act_hom =
      (_root_.Bimod.leftUnitorBimod (baseChangeLeft f.hom)).hom.hom ≫
        (_root_.Bimod.rightUnitorBimod (baseChangeLeft f.hom)).inv.hom := by
  apply coequalizer.hom_ext
  rw [π_squareTensor, ← Category.assoc, Square.π_leftUnitorBimod_hom_hom]
  have key : ((companionEta f).hom ⊗ₘ (companionEps f).hom) ≫ (baseChangeLeft f.hom).actRight =
      (baseChangeLeft f.hom).actLeft := by
    show (f.hom ⊗ₘ 𝟙 B.X) ≫ (MonObj.mul : B.X ⊗ B.X ⟶ B.X) = f.hom ▷ B.X ≫ MonObj.mul
    rw [tensorHom_id]
  conv_rhs => rw [← key, ← Square.π_rightUnitorBimod_hom_hom (baseChangeLeft f.hom)]
  rw [Category.assoc, Category.assoc, ← _root_.Bimod.comp_hom', Iso.hom_inv_id, _root_.Bimod.id_hom']
  erw [Category.comp_id]

/-- **(C2') on the underlying morphisms** (node steps 11-12), the mirror of `companion_hcomp_hom`: `ε' ⊙ η'`, induced by
`ε'.hom ⊗ η'.hom = 𝟙 ⊗ f`, is `r_f̌.hom ≫ l_f̌.inv`: after `π`, `(𝟙 ⊗ f) ≫ π' = ((𝟙 ⊗ f) ≫ π' ≫ l_f̌.hom) ≫ l_f̌.inv = ((𝟙 ⊗ f) ≫ f̌.actLeft) ≫ l_f̌.inv
= f̌.actRight ≫ l_f̌.inv` (`π_leftUnitorBimod_hom_hom`; `(𝟙 ⊗ f) ≫ μ = (B.X ◁ f) ≫ μ = f̌.actRight`), and `π ≫ r_f̌.hom = f̌.actRight`
(`π_rightUnitorBimod_hom_hom`). -/
theorem conjoint_hcomp_hom (f : A ⟶ B) :
    squareTensor (conjointEps f).hom (conjointEta f).hom (conjointEps f).right_act_hom
        (conjointEta f).left_act_hom =
      (_root_.Bimod.rightUnitorBimod (baseChangeRight f.hom)).hom.hom ≫
        (_root_.Bimod.leftUnitorBimod (baseChangeRight f.hom)).inv.hom := by
  apply coequalizer.hom_ext
  rw [π_squareTensor, ← Category.assoc, Square.π_rightUnitorBimod_hom_hom]
  have key : ((conjointEps f).hom ⊗ₘ (conjointEta f).hom) ≫ (baseChangeRight f.hom).actLeft =
      (baseChangeRight f.hom).actRight := by
    show (𝟙 B.X ⊗ₘ f.hom) ≫ (MonObj.mul : B.X ⊗ B.X ⟶ B.X) = B.X ◁ f.hom ≫ MonObj.mul
    rw [id_tensorHom]
  conv_rhs => rw [← key, ← Square.π_leftUnitorBimod_hom_hom (baseChangeRight f.hom)]
  rw [Category.assoc, Category.assoc, ← _root_.Bimod.comp_hom', Iso.hom_inv_id, _root_.Bimod.id_hom']
  erw [Category.comp_id]

/-- **The companion of a monoid homomorphism in `Mod(C)`** (Shulman Examples 3.6; node steps 2-7): `f̂ = _A B_B = baseChangeLeft f.hom`
with the squares `companionEps`, `companionEta`; (C1) by `Square.ext` (`f ≫ 𝟙 = f`), (C2) by `companion_hcomp_hom`. -/
noncomputable def modCompanion (f : A ⟶ B) : Companion (D₀ := Mon C) f where
  hat := ModHor.of (baseChangeLeft f.hom)
  ε := companionEps f
  η := companionEta f
  vcomp_eq := Square.ext (Category.comp_id f.hom)
  hcomp_eq := Square.ext (companion_hcomp_hom f)

/-- **The conjoint of a monoid homomorphism in `Mod(C)`** (Shulman Examples 3.6, "dually"; node steps 8-12): `f̌ = _B B_A =
baseChangeRight f.hom` with the squares `conjointEps`, `conjointEta`; (C1') by `Square.ext`, (C2') by `conjoint_hcomp_hom`. -/
noncomputable def modConjoint (f : A ⟶ B) : Conjoint (D₀ := Mon C) f where
  check := ModHor.of (baseChangeRight f.hom)
  ε' := conjointEps f
  η' := conjointEta f
  vcomp_eq := Square.ext (Category.comp_id f.hom)
  hcomp_eq := Square.ext (conjoint_hcomp_hom f)

/-- **`Mod(C)` is fibrant** (Shulman Definition 3.4, Examples 3.6; the paper's Lemma at `iterated_traces.tex` l. 2397 for its enriched
bimodules): every monoid homomorphism `f : A ⟶ B` has the companion `_A B_B` and the conjoint `_B B_A` (`modCompanion`, `modConjoint`). -/
noncomputable instance modDoubleCategoryFibrant : Fibrant (Mon C) where
  companion f := modCompanion f
  conjoint f := modConjoint f

end Cattrace.Bimod
