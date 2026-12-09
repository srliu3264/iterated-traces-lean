import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Tensoring preserves colimits in `ModuleCat k`, at the size `Bimod.monBicategory` asks for

The two instances that Mathlib's bicategory of bimodules `Bimod.monBicategory` (and the library's
double category `Mod(C)`, `Cattrace.Bicategory.Bimod.ModDoubleCategory`) need on `C = ModuleCat k`
besides `HasCoequalizers (ModuleCat k)` (Mathlib): `PreservesColimitsOfSize.{0, 0} (tensorLeft X)`,
from `MonoidalClosed (ModuleCat k)` (`tensorLeft X ⊣ ihom X`), and
`PreservesColimitsOfSize.{0, 0} (tensorRight X)`, from the symmetry
(`BraidedCategory.tensorLeftIsoTensorRight`). Split off from `Cattrace.Bicategory.Morita` by the
change record `coord/changes/morita_carrier.md`, so that `Mod_alg(k)` (node
`def_mod_alg_double_category`) can use them without importing the Morita module, which in turn is
built on `Mod_alg(k)`. DAG: part of `def_morita_bicategory`'s Lean (its `lean.parts`); nodes
`mathlib_bimod_bicategory`, `def_mod_alg_double_category` use them.
-/

universe u

open CategoryTheory MonoidalCategory Limits

namespace Cattrace.Bimod

variable {k : Type u} [CommRing k]

/-- Tensoring on the left preserves (small) colimits in `ModuleCat k`, since `ModuleCat k` is
monoidal closed (`tensorLeft X ⊣ ihom X`); the size `{0, 0}` is the one `Bimod.monBicategory` asks
for. -/
instance moduleCat_tensorLeft_preservesColimitsOfSize_zero (X : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  preservesSmallestColimits_of_preservesColimits (tensorLeft X)

/-- Tensoring on the right preserves (small) colimits in `ModuleCat k`: by the symmetry,
`tensorRight X ≅ tensorLeft X` (`tensorLeftIsoTensorRight`). -/
instance moduleCat_tensorRight_preservesColimitsOfSize_zero (X : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

end Cattrace.Bimod
