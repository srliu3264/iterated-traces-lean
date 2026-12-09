import Cattrace.Bicategory.Monoidal.Braided
import Cattrace.Bicategory.Monoidal.Sylleptic
import Cattrace.Bicategory.Monoidal.Symmetric
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence
import Cattrace.Bicategory.StrongTransWhisker
import Cattrace.Bicategory.Functor.Prod
import Cattrace.Bicategory.NaturalTransformation.Prod
import Cattrace.Bicategory.StrongTransWhiskerModification
import Cattrace.Bicategory.PostcompConstraints
import Cattrace.Bicategory.StrongTransInterchanger
import Cattrace.Bicategory.StrongTransNaturalityComposite
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor

/-!
# The three-block braiding cells `Ξ`, `Ξ'`

DAG node `lem_three_block_braiding_modification` (the agent's statement, for
`lem_shadow_three_block_swaps_compose`, a residue of Figure `fig:shadow_isomorphism_assoc`, Campbell–Ponto
`literature/iterated_traces-src/iterated_traces.tex` line 1111, PDF Figure 6.14 p. 21; no document states it;
the 1-categorical identity it lifts is `c_{Y,ZX} ; c_{Z,XY} = c_{YZ,X} ; (X ⊗ (c_{Y,Z} ; c_{Z,Y}))`, Joyal–Street;
Mathlib `BraidedCategory.hexagon_forward`, `braiding_naturality`, `SymmetricCategory.symmetry`).

Let `B` be a sylleptic monoidal bicategory (`Cattrace.SyllepticMonoidalBicategoryStruct`: braided with the
syllepsis `ν_{X,Y} = syllepsis X Y : b_{X,Y} ⊙ b_{Y,X} ≅ 𝟙 (X ⊗ Y)` and its modification axiom; the node says
symmetric, `Cattrace.SymmetricMonoidalBicategory`, which is a case: the symmetry axiom and the two sylleptic
axioms are not used). For 0-cells `X, Y, Z` the two 1-cells `Y ⊗ (Z ⊗ X) → (X ⊗ Y) ⊗ Z`

* `Λ_{X,Y,Z} := b_{Y,Z⊗X} ⊙ a_{Z,X,Y} ⊙ b_{Z,X⊗Y}` (`threeBlockSrc`: `Y` past `(Z, X)`, then `Z` past `(X, Y)`),
* `Ρ_{X,Y,Z} := a^•_{Y,Z,X} ⊙ b_{Y⊗Z,X} ⊙ a^•_{X,Y,Z}` (`threeBlockTgt`: `X` past `(Y, Z)`)

realize the same permutation of the three blocks, their braids differing by a full twist of `Y` and `Z`; the
three-block braiding cell `Ξ_{X,Y,Z} : Λ ⇒ Ρ` (`threeBlockXiIso`, `threeBlockXi`) is the composite of the
node's five steps (x1)-(x5), every factor a landed term (listed in its docstring), the associators and
unitors of `B` inserted by `≪⊗≫`. The mirror cell `Ξ'_{X,Y,Z} : Λ' ⇒ Ρ'` (`threeBlockXiIso'`, `threeBlockXi'`),
between `Λ'_{X,Y,Z} := b_{Z⊗X,Y} ⊙ a^•_{Y,Z,X} ⊙ b_{Y⊗Z,X}` and `Ρ'_{X,Y,Z} := a_{Z,X,Y} ⊙ b_{Z,X⊗Y} ⊙ a_{X,Y,Z}`
(1-cells `(Z ⊗ X) ⊗ Y → X ⊗ (Y ⊗ Z)`), is the same composite read through the mirror dictionary (tensor
factors reversed, `a ↔ a^•`, `R ↔ S`, `b_{X,Y} ↔ b_{Y,X}`).

The node's CLAIM: `Ξ` and `Ξ'` are invertible 2-cells (here by construction: isomorphisms glued from
isomorphisms), and the families `(Ξ_{X,Y,Z})`, `(Ξ'_{X,Y,Z})` are invertible modifications between the
pseudonatural transformations `B³ → B` whose components they connect (`Λ, Ρ : [(Y,Z,X) ↦ Y ⊗ (Z ⊗ X)] ⇒
[(Y,Z,X) ↦ (X ⊗ Y) ⊗ Z]` and `Λ', Ρ'`, vertical composites of the braiding and associator transformations
pre-whiskered by permutation and tensor pseudofunctors). As in `Cattrace.Bicategory.Monoidal.Basic` and
`Braided`, the modification axiom is stated componentwise, against the naturality isomorphisms of the
composite transformations written out with `compNat` (`threeBlockSrcNat`, `threeBlockTgtNat` and their
mirrors): `threeBlockXi_naturality`, `threeBlockXi'_naturality`, proved factor by factor in the componentwise
calculus `IsModif` of `Cattrace.Bicategory.ComponentModification` (section `ModificationLemmas` below for the
axioms of the factors; the chains are glued by `IsModif.bicategoricalIsoComp` and their junctions closed by
the `bicategory` tactic).

## Conventions

As in `Cattrace.Bicategory.Monoidal.Braided`: composition is diagrammatic (`f ≫ g` is the node's `f ⊙ g`);
`X ⊗ Y`, `f ⊗ₘ g`, `X ⊗ f := 𝟙 X ⊗ₘ f`; `a = assoc`, `a^• = assocInv`, `η_a = assocUnit : 𝟙 ≅ a ⊙ a^•`,
`ε_a = assocCounit : a^• ⊙ a ≅ 𝟙`; `b = braid`, `b_{(f,g)} = braidNat f g : (f ⊗ g) ⊙ b_{X',Y'} ≅ b_{X,Y} ⊙ (g ⊗ f)`;
`R = hexR`, `S = hexS` (the hexagon modifications, `def_braided_monoidal_bicategory` (2)), `R_1 = hexRVar₁`
(their variation (V1) along the first `a` and (V3) along the last `a`), and `S_1 = hexSVar₁` (from `Cattrace.Bicategory.Monoidal.Braided`,
the mirror of `hexRVar₁`: the variation of `S` along its two `a^•` edges); `χ = tensor.mapComp`, `ι = tensor.mapId`;
the cancellation `(X ⊗ b_{Y,Z}) ⊙ (X ⊗ b_{Z,Y}) ≅ 𝟙` through `χ⁻¹`, `l°_{U_X} ⊗ ν_{Y,Z}` and `ι` is the landed
`whiskerLeftEquivCounit X ν` (its mirror `whiskerRightEquivCounit ν Z`), which applies `χ⁻¹`, then `λ_ (𝟙 X)`
inside `⊗`, then `𝟙 ⊗ ν`, then `ι` — the node's `(l°_{U_X} ⊗ ν_{Y,Z})` taken in two steps, equal to it by the
functoriality of `⊗` on 2-cells. The structural 2-cells of `B` the node suppresses are inserted by `≪⊗≫`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section SVariation

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

end SVariation

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

section OneCells

/-- `Λ_{X,Y,Z} := b_{Y,Z⊗X} ⊙ a_{Z,X,Y} ⊙ b_{Z,X⊗Y} : Y ⊗ (Z ⊗ X) → (X ⊗ Y) ⊗ Z`, the component at `(Y, Z, X)`
of the transformation `(b ∘ (π_1, [ZX])) ⊙ (a ∘ (π_2, π_3, π_1)) ⊙ (b ∘ (π_2, [XY]))` (node, DEFINITION and
step 1): `Y` past `(Z, X)`, then `Z` past `(X, Y)`. -/
abbrev threeBlockSrc (X Y Z : B) : Y ⊗ (Z ⊗ X) ⟶ (X ⊗ Y) ⊗ Z :=
  braid Y (Z ⊗ X) ≫ assoc Z X Y ≫ braid Z (X ⊗ Y)

/-- `Ρ_{X,Y,Z} := a^•_{Y,Z,X} ⊙ b_{Y⊗Z,X} ⊙ a^•_{X,Y,Z} : Y ⊗ (Z ⊗ X) → (X ⊗ Y) ⊗ Z`, the component of
`(a^• ∘ (π_1, π_2, π_3)) ⊙ (b ∘ ([YZ], π_3)) ⊙ (a^• ∘ (π_3, π_1, π_2))`: `X` past `(Y, Z)`. -/
abbrev threeBlockTgt (X Y Z : B) : Y ⊗ (Z ⊗ X) ⟶ (X ⊗ Y) ⊗ Z :=
  assocInv Y Z X ≫ braid (Y ⊗ Z) X ≫ assocInv X Y Z

/-- `Λ'_{X,Y,Z} := b_{Z⊗X,Y} ⊙ a^•_{Y,Z,X} ⊙ b_{Y⊗Z,X} : (Z ⊗ X) ⊗ Y → X ⊗ (Y ⊗ Z)` (the mirror of `Λ`: `(Z, X)` past
`Y`, then `(Y, Z)` past `X`). -/
abbrev threeBlockSrc' (X Y Z : B) : (Z ⊗ X) ⊗ Y ⟶ X ⊗ (Y ⊗ Z) :=
  braid (Z ⊗ X) Y ≫ assocInv Y Z X ≫ braid (Y ⊗ Z) X

/-- `Ρ'_{X,Y,Z} := a_{Z,X,Y} ⊙ b_{Z,X⊗Y} ⊙ a_{X,Y,Z} : (Z ⊗ X) ⊗ Y → X ⊗ (Y ⊗ Z)` (the mirror of `Ρ`: `Z` past
`(X, Y)`). -/
abbrev threeBlockTgt' (X Y Z : B) : (Z ⊗ X) ⊗ Y ⟶ X ⊗ (Y ⊗ Z) :=
  assoc Z X Y ≫ braid Z (X ⊗ Y) ≫ assoc X Y Z

end OneCells

section Xi

variable (X Y Z : B)

/-- The three-block braiding cell `Ξ_{X,Y,Z} : Λ_{X,Y,Z} ≅ Ρ_{X,Y,Z}` (DAG node
`lem_three_block_braiding_modification`, DEFINITION, (x1)-(x5); proof steps 2-6 name the modification each
factor is a component of), the composite of

* (x1) `R_1(Y,Z,X) = hexRVar₁ Y Z X` on the first factor: `b_{Y,ZX} ⇒ a^•_{Y,Z,X} ⊙ (b_{Y,Z} ⊗ X) ⊙ a_{Z,Y,X} ⊙
  (Z ⊗ b_{Y,X}) ⊙ a^•_{Z,X,Y}` (the variation of the hexagon modification `R`, step 2), then
  `ε_{a,(Z,X,Y)} = assocCounit Z X Y` cancelling `a^•_{Z,X,Y} ⊙ a_{Z,X,Y}`;
* (x2) `R_1(Z,X,Y) = hexRVar₁ Z X Y` on the last factor: `b_{Z,XY} ⇒ a^•_{Z,X,Y} ⊙ (b_{Z,X} ⊗ Y) ⊙ a_{X,Z,Y} ⊙
  (X ⊗ b_{Z,Y}) ⊙ a^•_{X,Y,Z}` (step 3);
* (x3) `S⁻¹_{Z,Y,X} = (hexS Z Y X).symm` on the block `(Z ⊗ b_{Y,X}) ⊙ a^•_{Z,X,Y} ⊙ (b_{Z,X} ⊗ Y)`, giving
  `a^•_{Z,Y,X} ⊙ b_{ZY,X} ⊙ a^•_{X,Z,Y}`, then `η⁻¹_{a,(Z,Y,X)} = (assocUnit Z Y X).symm` cancelling
  `a_{Z,Y,X} ⊙ a^•_{Z,Y,X}` and `ε_{a,(X,Z,Y)} = assocCounit X Z Y` cancelling `a^•_{X,Z,Y} ⊙ a_{X,Z,Y}` (step 4);
* (x4) the pseudonaturality 2-cell `b_{(b_{Y,Z}, U_X)} = braidNat (braid Y Z) (𝟙 X) : (b_{Y,Z} ⊗ U_X) ⊙ b_{ZY,X} ⇒
  b_{YZ,X} ⊙ (U_X ⊗ b_{Y,Z})` (the interchanger of `b` with `b × 1`, step 5);
* (x5) `χ⁻¹_{(U_X,b_{Y,Z}),(U_X,b_{Z,Y})}`, `l°_{U_X} ⊗ ν_{Y,Z}` and `ι_{X,Y⊗Z}` cancelling `(X ⊗ b_{Y,Z}) ⊙ (X ⊗ b_{Z,Y})`:
  `whiskerLeftEquivCounit X (syllepsis Y Z)` (step 6; the only place where the syllepsis enters), then the
  unitor of `⊙`.

Between the factors `≪⊗≫` inserts the associators and unitors of `B`. Invertible by construction (every
factor is an `Iso`), which is the first half of the node's CLAIM (step 7). -/
def threeBlockXiIso : threeBlockSrc X Y Z ≅ threeBlockTgt X Y Z :=
  Iso.refl _ ≪⊗≫
  -- (x1) R_1(Y,Z,X) on the first factor
  whiskerRightIso (hexRVar₁ Y Z X) (assoc Z X Y ≫ braid Z (X ⊗ Y)) ≪⊗≫
  -- ε_{a,(Z,X,Y)}
  whiskerLeftIso (assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X))
    (whiskerRightIso (assocCounit Z X Y) (braid Z (X ⊗ Y))) ≪⊗≫
  -- (x2) R_1(Z,X,Y) on the last factor
  whiskerLeftIso (assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X))
    (hexRVar₁ Z X Y) ≪⊗≫
  -- (x3) S⁻¹_{Z,Y,X}
  whiskerLeftIso (assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X)
    (whiskerRightIso (hexS Z Y X).symm
      (assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z)) ≪⊗≫
  -- η⁻¹_{a,(Z,Y,X)}
  whiskerLeftIso (assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X))
    (whiskerRightIso (assocUnit Z Y X).symm
      (braid (Z ⊗ Y) X ≫ assocInv X Z Y ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z)) ≪⊗≫
  -- ε_{a,(X,Z,Y)}
  whiskerLeftIso (assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫ braid (Z ⊗ Y) X)
    (whiskerRightIso (assocCounit X Z Y) ((𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z)) ≪⊗≫
  -- (x4) b_{(b_{Y,Z}, U_X)}
  whiskerLeftIso (assocInv Y Z X)
    (whiskerRightIso (braidNat (braid Y Z) (𝟙 X)) ((𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z)) ≪⊗≫
  -- (x5) χ⁻¹, l° ⊗ ν_{Y,Z}, ι
  whiskerLeftIso (assocInv Y Z X ≫ braid (Y ⊗ Z) X)
    (whiskerRightIso (whiskerLeftEquivCounit X (syllepsis Y Z)) (assocInv X Y Z)) ≪⊗≫
  Iso.refl _

/-- The 2-cell `Ξ_{X,Y,Z} : Λ_{X,Y,Z} ⇒ Ρ_{X,Y,Z}` of the node, the `hom` of `threeBlockXiIso X Y Z`. -/
abbrev threeBlockXi : threeBlockSrc X Y Z ⟶ threeBlockTgt X Y Z :=
  (threeBlockXiIso X Y Z).hom

/-- `Ξ_{X,Y,Z}` is invertible (the node's CLAIM, first half), with inverse `(threeBlockXiIso X Y Z).inv`. -/
instance threeBlockXi_isIso : IsIso (threeBlockXi X Y Z) :=
  Iso.isIso_hom (threeBlockXiIso X Y Z)

/-- The mirror cell `Ξ'_{X,Y,Z} : Λ'_{X,Y,Z} ≅ Ρ'_{X,Y,Z}` (DAG node `lem_three_block_braiding_modification`,
DEFINITION, the mirror composite; step 8): the composite (x1)-(x5) read through the mirror dictionary (tensor
factors reversed, `a ↔ a^•`, `R ↔ S`, `b_{X,Y} ↔ b_{Y,X}`):

* (x1') `S_1(Z,X,Y) = hexSVar₁ Z X Y` opening `b_{ZX,Y}`: `b_{ZX,Y} ⇒ a_{Z,X,Y} ⊙ (Z ⊗ b_{X,Y}) ⊙ a^•_{Z,Y,X} ⊙
  (b_{Z,Y} ⊗ X) ⊙ a_{Y,Z,X}`, then `η⁻¹_{a,(Y,Z,X)} = (assocUnit Y Z X).symm` cancelling `a_{Y,Z,X} ⊙ a^•_{Y,Z,X}`;
* (x2') `S_1(Y,Z,X) = hexSVar₁ Y Z X` opening `b_{YZ,X}`: `b_{YZ,X} ⇒ a_{Y,Z,X} ⊙ (Y ⊗ b_{Z,X}) ⊙ a^•_{Y,X,Z} ⊙
  (b_{Y,X} ⊗ Z) ⊙ a_{X,Y,Z}`;
* (x3') `R⁻¹_{Z,Y,X} = (hexR Z Y X).symm` merging `(b_{Z,Y} ⊗ X) ⊙ a_{Y,Z,X} ⊙ (Y ⊗ b_{Z,X})` into
  `a_{Z,Y,X} ⊙ b_{Z,YX} ⊙ a_{Y,X,Z}`, then `ε_{a,(Z,Y,X)} = assocCounit Z Y X` and `η⁻¹_{a,(Y,X,Z)} =
  (assocUnit Y X Z).symm` cancelling `a^•_{Z,Y,X} ⊙ a_{Z,Y,X}` and `a_{Y,X,Z} ⊙ a^•_{Y,X,Z}`;
* (x4') the pseudonaturality 2-cell `b_{(U_Z, b_{X,Y})} = braidNat (𝟙 Z) (braid X Y) : (U_Z ⊗ b_{X,Y}) ⊙ b_{Z,YX} ⇒
  b_{Z,XY} ⊙ (b_{X,Y} ⊗ U_Z)`;
* (x5') `χ⁻¹`, `ν_{X,Y} ⊗ r°_{U_Z}`, `ι_{X⊗Y,Z}` cancelling `(b_{X,Y} ⊗ Z) ⊙ (b_{Y,X} ⊗ Z)`:
  `whiskerRightEquivCounit (syllepsis X Y) Z` (written with `λ_ (𝟙 Z) = ρ_ (𝟙 Z)`, `unitors_equal`), then the
  unitor of `⊙`.

Invertible by construction. -/
def threeBlockXiIso' : threeBlockSrc' X Y Z ≅ threeBlockTgt' X Y Z :=
  Iso.refl _ ≪⊗≫
  -- (x1') S_1(Z,X,Y) on the first factor
  whiskerRightIso (hexSVar₁ Z X Y) (assocInv Y Z X ≫ braid (Y ⊗ Z) X) ≪⊗≫
  -- η⁻¹_{a,(Y,Z,X)}
  whiskerLeftIso (assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X))
    (whiskerRightIso (assocUnit Y Z X).symm (braid (Y ⊗ Z) X)) ≪⊗≫
  -- (x2') S_1(Y,Z,X) on the last factor
  whiskerLeftIso (assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X))
    (hexSVar₁ Y Z X) ≪⊗≫
  -- (x3') R⁻¹_{Z,Y,X}
  whiskerLeftIso (assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)
    (whiskerRightIso (hexR Z Y X).symm
      (assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z)) ≪⊗≫
  -- ε_{a,(Z,Y,X)}
  whiskerLeftIso (assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y))
    (whiskerRightIso (assocCounit Z Y X)
      (braid Z (Y ⊗ X) ≫ assoc Y X Z ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z)) ≪⊗≫
  -- η⁻¹_{a,(Y,X,Z)}
  whiskerLeftIso (assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ braid Z (Y ⊗ X))
    (whiskerRightIso (assocUnit Y X Z).symm ((braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z)) ≪⊗≫
  -- (x4') b_{(U_Z, b_{X,Y})}
  whiskerLeftIso (assoc Z X Y)
    (whiskerRightIso (braidNat (𝟙 Z) (braid X Y)) ((braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z)) ≪⊗≫
  -- (x5') χ⁻¹, ν_{X,Y} ⊗ r°, ι
  whiskerLeftIso (assoc Z X Y ≫ braid Z (X ⊗ Y))
    (whiskerRightIso (whiskerRightEquivCounit (syllepsis X Y) Z) (assoc X Y Z)) ≪⊗≫
  Iso.refl _

/-- The 2-cell `Ξ'_{X,Y,Z} : Λ'_{X,Y,Z} ⇒ Ρ'_{X,Y,Z}` of the node, the `hom` of `threeBlockXiIso' X Y Z`. -/
abbrev threeBlockXi' : threeBlockSrc' X Y Z ⟶ threeBlockTgt' X Y Z :=
  (threeBlockXiIso' X Y Z).hom

/-- `Ξ'_{X,Y,Z}` is invertible, with inverse `(threeBlockXiIso' X Y Z).inv`. -/
instance threeBlockXi'_isIso : IsIso (threeBlockXi' X Y Z) :=
  Iso.isIso_hom (threeBlockXiIso' X Y Z)

end Xi

section ModificationLemmas

/-! ### The modification axioms of the factors of `Ξ`, `Ξ'`

Every factor of `threeBlockXiIso` and `threeBlockXiIso'` is the component of a modification, and its axiom at
a 1-cell `(f, g, h)` is an `IsModif` fact of `Cattrace.Bicategory.ComponentModification`: `assocUnit_isModif`,
`assocCounit_isModif`, `hexR_isModif`, `hexS_isModif`, `braidNat_interchange`
(`Cattrace.Bicategory.Monoidal.ModificationAxioms`), the hexagon variations `hexRVar₁_isModif`,
`hexSVar₁_isModif` (G2's `Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor`), and the three facts below
for the syllepsis; those of the cancellation cells `whiskerLeftEquivCounit`, `whiskerRightEquivCounit`
(`whiskerLeftEquivCounit_isModif`, `whiskerRightEquivCounit_isModif`, the counit twins of `whiskerLeftEquivUnit_isModif`,
`whiskerRightEquivUnit_isModif`) are in `Cattrace.Bicategory.Monoidal.ModificationAxioms`, under `[MonoidalBicategory B]`. -/

section Counits

variable {X X' Y Y' : B}

/-- The modification axiom of the syllepsis `ν : b ⊙ b^{sw} ⇛ 1` at `(f, g)` (`syllepsis_naturality`) as
`IsModif`, from `syllepsisSrcNat f g = compNat b_{(f,g)} b_{(g,f)}` to `idNat (f ⊗ g)`. -/
theorem syllepsis_isModif (f : X ⟶ X') (g : Y ⟶ Y') :
    IsModif (syllepsisSrcNat f g) (idNat (f ⊗ₘ g)) (syllepsis X' Y').hom (syllepsis X Y).hom :=
  SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality f g

variable {Z Z' W W' : B}

end Counits

end ModificationLemmas

section Naturality

variable {X X' Y Y' Z Z' : B}

/-- The naturality isomorphism `Λ_{(g,h,f)}` of the composite transformation `Λ = (b ∘ (π_1, [ZX])) ⊙
(a ∘ (π_2, π_3, π_1)) ⊙ (b ∘ (π_2, [XY]))` at the 1-cell `(g, h, f) : (Y, Z, X) → (Y', Z', X')` of `B³` (node step
1): `compNat` of `b_{(g, h ⊗ f)}`, `a_{(h,f,g)}`, `b_{(h, f ⊗ g)}` (Mathlib's `StrongTrans.vcomp` composes
naturality cells this way; `lem_strong_trans_naturality_composite`, `iterNat_eq`, identifies it with the
naturality 2-cell of the composite 1-cell). -/
def threeBlockSrcNat (g : Y ⟶ Y') (h : Z ⟶ Z') (f : X ⟶ X') :
    (g ⊗ₘ (h ⊗ₘ f)) ≫ threeBlockSrc X' Y' Z' ≅ threeBlockSrc X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) :=
  compNat (braidNat g (h ⊗ₘ f)) (compNat (assocNat h f g) (braidNat h (f ⊗ₘ g)))

/-- The naturality isomorphism `Ρ_{(g,h,f)}` of `Ρ = (a^• ∘ (π_1, π_2, π_3)) ⊙ (b ∘ ([YZ], π_3)) ⊙ (a^• ∘ (π_3, π_1, π_2))`
at `(g, h, f)`: `compNat` of `(a^•)_{(g,h,f)}`, `b_{(g ⊗ h, f)}`, `(a^•)_{(f,g,h)}`. -/
def threeBlockTgtNat (g : Y ⟶ Y') (h : Z ⟶ Z') (f : X ⟶ X') :
    (g ⊗ₘ (h ⊗ₘ f)) ≫ threeBlockTgt X' Y' Z' ≅ threeBlockTgt X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) :=
  compNat (assocInvNat g h f) (compNat (braidNat (g ⊗ₘ h) f) (assocInvNat f g h))

/-- The naturality isomorphism `Λ'_{(h,f,g)}` of `Λ' = (b ∘ ([ZX], π_2)) ⊙ (a^• ∘ (π_2, π_3, π_1)) ⊙ (b ∘ ([YZ], π_1))`
at `(h, f, g) : (Z, X, Y) → (Z', X', Y')`: `compNat` of `b_{(h ⊗ f, g)}`, `(a^•)_{(g,h,f)}`, `b_{(g ⊗ h, f)}`. -/
def threeBlockSrcNat' (h : Z ⟶ Z') (f : X ⟶ X') (g : Y ⟶ Y') :
    ((h ⊗ₘ f) ⊗ₘ g) ≫ threeBlockSrc' X' Y' Z' ≅ threeBlockSrc' X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) :=
  compNat (braidNat (h ⊗ₘ f) g) (compNat (assocInvNat g h f) (braidNat (g ⊗ₘ h) f))

/-- The naturality isomorphism `Ρ'_{(h,f,g)}` of `Ρ' = (a ∘ (π_1, π_2, π_3)) ⊙ (b ∘ (π_1, [XY])) ⊙ (a ∘ (π_2, π_3, π_1))`
at `(h, f, g)`: `compNat` of `a_{(h,f,g)}`, `b_{(h, f ⊗ g)}`, `a_{(f,g,h)}`. -/
def threeBlockTgtNat' (h : Z ⟶ Z') (f : X ⟶ X') (g : Y ⟶ Y') :
    ((h ⊗ₘ f) ⊗ₘ g) ≫ threeBlockTgt' X' Y' Z' ≅ threeBlockTgt' X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) :=
  compNat (assocNat h f g) (compNat (braidNat h (f ⊗ₘ g)) (assocNat f g h))

/-- The node's CLAIM, second half, for `Ξ`: the family `Ξ = (Ξ_{X,Y,Z})` is a modification `Λ ⇛ Ρ` between the
pseudonatural transformations `[(Y,Z,X) ↦ Y ⊗ (Z ⊗ X)] ⇒ [(Y,Z,X) ↦ (X ⊗ Y) ⊗ Z]` of `B³ → B` (Mathlib's
`Modification.naturality`, written with the naturality isomorphisms `threeBlockSrcNat`, `threeBlockTgtNat` of
the composite transformations): for `g : Y → Y'`, `h : Z → Z'`, `f : X → X'`,
`(g ⊗ (h ⊗ f)) ◁ Ξ_{X',Y',Z'} ; Ρ_{(g,h,f)} = Λ_{(g,h,f)} ; Ξ_{X,Y,Z} ▷ ((f ⊗ g) ⊗ h)`. With `threeBlockXi_isIso`,
`Ξ` is an invertible modification (`mathlib_invertible_modification`).

**Proof** (node steps 1-7). *Step 1 (setting).* Work in `Bicat_ps(B³, B)` (`mathlib_pseudofunctor_bicategory`,
Mathlib's `Pseudofunctor.StrongTrans.instBicategory`), whose 1-cells are pseudonatural transformations
composed by `StrongTrans.vcomp`, whose 2-cells are modifications composed and whiskered componentwise
(`Modification.vcomp`, `StrongTrans.whiskerLeft/whiskerRight`), with associator and unitors those of `B`
componentwise; a composite of invertible modifications is invertible. Every factor 1-cell of `Λ`, `Ρ` is the
component at `(Y, Z, X)` of a pre-whiskering (`def_pseudonatural_transformation_whisker`,
`Cattrace.Pseudofunctor.StrongTrans.precomp`) of `b`, `a` or `a^•` by a permutation/tensor pseudofunctor
`B³ → B²` or `B³ → B³` (`def_pseudofunctor_prod`, `Pseudofunctor.prod`; `mathlib_product_bicategory`), so `Λ`
and `Ρ` are transformations with components `Λ_{X,Y,Z}`, `Ρ_{X,Y,Z}` and naturality cells `threeBlockSrcNat`,
`threeBlockTgtNat` (`StrongTrans.vcomp`; `lem_strong_trans_naturality_composite`). *Step 2 ((x1)).* `R` is an
invertible modification (`hexagonR_naturality`); `R_1 = hexRVar₁` is its variation (V1), (V3) along the
pseudonatural adjoint equivalences `a ∘ P` (pre-whiskerings of `a`, `def_pseudonatural_adjoint_equivalence`,
whose units and counits are the pre-whiskered modifications `η_a ∘ P`, `ε_a ∘ P`,
`lem_modification_whisker_pseudofunctor` (i), `Modification.precomp`), hence a modification
(`lem_variation_of_modification` (V1), (V3): the variation of a modification along an adjoint equivalence of
`Bicat_ps` is its mate, a modification); whiskered on the right by `(a ∘ (π_2,π_3,π_1)) ⊙ (b ∘ (π_2,[XY]))`;
`ε_{a,(Z,X,Y)}` is the component of `ε_a ∘ (π_2,π_3,π_1)`, whiskered, followed by the unitor of `Bicat_ps`.
*Step 3 ((x2)).* `R_1(Z,X,Y)` is the component of `R_1 ∘ (π_2,π_3,π_1)` (`lem_modification_whisker_pseudofunctor`
(i)), whiskered on the left by the four preceding factors. *Step 4 ((x3)).* `S⁻¹_{Z,Y,X}` is the component of
`S⁻¹ ∘ (π_2,π_1,π_3)` (`hexagonS_naturality`, inverted and pre-whiskered), and `η⁻¹_{a,(Z,Y,X)}`, `ε_{a,(X,Z,Y)}`
the components of `η_a⁻¹ ∘ (π_2,π_1,π_3)`, `ε_a ∘ (π_3,π_2,π_1)`, all whiskered and followed by unitors. *Step 5
((x4)).* `b_{(b_{Y,Z},U_X)}` is the interchanger of `θ = b : ⊗ ⇒ ⊗ ∘ swap` with `σ = (b × 1_{1_B}) ∘ ((π_1,π_2),π_3)`
(`lem_pseudonaturality_interchanger_modification`, `Cattrace.Pseudofunctor.StrongTrans.interchanger`;
`def_pseudonatural_transformation_prod`, `StrongTrans.prod`), whiskered. *Step 6 ((x5)).* `χ⁻¹` is the inverse
compositor modification of `H = ⊗` at `σ = 1_{π_3} × (b ∘ (π_1,π_2))`, `τ = 1_{π_3} × (b^{sw} ∘ (π_1,π_2))`
(`lem_post_whisker_compositor_modification` (i), `postcompCompIso`); `l°_{U_X} ⊗ ν_{Y,Z}` is `⊗` post-whiskered
on the product modification `(l°, ν ∘ (π_1,π_2))` (`lem_modification_prod`, the product of two modifications,
with `def_sylleptic_monoidal_bicategory` (1), `syllepsis_naturality`, for `ν`; `lem_modification_whisker_pseudofunctor`
(ii), `Modification.postcomp`); `ι_{X,Y⊗Z}` is the unit-constraint modification of `⊗` at `(π_3, [YZ])`
(`lem_post_whisker_compositor_modification` (ii), `postcompIdIso`); then the unitor of `Bicat_ps`. *Step 7
(assembly).* Each factor of `threeBlockXiIso` is thus the component at `(Y,Z,X)` of an invertible 2-cell of
`Bicat_ps(B³, B)` between the transformations named, consecutive ones composable up to the associators of
`Bicat_ps` (componentwise the `a°` that `≪⊗≫` inserts); their vertical composite is an invertible modification
`Ξ : Λ ⇛ Ρ` whose component at `(Y,Z,X)` is `threeBlockXi X Y Z` (vertical composition, whiskering and the
structural cells of `Bicat_ps` are computed componentwise), and its `Modification.naturality` at `(g, h, f)`
is the equation stated. ∎

*Lean.* The componentwise form of this proof: each of the nine factors of `threeBlockXiIso` satisfies `IsModif`
between the `compNat` squares of the 1-cells around it (`hexRVar₁_isModif` twice, `assocCounit_isModif` twice,
`hexS_isModif` inverted, `assocUnit_isModif` inverted, `braidNat_interchange` at `(b_{(g,h)}, 1_f)`, and
`whiskerLeftEquivCounit_isModif` of `syllepsis_isModif`), whiskered into place by `IsModif.whiskerLeft`,
`IsModif.whiskerRight`; `IsModif.bicategoricalIsoComp` glues them and `bicategory` closes the nine junctions. -/
theorem threeBlockXi_naturality (g : Y ⟶ Y') (h : Z ⟶ Z') (f : X ⟶ X') :
    (g ⊗ₘ (h ⊗ₘ f)) ◁ threeBlockXi X' Y' Z' ≫ (threeBlockTgtNat g h f).hom =
      (threeBlockSrcNat g h f).hom ≫ threeBlockXi X Y Z ▷ ((f ⊗ₘ g) ⊗ₘ h) := by
  have hb := braidNat_interchange (braidNat g h) (ρ_ f ≪≫ (λ_ f).symm)
  rw [← whiskerNatRight_eq_postNat, ← whiskerNatLeft_eq_postNat] at hb
  have H : IsModif (threeBlockSrcNat g h f) (threeBlockTgtNat g h f)
      (threeBlockXi X' Y' Z') (threeBlockXi X Y Z) := by
    unfold threeBlockXi threeBlockXiIso threeBlockSrcNat threeBlockTgtNat
    refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp
      ((hexRVar₁_isModif g h f).whiskerRight
        (compNat (assocNat h f g) (braidNat h (f ⊗ₘ g)))) ?_ (IsModif.bicategoricalIsoComp
      (((assocCounit_isModif h f g).whiskerRight (braidNat h (f ⊗ₘ g))).whiskerLeft
        (compNat (assocInvNat g h f) (compNat (whiskerNatRight (braidNat g h) f)
          (compNat (assocNat h g f) (whiskerNatLeft h (braidNat g f)))))) ?_ (IsModif.bicategoricalIsoComp
      ((hexRVar₁_isModif h f g).whiskerLeft
        (compNat (assocInvNat g h f) (compNat (whiskerNatRight (braidNat g h) f)
          (compNat (assocNat h g f) (whiskerNatLeft h (braidNat g f)))))) ?_ (IsModif.bicategoricalIsoComp
      (((hexS_isModif h g f).symm.whiskerRight
        (compNat (assocNat f h g) (compNat (whiskerNatLeft f (braidNat h g)) (assocInvNat f g h)))).whiskerLeft
        (compNat (assocInvNat g h f) (compNat (whiskerNatRight (braidNat g h) f) (assocNat h g f)))) ?_
      (IsModif.bicategoricalIsoComp
      (((assocUnit_isModif h g f).symm.whiskerRight
        (compNat (braidNat (h ⊗ₘ g) f) (compNat (assocInvNat f h g) (compNat (assocNat f h g)
          (compNat (whiskerNatLeft f (braidNat h g)) (assocInvNat f g h)))))).whiskerLeft
        (compNat (assocInvNat g h f) (whiskerNatRight (braidNat g h) f))) ?_ (IsModif.bicategoricalIsoComp
      (((assocCounit_isModif f h g).whiskerRight
        (compNat (whiskerNatLeft f (braidNat h g)) (assocInvNat f g h))).whiskerLeft
        (compNat (assocInvNat g h f) (compNat (whiskerNatRight (braidNat g h) f) (braidNat (h ⊗ₘ g) f)))) ?_
      (IsModif.bicategoricalIsoComp
      ((hb.whiskerRight (compNat (whiskerNatLeft f (braidNat h g)) (assocInvNat f g h))).whiskerLeft
        (assocInvNat g h f)) ?_ (IsModif.bicategoricalIsoComp
      (((whiskerLeftEquivCounit_isModif (syllepsis_isModif g h) f).whiskerRight (assocInvNat f g h)).whiskerLeft
        (compNat (assocInvNat g h f) (braidNat (g ⊗ₘ h) f))) ?_
      (IsModif.id _)))))))))
    all_goals
      unfold IsModif
      simp only [compNat_hom, idNat_hom, hexSSrcNat, hexSTgtNat]
      bicategory
  exact H

/-- The node's CLAIM, second half, for the mirror cell `Ξ'`: `(Ξ'_{X,Y,Z})` is a modification `Λ' ⇛ Ρ'` between
the transformations `[(Z,X,Y) ↦ (Z ⊗ X) ⊗ Y] ⇒ [(Z,X,Y) ↦ X ⊗ (Y ⊗ Z)]`: for `h : Z → Z'`, `f : X → X'`, `g : Y → Y'`,
`((h ⊗ f) ⊗ g) ◁ Ξ'_{X',Y',Z'} ; Ρ'_{(h,f,g)} = Λ'_{(h,f,g)} ; Ξ'_{X,Y,Z} ▷ (f ⊗ (g ⊗ h))`; with `threeBlockXi'_isIso`,
an invertible modification.

**Proof** (node step 8): the proof of `threeBlockXi_naturality` read through the mirror dictionary, factor
by factor: the `S`-variations `hexSVar₁` are variations (V1), (V3) of the invertible modification `S` along the
pseudonatural adjoint equivalences `a^• ∘ P` (`lem_variation_of_modification`), pre-whiskered by permutations
(`lem_modification_whisker_pseudofunctor` (i)), with the units and counits of `a` cancelling `a ⊙ a^•` and
`a^• ⊙ a` (`def_pseudonatural_adjoint_equivalence`); `R⁻¹_{Z,Y,X}` is the pre-whiskered inverse of `R`
(`hexagonR_naturality`); `b_{(U_Z, b_{X,Y})}` is the interchanger of `b` with `σ = (1_{π_Z} × b) ∘ (π_3,(π_1,π_2))`
(`lem_pseudonaturality_interchanger_modification`); `χ⁻¹`, `ν_{X,Y} ⊗ r°_{U_Z}` and `ι_{X⊗Y,Z}` are the compositor
and unit-constraint modifications of `⊗` at `(b × 1_{π_Z})`, `(b^{sw} × 1_{π_Z})` (`lem_post_whisker_compositor_modification`),
the product modification `ν ∘ (π_1,π_2) × r°` (`lem_modification_prod`) post-whiskered by `⊗`
(`lem_modification_whisker_pseudofunctor` (ii)), and the unitor of `Bicat_ps`; assembled as in step 7. ∎

*Lean.* As for `threeBlockXi_naturality`, with `hexSVar₁_isModif`, `assocUnit_isModif`, `hexR_isModif`,
`assocCounit_isModif`, `braidNat_interchange` at `(1_h, b_{(f,g)})` and `whiskerRightEquivCounit_isModif`. -/
theorem threeBlockXi'_naturality (h : Z ⟶ Z') (f : X ⟶ X') (g : Y ⟶ Y') :
    ((h ⊗ₘ f) ⊗ₘ g) ◁ threeBlockXi' X' Y' Z' ≫ (threeBlockTgtNat' h f g).hom =
      (threeBlockSrcNat' h f g).hom ≫ threeBlockXi' X Y Z ▷ (f ⊗ₘ (g ⊗ₘ h)) := by
  have hb := braidNat_interchange (ρ_ h ≪≫ (λ_ h).symm) (braidNat f g)
  rw [← whiskerNatLeft_eq_postNat, ← whiskerNatRight_eq_postNat] at hb
  have H : IsModif (threeBlockSrcNat' h f g) (threeBlockTgtNat' h f g)
      (threeBlockXi' X' Y' Z') (threeBlockXi' X Y Z) := by
    unfold threeBlockXi' threeBlockXiIso' threeBlockSrcNat' threeBlockTgtNat'
    refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp
      ((hexSVar₁_isModif h f g).whiskerRight
        (compNat (assocInvNat g h f) (braidNat (g ⊗ₘ h) f))) ?_ (IsModif.bicategoricalIsoComp
      (((assocUnit_isModif g h f).symm.whiskerRight (braidNat (g ⊗ₘ h) f)).whiskerLeft
        (compNat (assocNat h f g) (compNat (whiskerNatLeft h (braidNat f g))
          (compNat (assocInvNat h g f) (whiskerNatRight (braidNat h g) f))))) ?_ (IsModif.bicategoricalIsoComp
      ((hexSVar₁_isModif g h f).whiskerLeft
        (compNat (assocNat h f g) (compNat (whiskerNatLeft h (braidNat f g))
          (compNat (assocInvNat h g f) (whiskerNatRight (braidNat h g) f))))) ?_ (IsModif.bicategoricalIsoComp
      (((hexR_isModif h g f).symm.whiskerRight
        (compNat (assocInvNat g f h) (compNat (whiskerNatRight (braidNat g f) h) (assocNat f g h)))).whiskerLeft
        (compNat (assocNat h f g) (compNat (whiskerNatLeft h (braidNat f g)) (assocInvNat h g f)))) ?_
      (IsModif.bicategoricalIsoComp
      (((assocCounit_isModif h g f).whiskerRight
        (compNat (braidNat h (g ⊗ₘ f)) (compNat (assocNat g f h) (compNat (assocInvNat g f h)
          (compNat (whiskerNatRight (braidNat g f) h) (assocNat f g h)))))).whiskerLeft
        (compNat (assocNat h f g) (whiskerNatLeft h (braidNat f g)))) ?_ (IsModif.bicategoricalIsoComp
      (((assocUnit_isModif g f h).symm.whiskerRight
        (compNat (whiskerNatRight (braidNat g f) h) (assocNat f g h))).whiskerLeft
        (compNat (assocNat h f g) (compNat (whiskerNatLeft h (braidNat f g)) (braidNat h (g ⊗ₘ f))))) ?_
      (IsModif.bicategoricalIsoComp
      ((hb.whiskerRight (compNat (whiskerNatRight (braidNat g f) h) (assocNat f g h))).whiskerLeft
        (assocNat h f g)) ?_ (IsModif.bicategoricalIsoComp
      (((whiskerRightEquivCounit_isModif (syllepsis_isModif f g) h).whiskerRight (assocNat f g h)).whiskerLeft
        (compNat (assocNat h f g) (braidNat h (f ⊗ₘ g)))) ?_
      (IsModif.id _)))))))))
    all_goals
      unfold IsModif
      simp only [compNat_hom, idNat_hom, hexRSrcNat, hexRTgtNat]
      bicategory
  exact H

end Naturality

end Cattrace.BraidedMonoidalBicategory




