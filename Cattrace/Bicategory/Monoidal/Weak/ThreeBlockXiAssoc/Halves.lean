import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding

/-!
# The two halves of the three-block braiding cell `Ξ`

Part of DAG node `lem_three_block_xi_associativity` (brick TΞ; G2 hand tx, 2026-12-02; `lean/.sandbox/G2/txi_tx/REGIONS.md` §5). The cell
`Ξ_{X,Y,Z} = threeBlockXiIso X Y Z : Λ_{X,Y,Z} ≅ Ρ_{X,Y,Z}` is cut at the half-opened word

  `xiMid X Y Z = a•_{Y,Z,X} ⊙ (b_{Y,Z} ⊗ X) ⊙ a_{Z,Y,X} ⊙ (Z ⊗ b_{Y,X}) ⊙ a•_{Z,X,Y} ⊙ (b_{Z,X} ⊗ Y) ⊙ a_{X,Z,Y} ⊙ (X ⊗ b_{Z,Y}) ⊙ a•_{X,Y,Z}`

(both rotations opened by `R_1`; crossings `YZ · YX · ZX · ZY`):

* `xiHalf₁ X Y Z : Λ ≅ xiMid` — the factors (x1) `R_1(Y,Z,X)`, `ε_{a,(Z,X,Y)}`, (x2) `R_1(Z,X,Y)` of `threeBlockXiIso` (the two openings; no
  crossing moves);
* `xiHalf₂ X Y Z : xiMid ≅ Ρ` — the factors (x3) `S⁻¹_{Z,Y,X}`, `η⁻¹_{a,(Z,Y,X)}`, `ε_{a,(X,Z,Y)}`, (x4) `b_{(b_{Y,Z},U_X)}`, (x5) `X ⊗ ν_{Y,Z}`
  (the block `X` passes the crossing `YZ`, then the full twist is closed).

`threeBlockXiIso_eq_halves : threeBlockXiIso X Y Z = xiHalf₁ X Y Z ≪≫ xiHalf₂ X Y Z`. In the brick the junctions of the two block braidings
(`b_{B⊗C,D⊗A}`, `b_{A⊗B,C⊗D}`: Stay's (2,2)) concern the second halves only, the junctions of the three rotations (Stay's (1,3)) the first halves.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B] (X Y Z : B)

/-- The half-opened word of `Ξ_{X,Y,Z}`: both rotations opened by `R_1`, crossings `YZ · YX · ZX · ZY`. -/
abbrev xiMid : Y ⊗ (Z ⊗ X) ⟶ (X ⊗ Y) ⊗ Z :=
  assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫
    (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z

/-- The first half of `Ξ_{X,Y,Z}`: the factors (x1) `R_1(Y,Z,X)`, `ε_{a,(Z,X,Y)}`, (x2) `R_1(Z,X,Y)` of `threeBlockXiIso`, verbatim. -/
def xiHalf₁ : threeBlockSrc X Y Z ≅ xiMid X Y Z :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (hexRVar₁ Y Z X) (assoc Z X Y ≫ braid Z (X ⊗ Y)) ≪⊗≫
    whiskerLeftIso (assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X))
      (whiskerRightIso (assocCounit Z X Y) (braid Z (X ⊗ Y))) ≪⊗≫
    whiskerLeftIso (assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X))
      (hexRVar₁ Z X Y) ≪⊗≫
    Iso.refl _

/-- The second half of `Ξ_{X,Y,Z}`: the factors (x3) `S⁻¹_{Z,Y,X}`, `η⁻¹_{a,(Z,Y,X)}`, `ε_{a,(X,Z,Y)}`, (x4) `b_{(b_{Y,Z},U_X)}`,
(x5) `X ⊗ ν_{Y,Z}` of `threeBlockXiIso`, verbatim. -/
def xiHalf₂ : xiMid X Y Z ≅ threeBlockTgt X Y Z :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X)
      (whiskerRightIso (hexS Z Y X).symm
        (assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z)) ≪⊗≫
    whiskerLeftIso (assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X))
      (whiskerRightIso (assocUnit Z Y X).symm
        (braid (Z ⊗ Y) X ≫ assocInv X Z Y ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z)) ≪⊗≫
    whiskerLeftIso (assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫ braid (Z ⊗ Y) X)
      (whiskerRightIso (assocCounit X Z Y) ((𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z)) ≪⊗≫
    whiskerLeftIso (assocInv Y Z X)
      (whiskerRightIso (braidNat (braid Y Z) (𝟙 X)) ((𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z)) ≪⊗≫
    whiskerLeftIso (assocInv Y Z X ≫ braid (Y ⊗ Z) X)
      (whiskerRightIso (whiskerLeftEquivCounit X (syllepsis Y Z)) (assocInv X Y Z)) ≪⊗≫
    Iso.refl _

/-- `Ξ_{X,Y,Z}` is its first half followed by its second half. -/
theorem threeBlockXiIso_eq_halves : threeBlockXiIso X Y Z = xiHalf₁ X Y Z ≪≫ xiHalf₂ X Y Z := by
  ext
  simp only [threeBlockXiIso, xiHalf₁, xiHalf₂, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    bicategoricalIsoComp]
  bicategory

end BraidedMonoidalBicategory

end Cattrace
