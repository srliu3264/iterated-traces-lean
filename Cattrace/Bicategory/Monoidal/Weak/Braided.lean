import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The fully weak braided monoidal bicategory (Stay)

`Cattrace.BraidedMonoidalBicategoryStructWeak` (a fully weak monoidal bicategory with the braiding `b`, a pseudonatural adjoint
equivalence `⊗ ⇒ ⊗ ∘ swap`), `Cattrace.BraidedMonoidalBicategoryHexStructWeak` (with the hexagon modifications `R`, `S` and their
modification axioms) and `Cattrace.BraidedMonoidalBicategoryWeak` (with Stay's four axioms (3)-(6): the shuffles `(1,3)`, `(3,1)`,
`(2,2)` and Breen's equation), in the FULLY WEAK sense of Stay (`ccb.tex` lines 1106-1941), as the paper's Definition 6.10 recalls it
(`iterated_traces.tex` lines 1052-1075). DAG node `def_braided_monoidal_bicategory_weak`. Nothing is assumed about `b` at the unit, about
`b_{(f,g)}` at identities or about the tensorator at a component of `b`.

The classes and the helpers are the landed text of `Cattrace/Bicategory/Monoidal/Braided.lean` (commit `cf5502b6`: the fields
`braiding` l. 106-108, `hexagonR`, `hexagonR_naturality`, `hexagonS`, `hexagonS_naturality` l. 236-250, the four axioms l. 387-596; the
helpers l. 83-95, 110-222, 319-373) moved here verbatim on 2026-11-12 under `coord/changes/weak_classes.md` (option (P)), the helpers
re-typed over the weak structs with their names and namespace `Cattrace.BraidedMonoidalBicategory` unchanged. The quasistrict classes of
`Cattrace.Bicategory.Monoidal.Braided` extend these and add the 20 `Prop` normalizations; their parents' fields keep their names under
the quasistrict names through `export` there.
-/

universe w v u
open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

/-! ### The endpoint pseudofunctor of the braiding -/

section Endpoints

variable (B : Type u) [Bicategory.{w, v} B] (tensor : (B × B) ⥤ᵖ B)

/-- The pseudofunctor `⊗ ∘ swap : B × B → B`, `(X, Y) ↦ Y ⊗ X`, `(f, g) ↦ g ⊗ f`, the target of the
braiding (node (1); Stay line 1119, `b : AB → BA`; Mathlib's `Bicategory.Prod.swap` composed with
`⊗`). -/
abbrev braidTarget : (B × B) ⥤ᵖ B :=
  (Bicategory.Prod.swap B B).toPseudofunctor.comp tensor

end Endpoints

open MonoidalBicategory in
/-- The 1-cell data of a braided monoidal bicategory (Campbell–Ponto, Definition 6.10, lines 1054-1056; Stay, `ccb.tex` line 1119; node
`def_braided_monoidal_bicategory_weak` (1)): a fully weak monoidal bicategory and the braiding `b`, a pseudonatural adjoint equivalence
from `⊗` to `⊗ ∘ swap` with components `b_{X,Y} : X ⊗ Y → Y ⊗ X`, adjoint inverse `b^•_{X,Y} : Y ⊗ X → X ⊗ Y`, unit `η^b`, counit `ε^b`
and naturality 2-isomorphisms `b_{(f,g)} : (f ⊗ g) ⊙ b_{X',Y'} ≅ b_{X,Y} ⊙ (g ⊗ f)`. The hexagon modifications and the axioms are in
`Cattrace.BraidedMonoidalBicategoryHexStructWeak` and `Cattrace.BraidedMonoidalBicategoryWeak`; the quasistrict
`Cattrace.BraidedMonoidalBicategoryStruct` extends this class. -/
class BraidedMonoidalBicategoryStructWeak (B : Type u) [Bicategory.{w, v} B] extends
    MonoidalBicategoryWeak B where
  /-- The braiding `b : ⊗ ⇒ ⊗ ∘ swap`, a pseudonatural adjoint equivalence (node (1); paper lines
  1054-1056; Stay line 1119). -/
  braiding : Pseudofunctor.AdjEquiv (tensorFun B) (braidTarget B (tensorFun B))

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section Components

variable (B : Type u) [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The braiding of the structure. -/
abbrev braidEquiv : Pseudofunctor.AdjEquiv (tensorFun B) (braidTarget B (tensorFun B)) :=
  BraidedMonoidalBicategoryStructWeak.braiding (B := B)

variable {B}

/-- The component `b_{X,Y} : X ⊗ Y → Y ⊗ X` of the braiding (Stay line 1119; paper line 1055). -/
abbrev braid (X Y : B) : X ⊗ Y ⟶ Y ⊗ X :=
  Pseudofunctor.AdjEquiv.homApp (braidEquiv B) (X, Y)

/-- The component `b^•_{X,Y} : Y ⊗ X → X ⊗ Y` of the adjoint inverse of the braiding (Stay's `b^•`). -/
abbrev braidInv (X Y : B) : Y ⊗ X ⟶ X ⊗ Y :=
  Pseudofunctor.AdjEquiv.invApp (braidEquiv B) (X, Y)

/-- The naturality 2-isomorphism of the braiding at `(f, g)`:
`(f ⊗ g) ⊙ b_{X',Y'} ≅ b_{X,Y} ⊙ (g ⊗ f)` (the node's `b_{(f,g)}`; Mathlib's direction). -/
abbrev braidNat {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ braid X' Y' ≅ braid X Y ≫ (g ⊗ₘ f) :=
  (braidEquiv B).hom.naturality (f ×ₘ g)

/-- The naturality 2-isomorphism of `b^•` at `(f, g)`: `(g ⊗ f) ⊙ b^•_{X',Y'} ≅ b^•_{X,Y} ⊙ (f ⊗ g)`
(the node's `(b^•)_{(f,g)}`). -/
abbrev braidInvNat {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (g ⊗ₘ f) ≫ braidInv X' Y' ≅ braidInv X Y ≫ (f ⊗ₘ g) :=
  (braidEquiv B).inv.naturality (f ×ₘ g)

/-- The unit `η^b_{X,Y} : 𝟙 (X ⊗ Y) ≅ b_{X,Y} ⊙ b^•_{X,Y}` of the adjoint equivalence `b` at `(X, Y)`. -/
abbrev braidUnit (X Y : B) : 𝟙 (X ⊗ Y) ≅ braid X Y ≫ braidInv X Y :=
  Pseudofunctor.AdjEquiv.unitApp (braidEquiv B) (X, Y)

/-- The counit `ε^b_{X,Y} : b^•_{X,Y} ⊙ b_{X,Y} ≅ 𝟙 (Y ⊗ X)` of the adjoint equivalence `b` at `(X, Y)`. -/
abbrev braidCounit (X Y : B) : braidInv X Y ≫ braid X Y ≅ 𝟙 (Y ⊗ X) :=
  Pseudofunctor.AdjEquiv.counitApp (braidEquiv B) (X, Y)

end Components

section Hexagons

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The source 1-cell of `R` at `(X, Y, Z)`: `a_{X,Y,Z} ⊙ b_{X,Y⊗Z} ⊙ a_{Y,Z,X}`, the component of
`a ⊙ (b ∘ (1, ⊗)) ⊙ (a ∘ τ)` (node (2); Stay's hexagon, lines 1142-1160, the path `a`, `b`, `a`;
the paper's first hexagon, lines 1058-1062). -/
abbrev hexRSrc (X Y Z : B) : (X ⊗ Y) ⊗ Z ⟶ Y ⊗ (Z ⊗ X) :=
  assoc X Y Z ≫ braid X (Y ⊗ Z) ≫ assoc Y Z X

/-- The target 1-cell of `R` at `(X, Y, Z)`: `(b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z})` (node (2);
Stay's path `bC`, `a`, `Bb`). -/
abbrev hexRTgt (X Y Z : B) : (X ⊗ Y) ⊗ Z ⟶ Y ⊗ (Z ⊗ X) :=
  (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z)

/-- Naturality at `(f, g, h)` of the source transformation of `R`: `compNat` of `assocNat f g h`,
`braidNat f (g ⊗ₘ h)` and `assocNat g h f`. -/
def hexRSrcNat {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ hexRSrc X' Y' Z' ≅ hexRSrc X Y Z ≫ (g ⊗ₘ (h ⊗ₘ f)) :=
  compNat (assocNat f g h) (compNat (braidNat f (g ⊗ₘ h)) (assocNat g h f))

/-- Naturality at `(f, g, h)` of the target transformation of `R`: `compNat` of
`whiskerNatRight (braidNat f g) h` (the factor `b ⊗ 1`), `assocNat g f h` and
`whiskerNatLeft g (braidNat f h)` (the factor `1 ⊗ b`). -/
def hexRTgtNat {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ hexRTgt X' Y' Z' ≅ hexRTgt X Y Z ≫ (g ⊗ₘ (h ⊗ₘ f)) :=
  compNat (whiskerNatRight (braidNat f g) h)
    (compNat (assocNat g f h) (whiskerNatLeft g (braidNat f h)))

/-- The source 1-cell of `S` at `(X, Y, Z)`: `a^•_{X,Y,Z} ⊙ b_{X⊗Y,Z} ⊙ a^•_{Z,X,Y}` (node (2); Stay's
hexagon, lines 1162-1180, the path `a^•`, `b`, `a^•`; the paper's second hexagon, lines 1064-1070,
whose `a` on these edges is `a^•`). -/
abbrev hexSSrc (X Y Z : B) : X ⊗ (Y ⊗ Z) ⟶ (Z ⊗ X) ⊗ Y :=
  assocInv X Y Z ≫ braid (X ⊗ Y) Z ≫ assocInv Z X Y

/-- The target 1-cell of `S` at `(X, Y, Z)`: `(X ⊗ b_{Y,Z}) ⊙ a^•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y)` (node (2);
Stay's path `Ab`, `a^•`, `bB`). -/
abbrev hexSTgt (X Y Z : B) : X ⊗ (Y ⊗ Z) ⟶ (Z ⊗ X) ⊗ Y :=
  (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)

/-- Naturality at `(f, g, h)` of the source transformation of `S`: `compNat` of `assocInvNat f g h`,
`braidNat (f ⊗ₘ g) h` and `assocInvNat h f g`. -/
def hexSSrcNat {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ hexSSrc X' Y' Z' ≅ hexSSrc X Y Z ≫ ((h ⊗ₘ f) ⊗ₘ g) :=
  compNat (assocInvNat f g h) (compNat (braidNat (f ⊗ₘ g) h) (assocInvNat h f g))

/-- Naturality at `(f, g, h)` of the target transformation of `S`: `compNat` of
`whiskerNatLeft f (braidNat g h)`, `assocInvNat f h g` and `whiskerNatRight (braidNat f h) g`. -/
def hexSTgtNat {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ hexSTgt X' Y' Z' ≅ hexSTgt X Y Z ≫ ((h ⊗ₘ f) ⊗ₘ g) :=
  compNat (whiskerNatLeft f (braidNat g h))
    (compNat (assocInvNat f h g) (whiskerNatRight (braidNat f h) g))

/-- The interchange 2-isomorphism of two commuting braidings (node (5) R6; Stay line 1509, "a pair of
braidings that commute, so one face is a square"):
`(b_{X,Z} ⊗ (Y ⊗ W)) ⊙ ((Z ⊗ X) ⊗ b_{Y,W}) ≅ ((X ⊗ Z) ⊗ b_{Y,W}) ⊙ (b_{X,Z} ⊗ (W ⊗ Y))`, the inverse
tensorator at `((b, 𝟙), (𝟙, b))`, the unitors `ρ_ b`, `λ_ b` inside `⊗`, their inverses
`(λ_ b)⁻¹`, `(ρ_ b)⁻¹` inside `⊗`, and the tensorator at `((𝟙, b), (b, 𝟙))`. -/
def braidInterchange (X Y Z W : B) :
    (braid X Z ⊗ₘ 𝟙 (Y ⊗ W)) ≫ (𝟙 (Z ⊗ X) ⊗ₘ braid Y W) ≅
      (𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ≫ (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) :=
  ((tensorFun B).mapComp (braid X Z ×ₘ 𝟙 (Y ⊗ W)) (𝟙 (Z ⊗ X) ×ₘ braid Y W)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (ρ_ (braid X Z)) (λ_ (braid Y W))) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (λ_ (braid X Z)).symm (ρ_ (braid Y W)).symm) ≪≫
    (tensorFun B).mapComp (𝟙 (X ⊗ Z) ×ₘ braid Y W) (braid X Z ×ₘ 𝟙 (W ⊗ Y))

end Hexagons

end BraidedMonoidalBicategory

open MonoidalBicategory BraidedMonoidalBicategory in
/-- The braiding with its hexagon modifications (Campbell–Ponto, Definition 6.10, lines 1057-1070; Stay, `ccb.tex` lines 1122-1180;
node `def_braided_monoidal_bicategory_weak` (2)): `R` and `S`, invertible modifications given by their components
`R_{X,Y,Z} : a_{X,Y,Z} ⊙ b_{X,Y⊗Z} ⊙ a_{Y,Z,X} ≅ (b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z})` and
`S_{X,Y,Z} : a^•_{X,Y,Z} ⊙ b_{X⊗Y,Z} ⊙ a^•_{Z,X,Y} ≅ (X ⊗ b_{Y,Z}) ⊙ a^•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y)`, with the modification axiom written
out against the naturality isomorphisms of their source and target transformations. Nothing is strict; the quasistrict
`Cattrace.BraidedMonoidalBicategoryHexStruct` extends this class and adds the normalizations. The four braided axioms are in
`Cattrace.BraidedMonoidalBicategoryWeak`. -/
class BraidedMonoidalBicategoryHexStructWeak (B : Type u) [Bicategory.{w, v} B] extends
    BraidedMonoidalBicategoryStructWeak B where
  /-- The hexagon modification `R` (node (2); Stay lines 1142-1160; the paper's first hexagon), from
  the path `a`, `b`, `a` to the path `b ⊗ C`, `a`, `B ⊗ b`. -/
  hexagonR (X Y Z : B) : hexRSrc X Y Z ≅ hexRTgt X Y Z
  /-- The modification axiom of `R` (Mathlib's `Modification.naturality`), with the naturality
  isomorphisms `hexRSrcNat`, `hexRTgtNat` of the two composite transformations. -/
  hexagonR_naturality {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ◁ (hexagonR X' Y' Z').hom ≫ (hexRTgtNat f g h).hom =
      (hexRSrcNat f g h).hom ≫ (hexagonR X Y Z).hom ▷ (g ⊗ₘ (h ⊗ₘ f))
  /-- The hexagon modification `S` (node (2); Stay lines 1162-1180; the paper's second hexagon), from
  the path `a^•`, `b`, `a^•` to the path `A ⊗ b`, `a^•`, `b ⊗ B`. -/
  hexagonS (X Y Z : B) : hexSSrc X Y Z ≅ hexSTgt X Y Z
  /-- The modification axiom of `S`, with `hexSSrcNat`, `hexSTgtNat`. -/
  hexagonS_naturality {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (f ⊗ₘ (g ⊗ₘ h)) ◁ (hexagonS X' Y' Z').hom ≫ (hexSTgtNat f g h).hom =
      (hexSSrcNat f g h).hom ≫ (hexagonS X Y Z).hom ▷ ((h ⊗ₘ f) ⊗ₘ g)

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section HexagonVariations

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The component `R_{X,Y,Z}` of the hexagon modification `R`. -/
abbrev hexR (X Y Z : B) : hexRSrc X Y Z ≅ hexRTgt X Y Z :=
  BraidedMonoidalBicategoryHexStructWeak.hexagonR X Y Z

/-- The component `S_{X,Y,Z}` of the hexagon modification `S`. -/
abbrev hexS (X Y Z : B) : hexSSrc X Y Z ≅ hexSTgt X Y Z :=
  BraidedMonoidalBicategoryHexStructWeak.hexagonS X Y Z

/-- `R_1(X,Y,Z) : b_{X,Y⊗Z} ≅ a^•_{X,Y,Z} ⊙ (b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z}) ⊙ a^•_{Y,Z,X}`: from
`R` by (V1) along `a_{X,Y,Z}` (counit `assocCounit`), then (V3) along `a_{Y,Z,X}` (unit `assocUnit`)
(the node's `R_1`; Stay's `R_1`, lines 1914-1916). -/
def hexRVar₁ (X Y Z : B) :
    braid X (Y ⊗ Z) ≅
      assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X :=
  varSrcLast (assocUnit Y Z X) (varSrcFirst (assocCounit X Y Z) (hexR X Y Z)) ≪⊗≫ Iso.refl _

/-- `S'_1(X,Y,Z) : b_{X⊗Y,Z} ⊙ a^•_{Z,X,Y} ≅ a_{X,Y,Z} ⊙ (X ⊗ b_{Y,Z}) ⊙ a^•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y)`: from
`S` by (V1) along `a^•_{X,Y,Z}` (whose inverse is `a_{X,Y,Z}`, with counit `(η^a)⁻¹`) (the node's
`S'_1`, Stay's first `S_1`, line 1928). -/
def hexSVarFirst (X Y Z : B) :
    braid (X ⊗ Y) Z ≫ assocInv Z X Y ≅
      assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) :=
  varSrcFirst (assocUnit X Y Z).symm (hexS X Y Z)

/-- `S_1(X,Y,Z) : b_{X⊗Y,Z} ≅ a_{X,Y,Z} ⊙ (X ⊗ b_{Y,Z}) ⊙ a^•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y) ⊙ a_{Z,X,Y}`: the mirror of
`hexRVar₁` (`R_1`): from `S` by (V1) along its first edge `a^•_{X,Y,Z}` (`hexSVarFirst`, counit `(η^a)⁻¹`), then
(V3) along its last edge `a^•_{Z,X,Y}` (whose inverse is `a_{Z,X,Y}`, with unit `(ε^a)⁻¹`, `varSrcLast`),
rebracketed. It is the `Ŝ_{X,Y,Z}` of node `lem_braiding_naturality_tensor_factor` and the `S_1` of node
`lem_three_block_braiding_modification` (the "S-variation opening `b_{X⊗Y,Z}`"). By
`lem_variation_of_modification` its components form an invertible modification from `b ∘ (⊗ × 1)` to
`(a ∘ 1) ⊙ (⊗ ∘ (1 × b)) ⊙ (a^• ∘ p') ⊙ (⊗ ∘ (b × 1)) ⊙ (a ∘ p)`. -/
def hexSVar₁ (X Y Z : B) :
    braid (X ⊗ Y) Z ≅
      assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y :=
  varSrcLast (assocCounit Z X Y).symm (hexSVarFirst X Y Z) ≪⊗≫ Iso.refl _

/-- `S''_1(X,Y,Z) : a^•_{X,Y,Z} ⊙ b_{X⊗Y,Z} ≅ (X ⊗ b_{Y,Z}) ⊙ a^•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y) ⊙ a_{Z,X,Y}`: from
`S` by (V3) along `a^•_{Z,X,Y}` (whose inverse is `a_{Z,X,Y}`, with unit `(ε^a)⁻¹`) (the node's
`S''_1`, Stay's second `S_1`, line 1930). -/
def hexSVarLast (X Y Z : B) :
    assocInv X Y Z ≫ braid (X ⊗ Y) Z ≅
      (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y :=
  varSrcLast (assocCounit Z X Y).symm (α_ _ _ _ ≪≫ hexS X Y Z) ≪⊗≫ Iso.refl _

end HexagonVariations

end BraidedMonoidalBicategory

open MonoidalBicategory BraidedMonoidalBicategory in
/-- A braided monoidal bicategory in the fully weak sense (Campbell–Ponto, Definition 6.10, `iterated_traces.tex` lines 1052-1075,
following Stay, `ccb.tex` lines 1106-1941; DAG node `def_braided_monoidal_bicategory_weak`): a fully weak monoidal bicategory with the
braiding `b` (`Cattrace.BraidedMonoidalBicategoryStructWeak`), the hexagon modifications `R`, `S`
(`Cattrace.BraidedMonoidalBicategoryHexStructWeak`) and the four axioms of Stay's shuffle polytopes, each an equation between two
pasting composites of 2-cells, with the associators and unitors of `B` inserted by `⊗≫` and every constraint cell of `⊗` written
explicitly; the mates `π^•`, `π_1`-`π_4`, `R_1`, `S'_1`, `S''_1` are the fixed composites `pentRev`, `pentVar₁`-`pentVar₄`, `hexRVar₁`,
`hexSVarFirst`, `hexSVarLast`. The quasistrict `Cattrace.BraidedMonoidalBicategory` extends this class. -/
class BraidedMonoidalBicategoryWeak (B : Type u) [Bicategory.{w, v} B] extends
    BraidedMonoidalBicategoryHexStructWeak B where
  /-- (3) Axiom (1,3), shuffling one object `X` past `Y, Z, W` (node (3); Stay lines 1182-1337, "This
  equation governs shuffling one object A into three objects B, C, D"; the paper's first "equation
  shuffling one object into three objects"). Both sides are 2-cells from
  `P = (a_{X,Y,Z} ⊗ W) ⊙ a_{X,Y⊗Z,W} ⊙ b_{X,(Y⊗Z)⊗W} ⊙ a_{Y⊗Z,W,X} ⊙ a_{Y,Z,W⊗X}` to
  `Q = ((b_{X,Y} ⊗ Z) ⊗ W) ⊙ (a_{Y,X,Z} ⊗ W) ⊙ a_{Y,X⊗Z,W} ⊙ (Y ⊗ a_{X,Z,W}) ⊙ (Y ⊗ b_{X,Z⊗W}) ⊙ (Y ⊗ a_{Z,W,X})`.
  Left side (Stay's upper diagram): L1 `π⁻¹_{Y,Z,W,X}`; L2 the naturality of `b` at `(U_X, a_{Y,Z,W})`
  (`braidNat`, inverse direction); L3 `π_{X,Y,Z,W}`; L4 `R_{X,Y,Z⊗W}`; L5 the unit constraint
  `tensorIdRight` (`b_{X,Y} ⊗ U_{Z⊗W} ≅ b_{X,Y} ⊗ (U_Z ⊗ U_W)`, `tensor.mapId (Z, W)`) followed by the
  inverse naturality of `a` at `(b_{X,Y}, U_Z, U_W)`; L6 `π⁻¹_{Y,X,Z,W}`.
  Right side (Stay's lower diagram): R1 `R_{X,Y⊗Z,W}`; R2 the unit constraint `tensorIdLeft`
  (`U_{Y⊗Z} ⊗ b_{X,W} ≅ (U_Y ⊗ U_Z) ⊗ b_{X,W}`, `tensor.mapId (Y, Z)`) followed by the naturality of `a`
  at `(U_Y, U_Z, b_{X,W})`; R3 `π⁻¹_{Y,Z,X,W}`; R4 `R_{X,Y,Z} ⊗ W` (`tensorRightIso₃₃`, with the
  tensorators `tensorRightComp₃`); R5 the naturality of `a` at `(U_Y, b_{X,Z}, U_W)`; R6
  `Y ⊗ R⁻¹_{X,Z,W}` (`tensorLeftIso₃₃`, with `tensorLeftComp₃`). -/
  shuffle_1_3 (X Y Z W : B) :
    𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ assoc (Y ⊗ Z) W X ≫
          assoc Y Z (W ⊗ X)) ⊗≫
      (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ braid X ((Y ⊗ Z) ⊗ W) ◁
        (pentagonator Y Z W X).inv ⊗≫
      (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁
        ((braidNat (𝟙 X) (assoc Y Z W)).inv ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
      (pentagonator X Y Z W).hom ▷
        (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
      assoc (X ⊗ Y) Z W ◁ ((hexR X Y (Z ⊗ W)).hom ▷ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
      (assoc (X ⊗ Y) Z W ◁ (tensorIdRight (braid X Y) Z W).inv ≫
          (assocNat (braid X Y) (𝟙 Z) (𝟙 W)).inv) ▷
        (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
      ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁
        ((pentagonator Y X Z W).inv ▷ ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
      𝟙 (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ assoc Y (X ⊗ Z) W ≫
          (𝟙 Y ⊗ₘ assoc X Z W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) =
    𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ assoc (Y ⊗ Z) W X ≫
          assoc Y Z (W ⊗ X)) ⊗≫
      (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((hexR X (Y ⊗ Z) W).hom ▷ assoc Y Z (W ⊗ X)) ⊗≫
      (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ assoc (Y ⊗ Z) X W ◁
        ((tensorIdLeft Y Z (braid X W)).inv ▷ assoc Y Z (W ⊗ X) ≫
          (assocNat (𝟙 Y) (𝟙 Z) (braid X W)).hom) ⊗≫
      (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁
        ((pentagonator Y Z X W).inv ▷ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))) ⊗≫
      (tensorRightIso₃₃ (hexR X Y Z) W).hom ▷
        (assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))) ⊗≫
      ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ (assoc Y X Z ⊗ₘ 𝟙 W) ◁
        ((assocNat (𝟙 Y) (braid X Z) (𝟙 W)).hom ▷
          ((𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)))) ⊗≫
      ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ (assoc Y X Z ⊗ₘ 𝟙 W) ◁ assoc Y (X ⊗ Z) W ◁
        (tensorLeftIso₃₃ Y (hexR X Z W)).inv ⊗≫
      𝟙 (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ assoc Y (X ⊗ Z) W ≫
          (𝟙 Y ⊗ₘ assoc X Z W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X))
  /-- (4) Axiom (3,1), shuffling one object `W` past `X, Y, Z` (node (4); Stay lines 1338-1507, "This
  equation governs shuffling one object D into three objects A, B, C"; the paper's second "equation
  shuffling one object into three objects"). Both sides are 2-cells from
  `P' = (X ⊗ a^•_{Y,Z,W}) ⊙ a^•_{X,Y⊗Z,W} ⊙ b_{X⊗(Y⊗Z),W} ⊙ a^•_{W,X,Y⊗Z} ⊙ a^•_{W⊗X,Y,Z}` to
  `Q' = (X ⊗ (Y ⊗ b_{Z,W})) ⊙ (X ⊗ a^•_{Y,W,Z}) ⊙ a^•_{X,Y⊗W,Z} ⊙ (a^•_{X,Y,W} ⊗ Z) ⊙ (b_{X⊗Y,W} ⊗ Z) ⊙ (a^•_{W,X,Y} ⊗ Z)`.
  Left side: L1 `π^{•-1}_{W,X,Y,Z}` (`pentRev`); L2 the naturality of `b` at `(a^•_{X,Y,Z}, U_W)`
  (inverse direction); L3 `π^•_{X,Y,Z,W}`; L4 `S_{X⊗Y,Z,W}`; L5 the unit constraint `tensorIdLeft`
  (`U_{X⊗Y} ⊗ b_{Z,W} ≅ (U_X ⊗ U_Y) ⊗ b_{Z,W}`, `tensor.mapId (X, Y)`) followed by the inverse
  naturality of `a^•` at `(U_X, U_Y, b_{Z,W})` (`assocInvNat`); L6 `π^{•-1}_{X,Y,W,Z}`.
  Right side: R1 `S_{X,Y⊗Z,W}`; R2 the unit constraint `tensorIdRight` (`b_{X,W} ⊗ U_{Y⊗Z} ≅
  b_{X,W} ⊗ (U_Y ⊗ U_Z)`, `tensor.mapId (Y, Z)`) followed by the naturality of `a^•` at
  `(b_{X,W}, U_Y, U_Z)`; R3 `π^{•-1}_{X,W,Y,Z}`; R4 `X ⊗ S_{Y,Z,W}` (`tensorLeftIso₃₃`); R5 the
  naturality of `a^•` at `(U_X, b_{Y,W}, U_Z)`; R6 `S⁻¹_{X,Y,W} ⊗ Z` (`tensorRightIso₃₃`). -/
  shuffle_3_1 (X Y Z W : B) :
    𝟙 ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ braid (X ⊗ (Y ⊗ Z)) W ≫
          assocInv W X (Y ⊗ Z) ≫ assocInv (W ⊗ X) Y Z) ⊗≫
      (𝟙 X ⊗ₘ assocInv Y Z W) ◁ assocInv X (Y ⊗ Z) W ◁ braid (X ⊗ (Y ⊗ Z)) W ◁
        (pentRev W X Y Z).inv ⊗≫
      (𝟙 X ⊗ₘ assocInv Y Z W) ◁ assocInv X (Y ⊗ Z) W ◁
        ((braidNat (assocInv X Y Z) (𝟙 W)).inv ▷
          (assocInv W (X ⊗ Y) Z ≫ (assocInv W X Y ⊗ₘ 𝟙 Z))) ⊗≫
      (pentRev X Y Z W).hom ▷
        (braid ((X ⊗ Y) ⊗ Z) W ≫ assocInv W (X ⊗ Y) Z ≫ (assocInv W X Y ⊗ₘ 𝟙 Z)) ⊗≫
      assocInv X Y (Z ⊗ W) ◁ ((hexS (X ⊗ Y) Z W).hom ▷ (assocInv W X Y ⊗ₘ 𝟙 Z)) ⊗≫
      (assocInv X Y (Z ⊗ W) ◁ (tensorIdLeft X Y (braid Z W)).inv ≫
          (assocInvNat (𝟙 X) (𝟙 Y) (braid Z W)).inv) ▷
        (assocInv (X ⊗ Y) W Z ≫ (braid (X ⊗ Y) W ⊗ₘ 𝟙 Z) ≫ (assocInv W X Y ⊗ₘ 𝟙 Z)) ⊗≫
      (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ◁
        ((pentRev X Y W Z).inv ▷ ((braid (X ⊗ Y) W ⊗ₘ 𝟙 Z) ≫ (assocInv W X Y ⊗ₘ 𝟙 Z))) ⊗≫
      𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫
          (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (braid (X ⊗ Y) W ⊗ₘ 𝟙 Z) ≫ (assocInv W X Y ⊗ₘ 𝟙 Z)) =
    𝟙 ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ braid (X ⊗ (Y ⊗ Z)) W ≫
          assocInv W X (Y ⊗ Z) ≫ assocInv (W ⊗ X) Y Z) ⊗≫
      (𝟙 X ⊗ₘ assocInv Y Z W) ◁ ((hexS X (Y ⊗ Z) W).hom ▷ assocInv (W ⊗ X) Y Z) ⊗≫
      (𝟙 X ⊗ₘ assocInv Y Z W) ◁ (𝟙 X ⊗ₘ braid (Y ⊗ Z) W) ◁ assocInv X W (Y ⊗ Z) ◁
        ((tensorIdRight (braid X W) Y Z).inv ▷ assocInv (W ⊗ X) Y Z ≫
          (assocInvNat (braid X W) (𝟙 Y) (𝟙 Z)).hom) ⊗≫
      (𝟙 X ⊗ₘ assocInv Y Z W) ◁ (𝟙 X ⊗ₘ braid (Y ⊗ Z) W) ◁
        ((pentRev X W Y Z).inv ▷ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z)) ⊗≫
      (tensorLeftIso₃₃ X (hexS Y Z W)).hom ▷
        (assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z)) ⊗≫
      (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ◁ (𝟙 X ⊗ₘ assocInv Y W Z) ◁
        ((assocInvNat (𝟙 X) (braid Y W) (𝟙 Z)).hom ▷
          ((assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z))) ⊗≫
      (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ◁ (𝟙 X ⊗ₘ assocInv Y W Z) ◁ assocInv X (Y ⊗ W) Z ◁
        (tensorRightIso₃₃ (hexS X Y W) Z).inv ⊗≫
      𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫
          (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (braid (X ⊗ Y) W ⊗ₘ 𝟙 Z) ≫ (assocInv W X Y ⊗ₘ 𝟙 Z))
  /-- (5) Axiom (2,2), shuffling `X, Y` past `Z, W` (node (5); Stay lines 1508-1792, "This equation
  governs shuffling two objects A, B into two objects C, D"; the paper's "equation shuffling two
  objects into two objects"). Both sides are 2-cells from
  `P'' = (a^•_{X,Y,Z} ⊗ W) ⊙ (b_{X⊗Y,Z} ⊗ W) ⊙ a_{Z,X⊗Y,W} ⊙ (Z ⊗ b_{X⊗Y,W}) ⊙ (Z ⊗ a^•_{W,X,Y})` to
  `Q'' = a_{X,Y⊗Z,W} ⊙ (X ⊗ a_{Y,Z,W}) ⊙ (X ⊗ b_{Y,Z⊗W}) ⊙ a^•_{X,Z⊗W,Y} ⊙ (b_{X,Z⊗W} ⊗ Y) ⊙ (a_{Z,W,X} ⊗ Y) ⊙ a_{Z,W⊗X,Y}`.
  Left side (four faces): L1 `R⁻¹_{X⊗Y,Z,W}`; L2 `π_1(X,Y,Z,W)` (`pentVar₁`); L3 `π_2(Z,W,X,Y)`
  (`pentVar₂`); L4 `S_{X,Y,Z⊗W}`.
  Right side (fifteen faces): R1 `π_3(Z,X,Y,W)` (`pentVar₃`); R2 `S_{X,Y,Z} ⊗ W` (`tensorRightIso₃₃`);
  R3 `Z ⊗ S_{X,Y,W}` (`tensorLeftIso₃₃`); R4 the naturality of `a` at `(b_{X,Z}, U_Y, U_W)` followed by
  the unit constraint `tensorIdRight` (`b_{X,Z} ⊗ (U_Y ⊗ U_W) ≅ b_{X,Z} ⊗ U_{Y⊗W}`); R5 the inverse
  naturality of `a` at `(U_Z, U_X, b_{Y,W})` followed by the unit constraint `tensorIdLeft`
  (`(U_Z ⊗ U_X) ⊗ b_{Y,W} ≅ U_{Z⊗X} ⊗ b_{Y,W}`); R6 the interchange square `braidInterchange X Y Z W`
  (inverse tensorator, unitors inside `⊗`, tensorator); R7 `π_1(X,Z,Y,W)`; R8 `π_2(Z,X,W,Y)`; R9 the
  naturality of `a` at `(U_X, b_{Y,Z}, U_W)`; R10 the inverse naturality of `a` at `(U_Z, b_{X,W}, U_Y)`;
  R11 the unit constraint `tensorIdLeft` (`U_{X⊗Z} ⊗ b_{Y,W} ≅ (U_X ⊗ U_Z) ⊗ b_{Y,W}`) followed by the
  inverse naturality of `a^•` at `(U_X, U_Z, b_{Y,W})`; R12 the unit constraint `tensorIdRight`
  (`b_{X,Z} ⊗ U_{W⊗Y} ≅ b_{X,Z} ⊗ (U_W ⊗ U_Y)`) followed by the naturality of `a^•` at
  `(b_{X,Z}, U_W, U_Y)`; R13 `X ⊗ R⁻¹_{Y,Z,W}`; R14 `R⁻¹_{X,Z,W} ⊗ Y`; R15 `π_4(X,Z,W,Y)` (`pentVar₄`). -/
  shuffle_2_2 (X Y Z W : B) :
    𝟙 ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ assoc Z (X ⊗ Y) W ≫
          (𝟙 Z ⊗ₘ braid (X ⊗ Y) W) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ⊗≫
      (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ ((hexR (X ⊗ Y) Z W).inv ▷ (𝟙 Z ⊗ₘ assocInv W X Y)) ⊗≫
      (pentVar₁ X Y Z W).hom ▷
        (braid (X ⊗ Y) (Z ⊗ W) ≫ assoc Z W (X ⊗ Y) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ⊗≫
      assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ assoc Y Z W) ◁ assocInv X Y (Z ⊗ W) ◁ braid (X ⊗ Y) (Z ⊗ W) ◁
        (pentVar₂ Z W X Y).hom ⊗≫
      assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ assoc Y Z W) ◁
        ((hexS X Y (Z ⊗ W)).hom ▷ ((assoc Z W X ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y)) ⊗≫
      𝟙 (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ braid Y (Z ⊗ W)) ≫
          assocInv X (Z ⊗ W) Y ≫ (braid X (Z ⊗ W) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫
          assoc Z (W ⊗ X) Y) =
    𝟙 ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ assoc Z (X ⊗ Y) W ≫
          (𝟙 Z ⊗ₘ braid (X ⊗ Y) W) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ⊗≫
      (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ◁
        ((pentVar₃ Z X Y W).hom ▷ ((𝟙 Z ⊗ₘ braid (X ⊗ Y) W) ≫ (𝟙 Z ⊗ₘ assocInv W X Y))) ⊗≫
      (tensorRightIso₃₃ (hexS X Y Z) W).hom ▷
        (assoc (Z ⊗ X) Y W ≫ assoc Z X (Y ⊗ W) ≫ (𝟙 Z ⊗ₘ assocInv X Y W) ≫
          (𝟙 Z ⊗ₘ braid (X ⊗ Y) W) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ⊗≫
      ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ (assocInv X Z Y ⊗ₘ 𝟙 W) ◁ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ◁
        assoc (Z ⊗ X) Y W ◁ assoc Z X (Y ⊗ W) ◁ (tensorLeftIso₃₃ Z (hexS X Y W)).hom ⊗≫
      ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ (assocInv X Z Y ⊗ₘ 𝟙 W) ◁
        (((assocNat (braid X Z) (𝟙 Y) (𝟙 W)).hom ≫
            assoc (X ⊗ Z) Y W ◁ (tensorIdRight (braid X Z) Y W).hom) ▷
          (assoc Z X (Y ⊗ W) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid Y W)) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫
            (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y)))) ⊗≫
      ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ (assocInv X Z Y ⊗ₘ 𝟙 W) ◁ assoc (X ⊗ Z) Y W ◁
        (braid X Z ⊗ₘ 𝟙 (Y ⊗ W)) ◁
        (((assocNat (𝟙 Z) (𝟙 X) (braid Y W)).inv ≫
            (tensorIdLeft Z X (braid Y W)).hom ▷ assoc Z X (W ⊗ Y)) ▷
          ((𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y)))) ⊗≫
      ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ (assocInv X Z Y ⊗ₘ 𝟙 W) ◁ assoc (X ⊗ Z) Y W ◁
        ((braidInterchange X Y Z W).hom ▷
          (assoc Z X (W ⊗ Y) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y)))) ⊗≫
      ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁
        ((pentVar₁ X Z Y W).hom ▷
          ((𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ≫ (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ≫ assoc Z X (W ⊗ Y) ≫
            (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y)))) ⊗≫
      ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ assoc X (Z ⊗ Y) W ◁ (𝟙 X ⊗ₘ assoc Z Y W) ◁
        assocInv X Z (Y ⊗ W) ◁ (𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ◁ (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ◁
        ((pentVar₂ Z X W Y).hom ▷ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y))) ⊗≫
      (assocNat (𝟙 X) (braid Y Z) (𝟙 W)).hom ▷
        ((𝟙 X ⊗ₘ assoc Z Y W) ≫ assocInv X Z (Y ⊗ W) ≫ (𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ≫
          (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ≫ assocInv (Z ⊗ X) W Y ≫ (assoc Z X W ⊗ₘ 𝟙 Y) ≫
          assoc Z (X ⊗ W) Y ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y))) ⊗≫
      assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ◁ (𝟙 X ⊗ₘ assoc Z Y W) ◁
        assocInv X Z (Y ⊗ W) ◁ (𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ◁ (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ◁
        assocInv (Z ⊗ X) W Y ◁ (assoc Z X W ⊗ₘ 𝟙 Y) ◁ (assocNat (𝟙 Z) (braid X W) (𝟙 Y)).inv ⊗≫
      assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ◁ (𝟙 X ⊗ₘ assoc Z Y W) ◁
        ((assocInv X Z (Y ⊗ W) ◁ (tensorIdLeft X Z (braid Y W)).inv ≫
            (assocInvNat (𝟙 X) (𝟙 Z) (braid Y W)).inv) ▷
          ((braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ≫ assocInv (Z ⊗ X) W Y ≫ (assoc Z X W ⊗ₘ 𝟙 Y) ≫
            ((𝟙 Z ⊗ₘ braid X W) ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y)) ⊗≫
      assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ◁ (𝟙 X ⊗ₘ assoc Z Y W) ◁
        (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ◁ assocInv X Z (W ⊗ Y) ◁
        (((tensorIdRight (braid X Z) W Y).inv ▷ assocInv (Z ⊗ X) W Y ≫
            (assocInvNat (braid X Z) (𝟙 W) (𝟙 Y)).hom) ▷
          ((assoc Z X W ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid X W) ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y)) ⊗≫
      assoc X (Y ⊗ Z) W ◁
        ((tensorLeftIso₃₃ X (hexR Y Z W)).inv ▷
          (assocInv X Z (W ⊗ Y) ≫ assocInv (X ⊗ Z) W Y ≫ ((braid X Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫
            (assoc Z X W ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid X W) ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y)) ⊗≫
      assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ assoc Y Z W) ◁ (𝟙 X ⊗ₘ braid Y (Z ⊗ W)) ◁
        (𝟙 X ⊗ₘ assoc Z W Y) ◁ assocInv X Z (W ⊗ Y) ◁ assocInv (X ⊗ Z) W Y ◁
        ((tensorRightIso₃₃ (hexR X Z W) Y).inv ▷ assoc Z (W ⊗ X) Y) ⊗≫
      assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ assoc Y Z W) ◁ (𝟙 X ⊗ₘ braid Y (Z ⊗ W)) ◁
        ((pentVar₄ X Z W Y).hom ▷
          ((braid X (Z ⊗ W) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y)) ⊗≫
      𝟙 (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ braid Y (Z ⊗ W)) ≫
          assocInv X (Z ⊗ W) Y ≫ (braid X (Z ⊗ W) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫
          assoc Z (W ⊗ X) Y)
  /-- (6) The Breen axiom (node (6); Stay lines 1793-1940, "the Breen polytope"; the paper's "equation
  relating multiple applications of b"). Both sides are 2-cells from
  `Y = a^•_{X,Y,Z} ⊙ (b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z}) ⊙ a^•_{Y,Z,X} ⊙ (b_{Y,Z} ⊗ X)` to
  `Z = (X ⊗ b_{Y,Z}) ⊙ a^•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y) ⊙ a_{Z,X,Y} ⊙ (Z ⊗ b_{X,Y}) ⊙ a^•_{Z,Y,X}` (the two sides
  of the Yang–Baxter hexagon with associators).
  Left side: L1 `R_1(X,Y,Z)⁻¹` (`hexRVar₁`); L2 the naturality of `b` at `(U_X, b_{Y,Z})` (inverse
  direction); L3 `R_1(X,Z,Y)`. Right side: R1 `S'_1(Y,X,Z)⁻¹` (`hexSVarFirst`); R2 the naturality of
  `b` at `(b_{X,Y}, U_Z)`; R3 `S''_1(X,Y,Z)` (`hexSVarLast`). No constraint cell of `⊗` occurs. -/
  breen (X Y Z : B) :
    𝟙 (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫
          (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
      (hexRVar₁ X Y Z).inv ▷ (braid Y Z ⊗ₘ 𝟙 X) ⊗≫
      (braidNat (𝟙 X) (braid Y Z)).inv ⊗≫
      (𝟙 X ⊗ₘ braid Y Z) ◁ (hexRVar₁ X Z Y).hom ⊗≫
      𝟙 ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫
          (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) =
    𝟙 (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫
          (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
      assocInv X Y Z ◁ (braid X Y ⊗ₘ 𝟙 Z) ◁ (hexSVarFirst Y X Z).inv ⊗≫
      assocInv X Y Z ◁ ((braidNat (braid X Y) (𝟙 Z)).hom ▷ assocInv Z Y X) ⊗≫
      (hexSVarLast X Y Z).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) ⊗≫
      𝟙 ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫
          (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)

end Cattrace
