import Cattrace.Bicategory.Monoidal.Weak.Braided

/-!
# The fully weak sylleptic monoidal bicategory (Stay)

`Cattrace.SyllepticMonoidalBicategoryStructWeak` (a fully weak braided monoidal bicategory with the syllepsis `ν : b ⊙ b^{sw} ⇛ 1_⊗`, an
invertible modification given by its components `ν_{X,Y} : b_{X,Y} ⊙ b_{Y,X} ≅ 𝟙 (X ⊗ Y)` and its modification axiom) and
`Cattrace.SyllepticMonoidalBicategoryWeak` (with Stay's two axioms, the syllepsis against `R` and against `S`), in the FULLY WEAK sense of
Stay (`ccb.tex` lines 1942-2086), as the paper's Definition 6.10 recalls it (`iterated_traces.tex` lines 1076-1078). DAG node
`def_sylleptic_monoidal_bicategory_weak`. In particular `b_{X,Y} ⊙ b_{Y,X}` is not the identity 1-cell and `ν` is not a cast (in `Morita k`
it is the isomorphism `(B ⊗_k A) ⊗_{B ⊗ A} (A ⊗_k B) ≅ A ⊗_k B`).

The classes and the helpers are the landed text of `Cattrace/Bicategory/Monoidal/Sylleptic.lean` (commit `cf5502b6`: `syllepsisIso`,
`syllepsis_naturality` l. 143-153, the two axioms l. 208-231; the helpers l. 57-128 and 174-195) moved here verbatim on 2026-11-12
under `coord/changes/weak_classes.md` (option (P)), the helpers re-typed over the weak structs with their names and namespaces
unchanged; this is the "ν weak" text of `coord/changes/quasistrict.md` §3b (`lean/.sandbox/G1/quasistrict_fallback/`, 2026-10-30), on
the weak braided class. The quasistrict classes of `Cattrace.Bicategory.Monoidal.Sylleptic` extend these and add the σ block.
-/

universe w v u
open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section SyllepsisData

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The component `b_{X,Y} ⊙ b_{Y,X} : X ⊗ Y → X ⊗ Y` of the composite transformation `b ⊙ b^{sw}`
(node (1): `b^{sw} = b ∘ swap` has components `b_{Y,X}`), the source of the syllepsis. -/
abbrev syllepsisSrc (X Y : B) : X ⊗ Y ⟶ X ⊗ Y :=
  braid X Y ≫ braid Y X

/-- The naturality 2-isomorphism of `b ⊙ b^{sw}` at `(f, g)`:
`(f ⊗ g) ⊙ b_{X',Y'} ⊙ b_{Y',X'} ≅ b_{X,Y} ⊙ b_{Y,X} ⊙ (f ⊗ g)`, the pasting of `b_{(f,g)}` and
`b^{sw}_{(f,g)} = b_{(g,f)}` with the associators of `B` (`compNat`, as Mathlib's `StrongTrans.vcomp`;
node (1): `(b_{(f,g)} ⊙ b_{B',A'}) · (b_{A,B} ⊙ b_{(g,f)})`). -/
def syllepsisSrcNat {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ syllepsisSrc X' Y' ≅ syllepsisSrc X Y ≫ (f ⊗ₘ g) :=
  compNat (braidNat f g) (braidNat g f)

/-- A 2-isomorphism `e : s ≅ t` whiskered on the left by the 0-cell `X` (Stay's "`A e`"): `𝟙 X ⊗ e`. -/
def tensorLeftIso₁₁ (X : B) {Y Z : B} {s t : Y ⟶ Z} (e : s ≅ t) : 𝟙 X ⊗ₘ s ≅ 𝟙 X ⊗ₘ t :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) e)

/-- A 2-isomorphism `e : s ≅ t` whiskered on the right by the 0-cell `W` (Stay's "`e D`"): `e ⊗ 𝟙 W`. -/
def tensorRightIso₁₁ {X Y : B} {s t : X ⟶ Y} (e : s ≅ t) (W : B) : s ⊗ₘ 𝟙 W ≅ t ⊗ₘ 𝟙 W :=
  (tensorFun B).map₂Iso (Iso.prod e (Iso.refl (𝟙 W)))

end SyllepsisData

section HexagonReversals

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- `R^•_{X,Y,Z} : a^•_{Y,Z,X} ⊙ b^•_{X,Y⊗Z} ⊙ a^•_{X,Y,Z} ≅ (Y ⊗ b^•_{X,Z}) ⊙ a^•_{Y,X,Z} ⊙ (b^•_{X,Y} ⊗ Z)`,
the full reversal of the hexagon modification `R_{X,Y,Z}` (the node's `R^•`, used in axiom (3) at
`(Z, X, Y)`; Stay's right-hand diagram, lines 2021-2085): `fullMate` of `R` with the counit of the
source composite (`assocCounit`, `braidCounit`, `assocCounit` by `compCounit₂`) and the unit of the
target composite (`whiskerRightEquivUnit`, `assocUnit`, `whiskerLeftEquivUnit` by `compUnit₂`), the
associator of `B` rebracketing both ends, exactly as `pentRev`. -/
def hexRRev (X Y Z : B) :
    assocInv Y Z X ≫ braidInv X (Y ⊗ Z) ≫ assocInv X Y Z ≅
      (𝟙 Y ⊗ₘ braidInv X Z) ≫ assocInv Y X Z ≫ (braidInv X Y ⊗ₘ 𝟙 Z) :=
  (α_ _ _ _).symm ≪≫
    fullMate
      (compCounit₂ (assocCounit X Y Z) (compCounit₂ (braidCounit X (Y ⊗ Z)) (assocCounit Y Z X)))
      (compUnit₂ (whiskerRightEquivUnit (braidUnit X Y) Z)
        (compUnit₂ (assocUnit Y X Z) (whiskerLeftEquivUnit Y (braidUnit X Z))))
      (hexR X Y Z) ≪≫
    α_ _ _ _

/-- `S^•_{X,Y,Z} : a_{Z,X,Y} ⊙ b^•_{X⊗Y,Z} ⊙ a_{X,Y,Z} ≅ (b^•_{X,Z} ⊗ Y) ⊙ a_{X,Z,Y} ⊙ (X ⊗ b^•_{Y,Z})`, the
full reversal of the hexagon modification `S_{X,Y,Z}` (the node's `S^•`, used in axiom (2) at
`(Y, Z, X)`; Stay's right-hand diagram, lines 1956-2020): `fullMate` of `S` with the counit of the
source composite (`(assocUnit)⁻¹`, `braidCounit`, `(assocUnit)⁻¹`) and the unit of the target
composite (`whiskerLeftEquivUnit`, `(assocCounit)⁻¹`, `whiskerRightEquivUnit`). -/
def hexSRev (X Y Z : B) :
    assoc Z X Y ≫ braidInv (X ⊗ Y) Z ≫ assoc X Y Z ≅
      (braidInv X Z ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braidInv Y Z) :=
  (α_ _ _ _).symm ≪≫
    fullMate
      (compCounit₂ (assocUnit X Y Z).symm
        (compCounit₂ (braidCounit (X ⊗ Y) Z) (assocUnit Z X Y).symm))
      (compUnit₂ (whiskerLeftEquivUnit X (braidUnit Y Z))
        (compUnit₂ (assocCounit X Z Y).symm (whiskerRightEquivUnit (braidUnit X Z) Y)))
      (hexS X Y Z) ≪≫
    α_ _ _ _

end HexagonReversals

end BraidedMonoidalBicategory

open MonoidalBicategory BraidedMonoidalBicategory in
/-- The syllepsis (Campbell–Ponto, Definition 6.10, lines 1076-1077, "an invertible modification ν : b → b"; Stay, `ccb.tex` lines
1942-1954; node `def_sylleptic_monoidal_bicategory_weak` (1)): a fully weak braided monoidal bicategory with an invertible modification
`ν : b ⊙ b^{sw} ⇛ 1_⊗` between transformations `⊗ ⇒ ⊗` of pseudofunctors `B × B → B`, given by its components
`ν_{X,Y} : b_{X,Y} ⊙ b_{Y,X} ≅ 𝟙 (X ⊗ Y)` with the modification axiom (Mathlib's `Modification.naturality` for the vertical composite
`b ⊙ b^{sw}`, naturality `syllepsisSrcNat`, and the identity transformation, naturality `ρ_ ≪≫ λ_.symm`). Stay draws the mate
`v : b_{X,Y} ⇒ b^•_{Y,X}` instead, which is `syllepsisMate` below; the two forms determine each other. The two axioms are in
`Cattrace.SyllepticMonoidalBicategoryWeak`; the quasistrict `Cattrace.SyllepticMonoidalBicategoryStruct` extends this class and adds the σ
block. -/
class SyllepticMonoidalBicategoryStructWeak (B : Type u) [Bicategory.{w, v} B] extends
    BraidedMonoidalBicategoryWeak B where
  /-- The component `ν_{X,Y} : b_{X,Y} ⊙ b_{Y,X} ≅ 𝟙 (X ⊗ Y)` of the syllepsis (node (1); the 2-cell
  the nodes of Theorem 6.18 use; the field is named `syllepsisIso` because `SyllepticMonoidalBicategory`
  re-exports its parents' fields and `syllepsis` is the abbreviation below). -/
  syllepsisIso (X Y : B) : braid X Y ≫ braid Y X ≅ 𝟙 (X ⊗ Y)
  /-- The modification axiom of `ν` at the 1-cell `(f, g)` (node (1):
  `((f ⊗ g) ⊙ ν_{X',Y'}) · ρ°_{f ⊗ g} = (b_{(f,g)} ⊙ b_{Y',X'}) · (b_{X,Y} ⊙ b_{(g,f)}) · (ν_{X,Y} ⊙ (f ⊗ g)) · λ°_{f ⊗ g}`,
  here with `λ°` moved to the left side as `(λ_ _).inv`, Mathlib's shape
  `F f ◁ Γ ≫ (θ.naturality f).hom = (η.naturality f).hom ≫ Γ ▷ G f` with `θ = 1_⊗`). -/
  syllepsis_naturality {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ◁ (syllepsisIso X' Y').hom ≫ (ρ_ (f ⊗ₘ g)).hom ≫ (λ_ (f ⊗ₘ g)).inv =
      (syllepsisSrcNat f g).hom ≫ (syllepsisIso X Y).hom ▷ (f ⊗ₘ g)

namespace SyllepticMonoidalBicategory

open MonoidalBicategory BraidedMonoidalBicategory

section Components

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The component `ν_{X,Y} : b_{X,Y} ⊙ b_{Y,X} ≅ 𝟙 (X ⊗ Y)` of the syllepsis. -/
abbrev syllepsis (X Y : B) : braid X Y ≫ braid Y X ≅ 𝟙 (X ⊗ Y) :=
  SyllepticMonoidalBicategoryStructWeak.syllepsisIso X Y

/-- Stay's syllepsis `v_{X,Y} : b_{X,Y} ≅ b^•_{Y,X}` (lines 1942-1954, drawn between `AB` and `BA`; the
paper's `ν : b → b`), the mate of `ν_{X,Y}` along the adjoint equivalence `b_{Y,X}` by (V3)
(`varSrcLast` with the unit `η^b_{Y,X}`), then the left unitor: node (1),
`v_{A,B} = (b_{A,B} ⊙ η_{b_{B,A}}) · (ν_{A,B} ⊙ b^•_{B,A}) · λ°_{b^•_{B,A}}`. -/
def syllepsisMate (X Y : B) : braid X Y ≅ braidInv Y X :=
  varSrcLast (braidUnit Y X) (syllepsis X Y) ≪≫ λ_ (braidInv Y X)

end Components

end SyllepticMonoidalBicategory

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory in
/-- A sylleptic monoidal bicategory in the fully weak sense (Campbell–Ponto, Definition 6.10, `iterated_traces.tex` lines 1052-1083,
following Stay, `ccb.tex` lines 1942-2087; DAG node `def_sylleptic_monoidal_bicategory_weak`): a fully weak braided monoidal bicategory
with the syllepsis `ν` (`Cattrace.SyllepticMonoidalBicategoryStructWeak`) and Stay's two axioms, "the interaction of the syllepsis with
the `(1,2)` braiding" and "with the `(2,1)` braiding" (the paper's "two equations relating ν and the modifications R and S"), each
written with Stay's `v = syllepsisMate`, the full reversals `S^• = hexSRev`, `R^• = hexRRev` and `v⁻¹` whiskered by a 0-cell
(`tensorRightIso₁₁`, `tensorLeftIso₁₁`). Nothing is strict; the quasistrict `Cattrace.SyllepticMonoidalBicategory` extends this class.
The symmetry axiom is not here. -/
class SyllepticMonoidalBicategoryWeak (B : Type u) [Bicategory.{w, v} B] extends
    SyllepticMonoidalBicategoryStructWeak B where
  /-- (2) The syllepsis against `R` (node (2); Stay lines 1956-2020): for all `X, Y, Z`,
  `R_{X,Y,Z} = (a_{X,Y,Z} ⊙ v_{X,Y⊗Z} ⊙ a_{Y,Z,X}) · S^•_{Y,Z,X} · ((v⁻¹_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ v⁻¹_{X,Z}))`
  as 2-cells `a_{X,Y,Z} ⊙ b_{X,Y⊗Z} ⊙ a_{Y,Z,X} ⇒ (b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z})`: Stay's hexagon
  `S^•` with `v` on its edge `b`, `v⁻¹ C` on its edge `bC` and `B v⁻¹` on its edge `Bb`, pasted to the
  boundary of `R`. -/
  syllepsis_hexR (X Y Z : B) :
    (hexR X Y Z).hom =
      assoc X Y Z ◁ ((syllepsisMate X (Y ⊗ Z)).hom ▷ assoc Y Z X) ≫
        (hexSRev Y Z X).hom ≫
        (tensorRightIso₁₁ (syllepsisMate X Y).symm Z).hom ▷ (assoc Y X Z ≫ (𝟙 Y ⊗ₘ braidInv Z X)) ≫
        (braid X Y ⊗ₘ 𝟙 Z) ◁ assoc Y X Z ◁ (tensorLeftIso₁₁ Y (syllepsisMate X Z).symm).hom
  /-- (3) The syllepsis against `S` (node (3); Stay lines 2021-2085): for all `X, Y, Z`,
  `S_{X,Y,Z} = (a^•_{X,Y,Z} ⊙ v_{X⊗Y,Z} ⊙ a^•_{Z,X,Y}) · R^•_{Z,X,Y} · ((X ⊗ v⁻¹_{Y,Z}) ⊙ a^•_{X,Z,Y} ⊙ (v⁻¹_{X,Z} ⊗ Y))`
  as 2-cells `a^•_{X,Y,Z} ⊙ b_{X⊗Y,Z} ⊙ a^•_{Z,X,Y} ⇒ (X ⊗ b_{Y,Z}) ⊙ a^•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y)`: Stay's
  hexagon `R^•` with `v` on its edge `b`, `A v⁻¹` on its edge `Ab` and `v⁻¹ B` on its edge `bB` (Stay's
  figure labels that edge `Bb`, a slip), pasted to the boundary of `S`. -/
  syllepsis_hexS (X Y Z : B) :
    (hexS X Y Z).hom =
      assocInv X Y Z ◁ ((syllepsisMate (X ⊗ Y) Z).hom ▷ assocInv Z X Y) ≫
        (hexRRev Z X Y).hom ≫
        (tensorLeftIso₁₁ X (syllepsisMate Y Z).symm).hom ▷
          (assocInv X Z Y ≫ (braidInv Z X ⊗ₘ 𝟙 Y)) ≫
        (𝟙 X ⊗ₘ braid Y Z) ◁ assocInv X Z Y ◁ (tensorRightIso₁₁ (syllepsisMate X Z).symm Y).hom

end Cattrace
