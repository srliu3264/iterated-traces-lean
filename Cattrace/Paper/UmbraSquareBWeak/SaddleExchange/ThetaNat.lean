import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Lemmas
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic

/-!
# (Θ-NAT): the cell `Θ = Cattrace.ZigzagBraided.zbTheta` is a modification

Four theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand SXB, 2026-12-02). (Θ-NAT) is the proposition
`Cattrace.TwoDualizableData.SXThetaNat f g h` of the statement module `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Lemmas`, for
1-cells `f : X ⟶ X′`, `g : Y ⟶ Y′`, `h : Z ⟶ Z′`: the cell `Θ` satisfies the modification axiom at the 1-cell `(f, g, h)` of `B³`.
`sxThetaNat f g h` proves it; the three other theorems are the axiom for three of the four cells `Θ` is made of.

## The cells

`U_X = 𝟙 X`, `b_{X,Y} = braid X Y`, `b_{(f,g)} = braidNat f g`, `a_{X,Y,Z} = assoc X Y Z`, `a•_{X,Y,Z} = assocInv X Y Z`,
`ν_{X,Y} = syllepsis X Y`.

`Θ_{X,Y,Z} = Cattrace.ZigzagBraided.zbTheta X Y Z : b_{X⊗Y,Z} ⊙ a•_{Z,X,Y} ≅ (b_{X,Y} ⊗ U_Z) ⊙ a_{Y,X,Z} ⊙ (U_Y ⊗ b_{X,Z}) ⊙ b_{Y,Z⊗X}`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`) is the composite of four cells, numbered T1–T4 in the docstrings and in the
proof:

* T1 — `hexSVarFirst X Y Z`, the hexagon `S` varied along its first associator (`Cattrace.Bicategory.Monoidal.Weak.Braided`);
* T2 — `Cattrace.ZigzagBraided.zbSyllepsisRight X Y Z : (b_{X,Y} ⊗ U_Z) ⊙ (b_{Y,X} ⊗ U_Z) ≅ 𝟙`, inverted: `ν_{X,Y} ⊗ 1` between the tensorator and the unit
  constraint of `⊗`;
* T3 — `Cattrace.ZigzagBraided.zbHexR Y X Z : a_{Y,X,Z} ⊙ b_{Y,X⊗Z} ≅ ((b_{Y,X} ⊗ U_Z) ⊙ a_{X,Y,Z} ⊙ (U_X ⊗ b_{Y,Z})) ⊙ a•_{X,Z,Y}`, inverted: the hexagon `R`
  solved along its last associator;
* T4 — `braidNat (𝟙 Y) (braid X Z)`, inverted: the pseudonaturality cell `b_{(U_Y, b_{X,Z})}`.

For squares `n : x ⊙ s ≅ t ⊙ y`, `n′ : x ⊙ s′ ≅ t′ ⊙ y` and 2-cells `θ : s ⟹ s′`, `θ′ : t ⟹ t′`, `IsModif n n′ θ θ′` is the equation
`x ◁ θ ; n′ = n ; θ′ ▷ y` (`Cattrace.Bicategory.ComponentModification`); `compNat` pastes two squares vertically, `idNat` is the identity
square, and `whiskerNatRight`, `whiskerNatLeft`, `assocNat`, `assocInvNat` are the squares of `− ⊗ h`, `g ⊗ −`, `a`, `a•`
(`Cattrace.Bicategory.Monoidal.Struct`).

## The theorems

* `sxThetaNat f g h : SXThetaNat f g h` —
  `((f ⊗ g) ⊗ h) ◁ Θ_{X′,Y′,Z′} ; (target square) = (source square) ; Θ_{X,Y,Z} ▷ ((h ⊗ f) ⊗ g)`, where the source square is
  `compNat (braidNat (f ⊗ₘ g) h) (assocInvNat h f g)` and the target square is the pasting of `whiskerNatRight (braidNat f g) h`,
  `assocNat g f h`, `whiskerNatLeft g (braidNat f h)`, `braidNat g (h ⊗ₘ f)`.
* `sxThetaNat_syllepsisRight f g h` (T2) — `Cattrace.ZigzagBraided.zbSyllepsisRight` satisfies the axiom at `(f, g, h)`, from the pasting of
  `whiskerNatRight (braidNat f g) h`, `whiskerNatRight (braidNat g f) h` to `idNat ((f ⊗ₘ g) ⊗ₘ h)`.
* `sxThetaNat_hexR f g h` (T3) — `Cattrace.ZigzagBraided.zbHexR` satisfies the axiom at `(g, f, h)`, from
  `compNat (assocNat g f h) (braidNat g (f ⊗ₘ h))` to `compNat (hexRTgtNat g f h) (assocInvNat f h g)`.
* `sxThetaNat_braidNat f g h` (T4) — the cells `b_{(U_{Y′}, b_{X′,Z′})}`, `b_{(U_Y, b_{X,Z})}` satisfy the axiom at `(g, (f, h))`, from
  `compNat (whiskerNatLeft g (braidNat f h)) (braidNat g (h ⊗ₘ f))` to
  `compNat (braidNat g (f ⊗ₘ h)) (whiskerNatRight (braidNat f h) g)`.

**The class.** The four theorems are typed over and bind `SymmetricMonoidalBicategoryWeak` (the class of the statement module).

**Proof.** Every step is a landed modification fact. T2: `whiskerRightEquivCounit_isModif`
(`Cattrace.Bicategory.Monoidal.ModificationAxioms`) at `syllepsis_isModif f g` (`Cattrace.Bicategory.Monoidal.ThreeBlockBraiding`).
T3: `hexR_isModif g f h` and `assocUnit_isModif f h g` (`Cattrace.Bicategory.Monoidal.ModificationAxioms`), composed with the structural
cells `IsModif.associator`, `IsModif.associator_inv`, `IsModif.rightUnitor_inv` (`Cattrace.Bicategory.ComponentModification`).
T4: `braidNat_interchange` (`Cattrace.Bicategory.Monoidal.ModificationAxioms`) at the squares `idNat g`, `braidNat f h`.
`sxThetaNat`: T1 is `hexSVarFirst_isModif f g h` (`Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor`); T2, T3, T4 are
inverted and whiskered into their places (`IsModif.symm`, `IsModif.whiskerLeft`, `IsModif.whiskerRight`), and the four are composed by
`IsModif.bicategoricalIsoComp` (`Cattrace.Bicategory.ComponentModification`). Each of the four glue goals between consecutive cells is an
equation between the same whiskered squares in the same order with structural 2-cells between them, closed by the tactic `bicategory`
after `compNat_hom`, `idNat_hom` are unfolded.

**Source.** No document states it; (Θ-NAT) is a proposition of the statement module, and this module is its proof.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')

/-- T2: `ν_{X,Y} ⊗ 1` (the cell `Cattrace.ZigzagBraided.zbSyllepsisRight`) satisfies the modification axiom at `(f, g, h)`, from the two whiskered
braiding squares to the identity square (the landed `whiskerRightEquivCounit_isModif` at the landed `syllepsis_isModif f g`). -/
theorem sxThetaNat_syllepsisRight :
    IsModif (compNat (whiskerNatRight (braidNat f g) h) (whiskerNatRight (braidNat g f) h))
      (idNat ((f ⊗ₘ g) ⊗ₘ h)) (Cattrace.ZigzagBraided.zbSyllepsisRight X' Y' Z').hom (Cattrace.ZigzagBraided.zbSyllepsisRight X Y Z).hom :=
  whiskerRightEquivCounit_isModif (syllepsis_isModif f g) h

/-- T3: the hexagon `R` solved along its last associator (the cell `Cattrace.ZigzagBraided.zbHexR Y X Z`) satisfies the modification axiom at
`(g, f, h)` (the landed `hexR_isModif g f h` and `assocUnit_isModif f h g`; the `hv` step of the landed `hexRVar₁_isModif` without
its first variation). -/
theorem sxThetaNat_hexR :
    IsModif (compNat (assocNat g f h) (braidNat g (f ⊗ₘ h)))
      (compNat (hexRTgtNat g f h) (assocInvNat f h g))
      (Cattrace.ZigzagBraided.zbHexR Y' X' Z').hom (Cattrace.ZigzagBraided.zbHexR Y X Z).hom := by
  unfold Cattrace.ZigzagBraided.zbHexR varSrcLast
  exact (IsModif.rightUnitor_inv _).comp (((assocUnit_isModif f h g).whiskerLeft _).comp
    ((IsModif.associator_inv _ _ _).comp
      (((IsModif.associator _ _ _).comp (hexR_isModif g f h)).whiskerRight _)))

/-- T4: the pseudonaturality cell `b_{(U_Y, b_{X,Z})}` satisfies the modification axiom at `(g, (f, h))` (the landed
`braidNat_interchange` at the squares `idNat g`, `braidNat f h`). -/
theorem sxThetaNat_braidNat :
    IsModif (compNat (whiskerNatLeft g (braidNat f h)) (braidNat g (h ⊗ₘ f)))
      (compNat (braidNat g (f ⊗ₘ h)) (whiskerNatRight (braidNat f h) g))
      (braidNat (𝟙 Y') (braid X' Z')).hom (braidNat (𝟙 Y) (braid X Z)).hom :=
  braidNat_interchange (idNat g) (braidNat f h)

/-- **(Θ-NAT)**: the cell `Θ_{X,Y,Z} = Cattrace.ZigzagBraided.zbTheta X Y Z` satisfies the modification axiom at a 1-cell `(f, g, h)` of `B³`. -/
theorem sxThetaNat : SXThetaNat f g h := by
  have T1 := hexSVarFirst_isModif f g h
  have T2 := (sxThetaNat_syllepsisRight f g h).symm.whiskerRight (compNat (assocNat f g h) (hexSTgtNat f g h))
  have T3 := (((sxThetaNat_hexR f g h).symm.whiskerRight (whiskerNatRight (braidNat f h) g)).whiskerLeft
    (whiskerNatRight (braidNat f g) h))
  have T4 := (sxThetaNat_braidNat f g h).symm.whiskerLeft
    (compNat (whiskerNatRight (braidNat f g) h) (assocNat g f h))
  unfold SXThetaNat Cattrace.ZigzagBraided.zbTheta
  refine IsModif.bicategoricalIsoComp T1 ?_ (IsModif.bicategoricalIsoComp T2 ?_
    (IsModif.bicategoricalIsoComp T3 ?_ (IsModif.bicategoricalIsoComp T4 ?_ (IsModif.id _))))
  · -- after T1: the identity square is put in front of `a ⊙ hexSTgt` (the place where T2 inserts `(b ⊗ 1)(b ⊗ 1)`)
    unfold IsModif
    simp only [compNat_hom, idNat_hom, hexSTgtNat]
    bicategory
  · -- after T2: `(b_{Y,X} ⊗ 1) ⊙ a ⊙ (1 ⊗ b_{Y,Z})` is re-nested to `hexRTgt Y X Z`, followed by `a•`
    unfold IsModif
    simp only [compNat_hom, hexSTgtNat, hexRTgtNat]
    bicategory
  · -- after T3: `b_{Y,X⊗Z} ⊙ (b_{X,Z} ⊗ 1)` is re-nested for T4
    unfold IsModif
    simp only [compNat_hom]
    bicategory
  · -- after T4: the target word in its stated nesting
    unfold IsModif
    simp only [compNat_hom]
    bicategory

end TwoDualizableData

end Cattrace
