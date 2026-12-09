import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevLambdaMirror
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.ComponentModification

/-!
# The sink half of ζ in sink form, `Cattrace.ZigzagBraided.zbMidSnkGen X e`, is a modification in its third object

Three definitions and five theorems, proved, no `sorry` (proved by SHEAF G3 hand TT for G4, 2026-12-02). No event relation, no datum,
no triangle 2-cell. `I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint
inverse, `L`, `R` the unitors, `ν` the syllepsis. `IsModif n n' θ θ'` (`Cattrace.Bicategory.ComponentModification`) is the modification
axiom at one 1-cell, `x ◁ θ ≫ n'.hom = n.hom ≫ θ' ▷ y`, for squares `n : x ≫ s ≅ t ≫ y`, `n' : x ≫ s' ≅ t' ≫ y`; `compNat` pastes two squares.

## The statement

For a sink `e : Y ⊗ A' ⟶ I` the cell of `Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`

`zbMidSnkGen X e : a•_{Y,A',X} ⊙ (e ⊗ U_X) ⊙ L_X ≅ b_{Y,A'⊗X} ⊙ (b_{A',X} ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ (b_{A',Y} ⊙ e)) ⊙ R_X`

has a third object `X`. **`zbMidSnkGen_isModif f e`**: for `f : X ⟶ X₁`,

`IsModif (zbMidSnkSrcNat f e) (zbMidSnkTgtNat f e) (zbMidSnkGen X₁ e).hom (zbMidSnkGen X e).hom` —

`zbMidSnkGen X₁ e` whiskered by `U_Y ⊗ (U_{A'} ⊗ f)` and followed by the square of the target word equals the square of the source word
followed by `zbMidSnkGen X e` whiskered by `f`. The squares are pastings of the pseudonaturality cells of the letters at
`(𝟙 Y, 𝟙 A', f)`:

* `zbSinkNat e : (U_Y ⊗ U_{A'}) ⊙ e ≅ e ⊙ U_I` — the square of the fixed 1-cell `e` at the identities: the unit constraint of `⊗` and two
  unitors;
* `zbMidSnkSrcNat f e` — `assocInvNat (𝟙 Y) (𝟙 A') f`, `whiskerNatRight (zbSinkNat e) f`, `lunitNat f`;
* `zbMidSnkTgtNat f e` — `braidNat (𝟙 Y) (𝟙 A' ⊗ₘ f)`, `whiskerNatRight (braidNat (𝟙 A') f) (𝟙 Y)`, `assocNat f (𝟙 A') (𝟙 Y)`,
  `whiskerNatLeft f (compNat (braidNat (𝟙 A') (𝟙 Y)) (zbSinkNat e))`, `runitNat f`.

## The cells

Each cell of `zbMidSnkGen` is a modification between the matching squares: four lemmas of the module, each at arbitrary 1-cells,
and one landed fact:

* `sinkSlideUp_isModif f q` — the sink slide `sinkSlideUp F X` (`Cattrace.Bicategory.Monoidal.NecklaceMoves`) along `f` and a square
  `q : u ≫ F ≅ F ≫ 𝟙 I` of the sink: the naturality of the unit cell `u_X`, `braidUnitU_naturality f`
  (`Cattrace.Bicategory.Monoidal.BraidingUnit`), and `braidNat_interchange` (`Cattrace.Bicategory.Monoidal.ModificationAxioms`);
* `hexSVarLast_isModif g a f` — the variation `hexSVarLast` of the hexagon `S` (`Cattrace.Bicategory.Monoidal.Weak.Braided`):
  `hexS_isModif`, `assocCounit_isModif` (`Cattrace.Bicategory.Monoidal.ModificationAxioms`); the counterpart of the landed `hexSVar₁_isModif`
  (`Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor`);
* `zbHexRSnk_isModif g a f` — the cell `zbHexRSnk` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`): `hexRVar₁_isModif`
  (`Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor`), `assocCounit_isModif`;
* `zbThetaSnk_isModif g a f` — the cell `zbThetaSnk Y A' X` (the same module) at `g : Y ⟶ Y₁`, `a : A' ⟶ A'₁`, `f : X ⟶ X₁`: the two lemmas
  above, the syllepsis `ν_{Y,A'}` under `U_X ⊗ −` by `whiskerLeftEquivCounit_isModif` (`Cattrace.Bicategory.Monoidal.ModificationAxioms`)
  of the class field `syllepsis_naturality g a`, and `braidNat_interchange` for the pseudonaturality of `b` at `b_{A',X}`;
* the tensorator `tensorLeftComp` in its strand — the landed `tensorLeftComp_whiskerNatLeft_isModif_weak m₁ m₂ G`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevLambdaMirror`): the tensorator `tensorLeftComp W s₁ s₂` is
  natural in the strand `W` along `G : W ⟶ W'` and two squares `m₁`, `m₂`. The module proves nothing about the tensorator.

`zbMidSnkGen_isModif` glues the sink slide, `zbThetaSnk` at `(𝟙 Y, 𝟙 A', f)` and the tensorator by `IsModif.bicategoricalIsoComp`,
`IsModif.whiskerLeft`, `IsModif.whiskerRight`; the structural 2-cells between the factors satisfy the axiom by bicategorical coherence
(the tactic `bicategory`). Nothing new is proved about any cell.

## The class and the namespace

Every statement binds `SymmetricMonoidalBicategoryWeak`, the class over which the cells `zbThetaSnk`, `zbMidSnkGen` are typed. The
proofs use the landed facts named above and the field `syllepsis_naturality`
(`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`). The two lemmas that name no cell of ζ are in the namespace of the library cells
they are about: `Cattrace.BraidedMonoidalBicategory.sinkSlideUp_isModif`, `Cattrace.BraidedMonoidalBicategory.hexSVarLast_isModif`. Every other
declaration of the module is in the namespace `Cattrace.ZigzagBraided`, the namespace of the cells of ζ.

## Source and consumer

No document states it; it is the modification property of a composite of structure cells, each a modification by a landed fact.
The consumer of the module is `Cattrace.ZigzagBraided.zigzagBraidedSnkGen_isModif` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.ZigzagSquareBox`),
which uses the cell lemmas `sinkSlideUp_isModif`, `zbThetaSnk_isModif` and the squares `zbSinkNat`,
`zbMidSnkSrcNat`, and through it the zigzag square `ShadowEventsUpper.headZigzagSquare` of the head square, at `f = N`. The theorem
`zbMidSnkGen_isModif` itself is used by no other module.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Cattrace.MonoidalBicategory Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
variable {A' A'₁ Y Y₁ X X₁ : B} (g : Y ⟶ Y₁) (a : A' ⟶ A'₁) (f : X ⟶ X₁)

/-- `sinkSlideUp F X` is a modification in the strand `X`: along `f : X ⟶ X₁` and a square `q` of the sink `F`, from the
squares of `(F ⊗ U) ⊙ L` to those of `b ⊙ (U ⊗ F) ⊙ R` (`braidUnitU_naturality f`, `braidNat_interchange`). -/
theorem sinkSlideUp_isModif {F : Y ⟶ unitObj B} {u : Y ⟶ Y} (q : u ≫ F ≅ F ≫ 𝟙 (unitObj B)) :
    IsModif (compNat (whiskerNatRight q f) (lunitNat f))
      (compNat (braidNat u f) (compNat (whiskerNatLeft f q) (runitNat f)))
      (sinkSlideUp F X₁).hom (sinkSlideUp F X).hom := by
  have hu : IsModif (lunitNat f) (compNat (braidNat (𝟙 (unitObj B)) f) (runitNat f))
      (braidUnitUIso X₁).inv (braidUnitUIso X).inv :=
    IsModif.symm (θ := braidUnitUIso X₁) (θ' := braidUnitUIso X) (braidUnitU_naturality f)
  have hb := braidNat_interchange q (ρ_ f ≪≫ (λ_ f).symm)
  rw [← whiskerNatRight_eq_postNat, ← whiskerNatLeft_eq_postNat] at hb
  unfold sinkSlideUp
  refine IsModif.bicategoricalIsoComp (hu.whiskerLeft (whiskerNatRight q f)) ?_
    (IsModif.bicategoricalIsoComp (hb.whiskerRight (runitNat f)) ?_ (IsModif.id _))
  all_goals
    unfold IsModif
    simp only [compNat_hom]
    bicategory

/-- The variation `hexSVarLast` of the hexagon `S` is a modification at `(g, a, f)` (`hexS_isModif`, `assocCounit_isModif`; the
twin of `hexSVar₁_isModif`). -/
theorem hexSVarLast_isModif :
    IsModif (compNat (assocInvNat g a f) (braidNat (g ⊗ₘ a) f))
      (compNat (whiskerNatLeft g (braidNat a f))
        (compNat (assocInvNat g f a) (compNat (whiskerNatRight (braidNat g f) a) (assocNat f g a))))
      (hexSVarLast Y₁ A'₁ X₁).hom (hexSVarLast Y A' X).hom := by
  have hv : IsModif (compNat (assocInvNat g a f) (braidNat (g ⊗ₘ a) f))
      (compNat (hexSTgtNat g a f) (assocNat f g a))
      (varSrcLast (assocCounit X₁ Y₁ A'₁).symm (α_ _ _ _ ≪≫ hexS Y₁ A'₁ X₁)).hom
      (varSrcLast (assocCounit X Y A').symm (α_ _ _ _ ≪≫ hexS Y A' X)).hom := by
    unfold varSrcLast
    exact (IsModif.rightUnitor_inv _).comp (((assocCounit_isModif f g a).symm.whiskerLeft _).comp
      ((IsModif.associator_inv _ _ _).comp
        (((IsModif.associator _ _ _).comp (hexS_isModif g a f)).whiskerRight _)))
  unfold hexSVarLast
  refine IsModif.bicategoricalIsoComp hv ?_ (IsModif.id _)
  unfold IsModif
  simp only [compNat_hom, hexSTgtNat]
  bicategory

end BraidedMonoidalBicategory

end Cattrace

namespace Cattrace.ZigzagBraided

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
variable {A' A'₁ Y Y₁ X X₁ : B} (g : Y ⟶ Y₁) (a : A' ⟶ A'₁) (f : X ⟶ X₁)

/-- `zbHexRSnk Y X A'` (the hexagon `R` merged before the associator) is a modification at `(g, f, a)` (`hexRVar₁_isModif`,
`assocCounit_isModif`). -/
theorem zbHexRSnk_isModif :
    IsModif
      (compNat (assocInvNat g f a) (compNat (whiskerNatRight (braidNat g f) a)
        (compNat (assocNat f g a) (whiskerNatLeft f (braidNat g a)))))
      (compNat (braidNat g (f ⊗ₘ a)) (assocNat f a g))
      (zbHexRSnk Y₁ X₁ A'₁).hom (zbHexRSnk Y X A').hom := by
  unfold zbHexRSnk
  refine IsModif.trans (IsModif.rightUnitor_inv _)
    (IsModif.bicategoricalIsoComp ((assocCounit_isModif f a g).symm.whiskerLeft _) ?_
      ((hexRVar₁_isModif g f a).symm.whiskerRight (assocNat f a g)))
  unfold IsModif
  simp only [compNat_hom]
  bicategory

/-- `zbThetaSnk Y A' X` is a modification at `(g, a, f)`: the two hexagons, the syllepsis `ν_{Y,A'}` under `U_X ⊗ −`
(`whiskerLeftEquivCounit_isModif` of `syllepsis_naturality g a`, along `f`), the pseudonaturality of `b` at `b_{A',X}`
(`braidNat_interchange`). -/
theorem zbThetaSnk_isModif :
    IsModif (compNat (assocInvNat g a f) (braidNat (g ⊗ₘ a) f))
      (compNat (braidNat g (a ⊗ₘ f)) (compNat (whiskerNatRight (braidNat a f) g)
        (compNat (assocNat f a g) (whiskerNatLeft f (braidNat a g)))))
      (zbThetaSnk Y₁ A'₁ X₁).hom (zbThetaSnk Y A' X).hom := by
  have hν : IsModif (compNat (braidNat g a) (braidNat a g)) (idNat (g ⊗ₘ a))
      (syllepsis Y₁ A'₁).hom (syllepsis Y A').hom :=
    SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality g a
  have hs : IsModif (idNat (f ⊗ₘ (g ⊗ₘ a)))
      (compNat (whiskerNatLeft f (braidNat g a)) (whiskerNatLeft f (braidNat a g)))
      (zbSyllepsisLeft X₁ Y₁ A'₁).inv (zbSyllepsisLeft X Y A').inv :=
    IsModif.symm (θ := zbSyllepsisLeft X₁ Y₁ A'₁) (θ' := zbSyllepsisLeft X Y A')
      (whiskerLeftEquivCounit_isModif hν f)
  have hb := braidNat_interchange (ρ_ g ≪≫ (λ_ g).symm) (braidNat a f)
  rw [← whiskerNatLeft_eq_postNat, ← whiskerNatRight_eq_postNat] at hb
  unfold zbThetaSnk
  refine IsModif.bicategoricalIsoComp (hexSVarLast_isModif g a f) ?_ (IsModif.bicategoricalIsoComp
    (hs.whiskerLeft (compNat (whiskerNatLeft g (braidNat a f))
      (compNat (assocInvNat g f a) (compNat (whiskerNatRight (braidNat g f) a) (assocNat f g a))))) ?_
    (IsModif.bicategoricalIsoComp
    (((zbHexRSnk_isModif g a f).whiskerRight (whiskerNatLeft f (braidNat a g))).whiskerLeft
      (whiskerNatLeft g (braidNat a f))) ?_
    (IsModif.bicategoricalIsoComp
    (hb.whiskerRight (compNat (assocNat f a g) (whiskerNatLeft f (braidNat a g)))) ?_
    (IsModif.id _))))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat_hom]
    bicategory

/-- The square of a sink `e : Y ⊗ A' ⟶ I` at the identity 1-cells: `(U_Y ⊗ U_{A'}) ⊙ e ≅ e ⊙ U_I` (the unit constraint of `⊗`,
two unitors). -/
def zbSinkNat (e : Y ⊗ A' ⟶ unitObj B) : (𝟙 Y ⊗ₘ 𝟙 A') ≫ e ≅ e ≫ 𝟙 (unitObj B) :=
  whiskerRightIso ((tensorFun B).mapId (Y, A')) e ≪≫ λ_ e ≪≫ (ρ_ e).symm

/-- The pseudonaturality cell of the source word of `zbMidSnkGen − e` at `f`: `a•` at `(𝟙, 𝟙, f)`, the sink, `L` at `f`. -/
def zbMidSnkSrcNat (e : Y ⊗ A' ⟶ unitObj B) :
    (𝟙 Y ⊗ₘ (𝟙 A' ⊗ₘ f)) ≫ (assocInv Y A' X₁ ≫ (e ⊗ₘ 𝟙 X₁) ≫ lunit X₁) ≅
      (assocInv Y A' X ≫ (e ⊗ₘ 𝟙 X) ≫ lunit X) ≫ f :=
  compNat (assocInvNat (𝟙 Y) (𝟙 A') f) (compNat (whiskerNatRight (zbSinkNat e) f) (lunitNat f))

/-- The pseudonaturality cell of the target word of `zbMidSnkGen − e` at `f`: `b` at `(𝟙, 𝟙 ⊗ f)`, `b ⊗ U` at `(𝟙, f)`, `a` at
`(f, 𝟙, 𝟙)`, the braided sink under `f ⊗ −`, `R` at `f`. -/
def zbMidSnkTgtNat (e : Y ⊗ A' ⟶ unitObj B) :
    (𝟙 Y ⊗ₘ (𝟙 A' ⊗ₘ f)) ≫
        (braid Y (A' ⊗ X₁) ≫ (braid A' X₁ ⊗ₘ 𝟙 Y) ≫ assoc X₁ A' Y ≫ (𝟙 X₁ ⊗ₘ (braid A' Y ≫ e)) ≫ runit X₁) ≅
      (braid Y (A' ⊗ X) ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X) ≫ f :=
  compNat (braidNat (𝟙 Y) (𝟙 A' ⊗ₘ f)) (compNat (whiskerNatRight (braidNat (𝟙 A') f) (𝟙 Y))
    (compNat (assocNat f (𝟙 A') (𝟙 Y))
      (compNat (whiskerNatLeft f (compNat (braidNat (𝟙 A') (𝟙 Y)) (zbSinkNat e))) (runitNat f))))

/-- **The sink half in sink form is a modification in its third object**: for a sink `e : Y ⊗ A' ⟶ I` and `f : X ⟶ X₁`,
`zbMidSnkGen X₁ e` whiskered by `U_Y ⊗ (U_{A'} ⊗ f)` and followed by the pseudonaturality cell of the target word equals the
pseudonaturality cell of the source word followed by `zbMidSnkGen X e` whiskered by `f`. Syllepsis 1 | 1. -/
theorem zbMidSnkGen_isModif (e : Y ⊗ A' ⟶ unitObj B) :
    IsModif (zbMidSnkSrcNat f e) (zbMidSnkTgtNat f e) (zbMidSnkGen X₁ e).hom (zbMidSnkGen X e).hom := by
  unfold zbMidSnkGen zbMidSnkSrcNat zbMidSnkTgtNat
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp
    ((sinkSlideUp_isModif f (zbSinkNat e)).whiskerLeft (assocInvNat (𝟙 Y) (𝟙 A') f)) ?_
    (IsModif.bicategoricalIsoComp
    ((zbThetaSnk_isModif (𝟙 Y) (𝟙 A') f).whiskerRight (compNat (whiskerNatLeft f (zbSinkNat e)) (runitNat f))) ?_
    (IsModif.bicategoricalIsoComp
    (((tensorLeftComp_whiskerNatLeft_isModif_weak (braidNat (𝟙 A') (𝟙 Y)) (zbSinkNat e) f).whiskerRight (runitNat f)).whiskerLeft
      (compNat (braidNat (𝟙 Y) (𝟙 A' ⊗ₘ f)) (compNat (whiskerNatRight (braidNat (𝟙 A') f) (𝟙 Y))
        (assocNat f (𝟙 A') (𝟙 Y))))) ?_
    (IsModif.id _))))
  all_goals
    unfold IsModif
    simp only [compNat_hom]
    bicategory

end Cattrace.ZigzagBraided
