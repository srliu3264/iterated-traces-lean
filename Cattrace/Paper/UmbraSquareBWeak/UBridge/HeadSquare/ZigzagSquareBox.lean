import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.ZigzagSquareMidNatural
import Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.ZigzagSquareSource
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevLambdaMirror
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.ComponentModification

/-!
# ζ in sink form is a modification in its third object, the 1-cell read into the source

Two definitions and one theorem, proved, no `sorry` (proved by SHEAF G3 hand TT for G4, 2026-12-02). Raw events: arbitrary 1-cells
`c : I ⟶ A' ⊗ X` (a source) and `e : Y ⊗ A' ⟶ I` (a sink), no relation between them, no datum, no triangle 2-cell. `I` is the unit 0-cell,
`U_W` the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `L`, `R` the unitors, `L•`, `R•` their adjoint
inverses. `IsModif n n' θ θ'` (`Cattrace.Bicategory.ComponentModification`) is the modification axiom at one 1-cell,
`x ◁ θ ≫ n'.hom = n.hom ≫ θ' ▷ y`, for squares `n : x ≫ s ≅ t ≫ y`, `n' : x ≫ s' ≅ t' ≫ y`.

ζ in sink form at three 0-cells is the cell of `Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`

`zigzagBraidedSnkGen c e : R•_Y ⊙ (U_Y ⊗ c) ⊙ a•_{Y,A',X} ⊙ (e ⊗ U_X) ⊙ L_X ≅ L•_Y ⊙ ((c ⊙ b_{A',X}) ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ (b_{A',Y} ⊙ e)) ⊙ R_X`,

from the upper zigzag of the pair `(c, e)` to the lower zigzag of the braided pair. For `f : X ⟶ X₁`, the source at `X₁` is taken to be
`c ≫ (𝟙 A' ⊗ₘ f)`, the 1-cell `f` read into the source.

* `zbUpperNat c e f` — the square of the upper zigzag along `f`, `U_Y ⊙ (upper zigzag at X₁) ≅ (upper zigzag at X) ⊙ f`: the pasting of the
  squares of its five letters — the identity square of `R•_Y`, `zbSrcNat Y c (𝟙 A' ⊗ₘ f)` (the tensorator of the source) and the square
  `zbMidSnkSrcNat f e` of `a•`, the sink and `L`.
* `zbLowerNat c e f` — the square of the lower zigzag along `f`: the identity square of `L•_Y`, `zbSrcBraidedNat Y c (braidNat (𝟙 A') f)` (the
  1-cell `f` through the pair crossing `b_{A',−}`, under `− ⊗ U_Y`), `assocNat f (𝟙 A') (𝟙 Y)`, the square of the braided sink under `f ⊗ −`
  and `runitNat f`.
* **`zigzagBraidedSnkGen_isModif c e f`**:
  `IsModif (zbUpperNat c e f) (zbLowerNat c e f) (zigzagBraidedSnkGen (c ≫ (𝟙 A' ⊗ₘ f)) e).hom (zigzagBraidedSnkGen c e).hom` — ζ in sink
  form at the source with `f` read in, whiskered by `U_Y` and followed by the square of the lower zigzag, equals the square of the upper
  zigzag followed by ζ in sink form at `c`, whiskered by `f`.

**The class and the namespace.** Typed over and binds `SymmetricMonoidalBicategoryWeak`, the class of `zigzagBraidedSnkGen`; the
namespace is `Cattrace.ZigzagBraided`.

**Proof.** Each of the five cells of `zigzagBraidedSnkGen` is a modification between the matching pastings of squares:
`sinkSlideUp_isModif` (the sink slide) and `zbThetaSnk_isModif` at `(𝟙 Y, 𝟙 A', f)` (the two hexagons and the syllepsis), both of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.ZigzagSquareMidNatural`; the landed
`tensorLeftComp_whiskerNatLeft_isModif_weak` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevLambdaMirror`: the
tensorator at the sink is natural in its strand); `zbSrcSnk_isModif` (the source slide at the composite source) and
`zbSrcTensor_isModif` (the tensorator at the source), of
`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.ZigzagSquareSource`. They are whiskered by `IsModif.whiskerLeft`,
`IsModif.whiskerRight` and glued by `IsModif.bicategoricalIsoComp`; the structural 2-cells between the factors satisfy the axiom by
bicategorical coherence (the tactic `bicategory`).

**Source.** No document states it; it is the naturality of the structural comparison ζ of the two zigzags in the 0-cell at which the
zigzag ends.

**The consumer.** `ShadowEventsUpper.headZigzagBox` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.ZigzagSquare`), at the
events of `S` and `f = N`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Cattrace.MonoidalBicategory Pseudofunctor.StrongTrans

namespace Cattrace.ZigzagBraided

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
variable {A' Y X X₁ : B} (c : unitObj B ⟶ A' ⊗ X) (e : Y ⊗ A' ⟶ unitObj B) (f : X ⟶ X₁)

/-- The square of the upper zigzag at three 0-cells along `f : X ⟶ X₁`, the source at `X₁` being `c ≫ (𝟙 A' ⊗ₘ f)`. -/
def zbUpperNat :
    𝟙 Y ≫ (runitInv Y ≫ (𝟙 Y ⊗ₘ (c ≫ (𝟙 A' ⊗ₘ f))) ≫ assocInv Y A' X₁ ≫ (e ⊗ₘ 𝟙 X₁) ≫ lunit X₁) ≅
      (runitInv Y ≫ (𝟙 Y ⊗ₘ c) ≫ assocInv Y A' X ≫ (e ⊗ₘ 𝟙 X) ≫ lunit X) ≫ f :=
  compNat (idNat (runitInv Y)).symm (compNat (zbSrcNat Y c (𝟙 A' ⊗ₘ f)) (zbMidSnkSrcNat f e))

/-- The square of the lower zigzag of the braided pair at three 0-cells along `f : X ⟶ X₁`. -/
def zbLowerNat :
    𝟙 Y ≫ (lunitInv Y ≫ (((c ≫ (𝟙 A' ⊗ₘ f)) ≫ braid A' X₁) ⊗ₘ 𝟙 Y) ≫ assoc X₁ A' Y ≫
        (𝟙 X₁ ⊗ₘ (braid A' Y ≫ e)) ≫ runit X₁) ≅
      (lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X) ≫ f :=
  compNat (idNat (lunitInv Y)).symm (compNat (zbSrcBraidedNat Y c (braidNat (𝟙 A') f))
    (compNat (assocNat f (𝟙 A') (𝟙 Y))
      (compNat (whiskerNatLeft f (compNat (braidNat (𝟙 A') (𝟙 Y)) (zbSinkNat e))) (runitNat f))))

/-- **ζ in sink form is a modification in its third object**, the 1-cell `f` read into the source. -/
theorem zigzagBraidedSnkGen_isModif :
    IsModif (zbUpperNat c e f) (zbLowerNat c e f)
      (zigzagBraidedSnkGen (c ≫ (𝟙 A' ⊗ₘ f)) e).hom (zigzagBraidedSnkGen c e).hom := by
  unfold zigzagBraidedSnkGen zbUpperNat zbLowerNat zbMidSnkSrcNat
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp
    -- the sink slide
    ((sinkSlideUp_isModif f (zbSinkNat e)).whiskerLeft
      (compNat (idNat (runitInv Y)).symm (compNat (zbSrcNat Y c (𝟙 A' ⊗ₘ f)) (assocInvNat (𝟙 Y) (𝟙 A') f)))) ?_
    (IsModif.bicategoricalIsoComp
    -- `Θ^{snk}`
    (((zbThetaSnk_isModif (𝟙 Y) (𝟙 A') f).whiskerRight
      (compNat (whiskerNatLeft f (zbSinkNat e)) (runitNat f))).whiskerLeft
      (compNat (idNat (runitInv Y)).symm (zbSrcNat Y c (𝟙 A' ⊗ₘ f)))) ?_
    (IsModif.bicategoricalIsoComp
    -- the source slide
    ((zbSrcSnk_isModif Y c (𝟙 A' ⊗ₘ f)).whiskerRight
      (compNat (whiskerNatRight (braidNat (𝟙 A') f) (𝟙 Y)) (compNat (assocNat f (𝟙 A') (𝟙 Y))
        (compNat (whiskerNatLeft f (braidNat (𝟙 A') (𝟙 Y)))
          (compNat (whiskerNatLeft f (zbSinkNat e)) (runitNat f)))))) ?_
    (IsModif.bicategoricalIsoComp
    -- the tensorator at the source
    (((zbSrcTensor_isModif Y c (braidNat (𝟙 A') f)).whiskerRight
      (compNat (assocNat f (𝟙 A') (𝟙 Y)) (compNat (whiskerNatLeft f (braidNat (𝟙 A') (𝟙 Y)))
        (compNat (whiskerNatLeft f (zbSinkNat e)) (runitNat f))))).whiskerLeft (idNat (lunitInv Y)).symm) ?_
    (IsModif.bicategoricalIsoComp
    -- the tensorator at the sink
    (((tensorLeftComp_whiskerNatLeft_isModif_weak (braidNat (𝟙 A') (𝟙 Y)) (zbSinkNat e) f).whiskerRight
      (runitNat f)).whiskerLeft
      (compNat (idNat (lunitInv Y)).symm
        (compNat (zbSrcBraidedNat Y c (braidNat (𝟙 A') f)) (assocNat f (𝟙 A') (𝟙 Y))))) ?_
    (IsModif.id _))))))
  all_goals
    unfold IsModif
    simp only [compNat_hom, Iso.symm_hom, idNat_inv]
    bicategory

end Cattrace.ZigzagBraided
