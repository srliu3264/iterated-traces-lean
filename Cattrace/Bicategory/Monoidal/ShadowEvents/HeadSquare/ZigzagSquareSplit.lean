import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR1
import Cattrace.Bicategory.Monoidal.StructureCellsTransport
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.TransportSquare

/-!
# The split of a composite under `− ⊗ U_W`, and the cells it transports

One definition and five theorems, proved, no `sorry` (proved by SHEAF G3 hand TT for G4, 2026-12-02). Arbitrary 1-cells of a weak
monoidal bicategory: no braiding, no event. `U_W` is the identity 1-cell of the 0-cell `W`; a 1-cell `f` under `− ⊗ U_W` is `f ⊗ₘ 𝟙 W`, a
2-cell `θ` under it is `(tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W))`, and `Transports e e' ξ ζ` is the transport square `ξ ≫ e'.hom = e.hom ≫ ζ` of
`Cattrace.Bicategory.TransportSquare`.

* `trSplit W ef eg : (f ≫ g) ⊗ₘ 𝟙 W ≅ f' ≫ g'`, for `ef : f ⊗ₘ 𝟙 W ≅ f'` and `eg : g ⊗ₘ 𝟙 W ≅ g'` — the split of a composite: the inverse of the
  tensorator `tensorRightComp f g W`, then `ef` on the first factor and `eg` on the second. With `Iso.refl` at the letters, the nested
  `trSplit`s along the bracketing of a word split the word under `− ⊗ U_W` into its letters under `− ⊗ U_W`.
* `trSplit_transports_whiskerLeft ef h` — if `eg`, `eg₂` transport `θ` under `− ⊗ U_W` to `ζ` (the hypothesis `h`), then `trSplit W ef eg`,
  `trSplit W ef eg₂` transport `f ◁ θ` under `− ⊗ U_W` to `f' ◁ ζ`.
* `trSplit_transports_whiskerRight h eg` — if `ef`, `ef₂` transport `θ` under `− ⊗ U_W` to `ζ`, then `trSplit W ef eg`, `trSplit W ef₂ eg`
  transport `θ ▷ g` under `− ⊗ U_W` to `ζ ▷ g'`.
* `trSplit_transports_associator ef eg eh` — the splits of the two bracketings of three factors, `trSplit W (trSplit W ef eg) eh` and
  `trSplit W ef (trSplit W eg eh)`, transport the associator `α_ f g h` under `− ⊗ U_W` (written `(trWhisk (α_ f g h) W).hom`) to the
  associator `α_ f' g' h'` of the three split factors. `trSplit_transports_associator_inv`: the same for the two inverse associators,
  the two splits exchanged.
* `Transports.of_iso_inv` (any category) — a transport square between the `hom`s of two isomorphisms gives the transport square
  between their inverses, the two transporting isomorphisms exchanged.

**The class and the namespace.** `trSplit` is typed over `MonoidalBicategoryWeak`, and the four rules bind it; they are in the
namespace `Cattrace.MonoidalBicategory`. `Transports.of_iso_inv` is in `Cattrace`.

**Proof.** The two whisker rules: the naturality of the tensorator in each of its 1-cells, `tensorRightComp_transports_right` and
`tensorRightComp_transports_left` (`Cattrace.Bicategory.Monoidal.StructureCellsTransport`), and the interchange law in the forms
`Transports.whiskerRight_exchange`, `Transports.whiskerLeft_exchange`, composed by `Transports.symm`, `Transports.trans`,
`Transports.whiskerLeft`, `Transports.whiskerRight` (`Cattrace.Bicategory.TransportSquare`). The associator rule:
`trWhisk_associator_weak` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR1`), one interchange
(Mathlib's `whisker_exchange`) and bicategorical coherence (the tactic `bicategory`).

**Source.** No document states them; they are the pseudofunctoriality of `− ⊗ U_W` on composites, written for the calculus of transport
squares.

**The consumer.** `headZigzagLowPush_transports` and `headZigzagUpChain_transports`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.ZigzagSquareTransport`): the two sides of the zigzag square
`ShadowEventsUpper.HeadZigzagSquare` of the head square, carried through the splits of their words.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

/-- A transport square between the `hom`s of two isomorphisms gives the transport square between their inverses, the transporting
isomorphisms exchanged. -/
theorem Transports.of_iso_inv {C : Type u} [Category.{v} C] {X X' Y Y' : C} {e : X ≅ Y} {e' : X' ≅ Y'} {ξ : X ≅ X'} {ζ : Y ≅ Y'}
    (h : Transports e e' ξ.hom ζ.hom) : Transports e' e ξ.inv ζ.inv := by
  unfold Transports at *
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {X Y Z V : B}

/-- The split of a composite under `− ⊗ U_W`: the inverse tensorator, then the splits of the two factors. -/
def trSplit {f : X ⟶ Y} {g : Y ⟶ Z} (W : B) {f' : X ⊗ W ⟶ Y ⊗ W} {g' : Y ⊗ W ⟶ Z ⊗ W} (ef : f ⊗ₘ 𝟙 W ≅ f')
    (eg : g ⊗ₘ 𝟙 W ≅ g') : (f ≫ g) ⊗ₘ 𝟙 W ≅ f' ≫ g' :=
  (tensorRightComp f g W).symm ≪≫ whiskerRightIso ef (g ⊗ₘ 𝟙 W) ≪≫ whiskerLeftIso f' eg

variable {W : B}

/-- A transported cell of the second factor, whiskered on the left by the first factor. -/
theorem trSplit_transports_whiskerLeft {f : X ⟶ Y} {g g₂ : Y ⟶ Z} {f' : X ⊗ W ⟶ Y ⊗ W} {g' g₂' : Y ⊗ W ⟶ Z ⊗ W}
    (ef : f ⊗ₘ 𝟙 W ≅ f') {eg : g ⊗ₘ 𝟙 W ≅ g'} {eg₂ : g₂ ⊗ₘ 𝟙 W ≅ g₂'} {θ : g ⟶ g₂} {ζ : g' ⟶ g₂'}
    (h : Transports eg eg₂ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W))) ζ) :
    Transports (trSplit W ef eg) (trSplit W ef eg₂) ((tensorFun B).map₂ ((f ◁ θ) ×ₘ 𝟙 (𝟙 W))) (f' ◁ ζ) :=
  (tensorRightComp_transports_right f θ W).symm.trans
    ((Transports.whiskerRight_exchange ef _).trans (Transports.whiskerLeft f' h))

/-- A transported cell of the first factor, whiskered on the right by the second factor. -/
theorem trSplit_transports_whiskerRight {f f₂ : X ⟶ Y} {g : Y ⟶ Z} {f' f₂' : X ⊗ W ⟶ Y ⊗ W} {g' : Y ⊗ W ⟶ Z ⊗ W}
    {ef : f ⊗ₘ 𝟙 W ≅ f'} {ef₂ : f₂ ⊗ₘ 𝟙 W ≅ f₂'} {θ : f ⟶ f₂} {ζ : f' ⟶ f₂'}
    (h : Transports ef ef₂ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W))) ζ) (eg : g ⊗ₘ 𝟙 W ≅ g') :
    Transports (trSplit W ef eg) (trSplit W ef₂ eg) ((tensorFun B).map₂ ((θ ▷ g) ×ₘ 𝟙 (𝟙 W))) (ζ ▷ g') :=
  (tensorRightComp_transports_left θ g W).symm.trans
    ((Transports.whiskerRight h _).trans (Transports.whiskerLeft_exchange ζ eg))

/-- The associator of three factors is transported to the associator of their splits. -/
theorem trSplit_transports_associator {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ V} {f' : X ⊗ W ⟶ Y ⊗ W} {g' : Y ⊗ W ⟶ Z ⊗ W}
    {h' : Z ⊗ W ⟶ V ⊗ W} (ef : f ⊗ₘ 𝟙 W ≅ f') (eg : g ⊗ₘ 𝟙 W ≅ g') (eh : h ⊗ₘ 𝟙 W ≅ h') :
    Transports (trSplit W (trSplit W ef eg) eh) (trSplit W ef (trSplit W eg eh))
      (trWhisk (α_ f g h) W).hom (α_ f' g' h').hom := by
  unfold Transports trSplit
  rw [trWhisk_associator_weak]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    whiskerLeft_comp]
  rw [whisker_exchange_assoc]
  simp only [whiskerLeft_hom_inv_assoc]
  bicategory

/-- The inverse associator of three factors is transported to the inverse associator of their splits. -/
theorem trSplit_transports_associator_inv {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ V} {f' : X ⊗ W ⟶ Y ⊗ W}
    {g' : Y ⊗ W ⟶ Z ⊗ W} {h' : Z ⊗ W ⟶ V ⊗ W} (ef : f ⊗ₘ 𝟙 W ≅ f') (eg : g ⊗ₘ 𝟙 W ≅ g') (eh : h ⊗ₘ 𝟙 W ≅ h') :
    Transports (trSplit W ef (trSplit W eg eh)) (trSplit W (trSplit W ef eg) eh)
      (trWhisk (α_ f g h) W).inv (α_ f' g' h').inv :=
  Transports.of_iso_inv (trSplit_transports_associator ef eg eh)

end MonoidalBicategory

end Cattrace
