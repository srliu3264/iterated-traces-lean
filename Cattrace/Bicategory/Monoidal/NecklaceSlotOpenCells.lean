import Cattrace.Bicategory.Monoidal.NecklaceSlotOpen

/-!
# The cells of the opened slot content's moves (helpers of the pentagon residues, G3; PIECES.md)

The engine's canonical event shapes as abbreviations (`crossEv`, `sinkEv`, `srcEv`, `slotEv`, `nestG`, `srcTopEv`: the 1-cells
`NEvCore.eval` and the slot's F-form write), and the moves of a CROSSING event on the top pair that the opened content needs and that
no landed brick covers: `crossPast` (a crossing on the top pair past an event on the rest, the non-endomorphism form of `slotPast`),
`crossTopInsert` (a bare crossing and a source inserted below the pair, the form of `slotTopInsert`), `crossTopSinkPast` (a top-pair
sink under the pair and a bare crossing, the form of `slotTopSinkPast`). Each is the pasting of the unit constraints of `⊗`, the
naturality of the associators and ONE `blockInterchange` of the crossing with the other event — under the quasistrict fields a cast
(the interchanger at a braiding component), so that in the slot-move-kind lemmas (`NecklaceSlotMoveFour/*`) the genuine Σ cells are
exactly the sink's and the source's moves (`sinkBottomPast`, `srcBottomPast`, `srcEmptyPast`, …).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- A crossing `b` on the top pair over the rest `R`: the `cross` event's 1-cell (left-nested, as `Word.eval` writes it). -/
abbrev crossEv {y₁ y₂ z₁ z₂ : B} (b : y₁ ⊗ y₂ ⟶ z₁ ⊗ z₂) (R : B) : y₁ ⊗ (y₂ ⊗ R) ⟶ z₁ ⊗ (z₂ ⊗ R) :=
  (assocInv y₁ y₂ R ≫ (b ⊗ₘ 𝟙 R)) ≫ assoc z₁ z₂ R

/-- A sink `F` on the top pair over the rest `R` (`NEvCore.sink`). -/
abbrev sinkEv {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (R : B) : y₁ ⊗ (y₂ ⊗ R) ⟶ R :=
  assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R

/-- A source `S` inserted on top of the rest `R` (`NEvCore.src`). -/
abbrev srcEv {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (R : B) : R ⟶ z₁ ⊗ (z₂ ⊗ R) :=
  lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R

/-- The slot's F-form: a 1-cell `Z` on the top pair over the rest `R` (right-nested, as the engine writes a slot). -/
abbrev slotEv {y₁ y₂ z₁ z₂ : B} (Z : y₁ ⊗ y₂ ⟶ z₁ ⊗ z₂) (R : B) : y₁ ⊗ (y₂ ⊗ R) ⟶ z₁ ⊗ (z₂ ⊗ R) :=
  assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R

/-- An event `G` on the rest under the top pair `(y₁, y₂)`. -/
abbrev nestG (y₁ y₂ : B) {R R' : B} (G : R ⟶ R') : y₁ ⊗ (y₂ ⊗ R) ⟶ y₁ ⊗ (y₂ ⊗ R') :=
  𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)

/-- A source `S'` inserted below the pair `(y₁, y₂)` which is the whole stacking (`NEvCore.srcTop` under `y₁`). -/
abbrev srcTopEv (y₁ y₂ : B) {z : B} (S' : unitObj B ⟶ z) : y₁ ⊗ y₂ ⟶ y₁ ⊗ (y₂ ⊗ z) :=
  𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S'))

/-- A top-pair sink `F'` consuming the rest `W` under the pair `(y₁, y₂)` (`NEvCore.sinkTop` under `y₁`). -/
abbrev sinkTopEv (y₁ y₂ : B) {W : B} (F' : W ⟶ unitObj B) : y₁ ⊗ (y₂ ⊗ W) ⟶ y₁ ⊗ y₂ :=
  𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ F') ≫ runit y₂)

/-- A crossing `b` on the top pair and an event `G` on the rest below it commute (`slotPast` for a non-endomorphism content):
the naturality of `a•`, `a` at `(U, U, G)`, the unit constraint of `⊗`, and `blockInterchange b G`. -/
def crossPast {y₁ y₂ z₁ z₂ R R' : B} (b : y₁ ⊗ y₂ ⟶ z₁ ⊗ z₂) (G : R ⟶ R') :
    nestG y₁ y₂ G ≫ crossEv b R' ≅ crossEv b R ≫ nestG z₁ z₂ G :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 y₁) (𝟙 y₂) G ≪≫ whiskerLeftIso (assocInv y₁ y₂ R) (tensorIdLeft y₁ y₂ G))
      ((b ⊗ₘ 𝟙 R') ≫ assoc z₁ z₂ R') ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ R) (whiskerRightIso (blockInterchange b G) (assoc z₁ z₂ R')) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ R) (whiskerLeftIso (b ⊗ₘ 𝟙 R)
      (whiskerRightIso (tensorIdLeft z₁ z₂ G).symm (assoc z₁ z₂ R') ≪≫ assocNat (𝟙 z₁) (𝟙 z₂) G)) ≪⊗≫
    Iso.refl _

/-- A bare crossing `b` (the pair the whole stacking) and a source `S'` inserted below the pair commute (`slotTopInsert` for a
non-endomorphism content): `topInsertUnnest`, the naturality of `R•` at `b`, `blockInterchange b S'`, the unit of `a`. -/
def crossTopInsert {y₁ y₂ z₁ z₂ z : B} (b : y₁ ⊗ y₂ ⟶ z₁ ⊗ z₂) (S' : unitObj B ⟶ z) :
    b ≫ srcTopEv z₁ z₂ S' ≅ srcTopEv y₁ y₂ S' ≫ crossEv b z :=
  whiskerLeftIso b (topInsertUnnest z₁ z₂ S') ≪⊗≫
    whiskerRightIso (runitInvNaturality b) ((𝟙 (z₁ ⊗ z₂) ⊗ₘ S') ≫ assoc z₁ z₂ z) ≪⊗≫
    whiskerLeftIso (runitInv (y₁ ⊗ y₂)) (whiskerRightIso (blockInterchange b S').symm (assoc z₁ z₂ z)) ≪⊗≫
    whiskerLeftIso (runitInv (y₁ ⊗ y₂)) (whiskerLeftIso (𝟙 (y₁ ⊗ y₂) ⊗ₘ S')
      ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit y₁ y₂ z) ((b ⊗ₘ 𝟙 z) ≫ assoc z₁ z₂ z))) ≪⊗≫
    whiskerRightIso (topInsertUnnest y₁ y₂ S').symm (crossEv b z) ≪⊗≫ Iso.refl _

/-- A top-pair sink `F'` under the pair and then a bare crossing `b` is the crossing over the rest `W` and then the sink
(`slotTopSinkPast` for a non-endomorphism content): `topPairUnnest`, the naturality of `R` at `b`, `blockInterchange b F'`, the unit
of `a`. -/
def crossTopSinkPast {y₁ y₂ z₁ z₂ W : B} (b : y₁ ⊗ y₂ ⟶ z₁ ⊗ z₂) (F' : W ⟶ unitObj B) :
    sinkTopEv y₁ y₂ F' ≫ b ≅ crossEv b W ≫ sinkTopEv z₁ z₂ F' :=
  whiskerRightIso (topPairUnnest y₁ y₂ F') b ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ W) (whiskerLeftIso (𝟙 (y₁ ⊗ y₂) ⊗ₘ F') (runitNat b).symm) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ W) (whiskerRightIso (blockInterchange b F') (runit (z₁ ⊗ z₂))) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ W) (whiskerLeftIso (b ⊗ₘ 𝟙 W)
      (whiskerRightIso (assocUnit z₁ z₂ W) ((𝟙 (z₁ ⊗ z₂) ⊗ₘ F') ≫ runit (z₁ ⊗ z₂)))) ≪⊗≫
    whiskerLeftIso (crossEv b W) (topPairUnnest z₁ z₂ F').symm ≪⊗≫ Iso.refl _

end MonoidalBicategory

end Cattrace
