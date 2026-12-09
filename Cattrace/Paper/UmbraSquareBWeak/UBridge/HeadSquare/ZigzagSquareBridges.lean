import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.ZigzagSquareMidNatural
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesBridges
import Cattrace.Bicategory.Monoidal.WhiskerNatLean
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.ComponentModification

/-!
# Three bridges of the zigzag square: two squares of a sink in the letters of the openings, and ζ in sink form through its sink half

Four theorems, proved, no `sorry` (proved by SHEAF G3 hand TT for G4, 2026-12-02). No event relation, no syllepsis, no unit
trivialization of the braiding. `I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding. The squares `zbSinkNat`,
`zbMidSnkSrcNat`, `zbMidSnkTgtNat` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.ZigzagSquareMidNatural` are written with
the pseudonaturality cells at identity 1-cells; the cells of the head square that carry a box through a zigzag
(`ShadowEventsUpper.nThroughSinkUpper` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame`, and `ShadowEvents.k10`,
`ShadowEvents.k11` of `Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`) are written with the unit constraints
`tensorIdLeft`, `tensorIdRight` (`Cattrace.Bicategory.Monoidal.Struct`) and `blockInterchange`
(`Cattrace.Bicategory.Monoidal.ShadowRearrangement`). The bridges `whiskerNatRight_zbSinkNat` and `whiskerNatLeft_zbSinkNat_braided`
identify the two spellings.

* `compNat_unitSquares μ₁ μ₂ e n hn` (any bicategory; here `b` is any 1-cell) — two unit squares paste to a unit square: for
  `μ₁ : u₁ ≅ 𝟙`, `μ₂ : u₂ ≅ 𝟙` and a square `n : u₁ ≫ b ≅ b ≫ u₂` whose `hom` is `μ₁` on `b`, two unitors and `μ₂⁻¹` behind `b` (the hypothesis
  `hn`), the pasting of `n` with the unit square of `e` at `μ₂` is the unit square of `b ≫ e` at `μ₁`.
* `whiskerNatRight_zbSinkNat e f` — for a sink `e : Y ⊗ A' ⟶ I` and `f : X ⟶ X₁`: the square of `e` under `− ⊗ f`,
  `whiskerNatRight (zbSinkNat e) f`, is `tensorIdLeft Y A' f` whiskered by `e ⊗ U_{X₁}`, followed by `blockInterchange e f`.
* `whiskerNatLeft_zbSinkNat_braided f e` — the square of the braided sink `b_{A',Y} ⊙ e` under `f ⊗ −`,
  `whiskerNatLeft f (compNat (braidNat (𝟙 A') (𝟙 Y)) (zbSinkNat e))`, is `tensorIdRight f A' Y` whiskered by `U_{X₁} ⊗ (b_{A',Y} ⊙ e)`, followed
  by the inverse of `blockInterchange f (b_{A',Y} ⊙ e)`.
* `zigzagBraidedSnkGen_eq_mid c e` — ζ in sink form (`zigzagBraidedSnkGen c e`,
  `Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`) is its sink half `zbMidSnkGen X e`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`) behind the source `R•_Y ⊙ (U_Y ⊗ c)`, then the source slide `zbSrcSnk Y c`,
  then the tensorator `tensorRightComp c (braid A' X) Y`: three cells in the place of five. The tensorator at the sink, the last cell of
  `zigzagBraidedSnkGen` and of `zbMidSnkGen`, commutes with the source slide and with the tensorator at the source.

**The class and the namespace.** `compNat_unitSquares` holds in any bicategory; it is in the namespace `Cattrace.MonoidalBicategory`,
beside `compNat`. The other three bind `SymmetricMonoidalBicategoryWeak`, the class over which `zbSinkNat` and the cells of ζ are
typed, and are in the namespace `Cattrace.ZigzagBraided`.

**Proof.** `whiskerNatRight_zbSinkNat`: both sides are squares carried through `⊗` — `whiskerNatRight_eq_postNat`
(`Cattrace.Bicategory.Monoidal.ModificationAxioms`), `blockInterchange_eq_postNat_idNat_weak`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesBridges`) — and the unit constraint passes through by
`postNat_whiskerRight` (`Cattrace.Bicategory.Monoidal.WhiskerNatLean`). `whiskerNatLeft_zbSinkNat_braided`: the unit axiom of the
pseudonatural braiding, `braidNat_id_id_hom` (`Cattrace.Bicategory.Monoidal.BraidingNaturality`), makes the pasted square of the
braided sink a unit square (`compNat_unitSquares`); then `whiskerNatLeft_eq_postNat`
(`Cattrace.Bicategory.Monoidal.ModificationAxioms`), `blockInterchange_eq_postNat_idNat_weak`, `postNat_symm'` and
`postNat_whiskerRight` (`Cattrace.Bicategory.Monoidal.WhiskerNatLean`). `zigzagBraidedSnkGen_eq_mid`: one interchange (Mathlib's
`whisker_exchange`) between two re-bracketings by bicategorical coherence (the tactic `bicategory`).

**Source.** No document states them; they are consequences of the pseudofunctoriality of `⊗`, of the unit axiom of the braiding and
of the interchange law.

**The consumer.** `ShadowEventsUpper.headZigzagBox` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.ZigzagSquare`).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Cattrace.MonoidalBicategory Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

/-- Two unit squares paste to a unit square (a bare bicategory): for `μ₁ : u₁ ≅ 𝟙`, `μ₂ : u₂ ≅ 𝟙` and a square
`n : u₁ ≫ b ≅ b ≫ u₂` that is the square of `b` between them, the pasting of `n` with the unit square of `e` at `μ₂` is the unit
square of `b ≫ e` at `μ₁`. -/
theorem compNat_unitSquares {C : Type u} [Bicategory.{w, v} C] {P Q R : C} {u₁ : P ⟶ P} {u₂ : Q ⟶ Q} (μ₁ : u₁ ≅ 𝟙 P)
    (μ₂ : u₂ ≅ 𝟙 Q) {b : P ⟶ Q} (e : Q ⟶ R) (n : u₁ ≫ b ≅ b ≫ u₂)
    (hn : n.hom = μ₁.hom ▷ b ≫ (λ_ b).hom ≫ (ρ_ b).inv ≫ b ◁ μ₂.inv) :
    compNat n (whiskerRightIso μ₂ e ≪≫ λ_ e ≪≫ (ρ_ e).symm) =
      whiskerRightIso μ₁ (b ≫ e) ≪≫ (idNat (b ≫ e)).symm := by
  ext
  simp only [compNat_hom, hn, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, idNat_inv, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc, whisker_assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, inv_hom_whiskerRight, whiskerLeft_id, Category.id_comp]
  bicategory

end Cattrace.MonoidalBicategory

namespace Cattrace.ZigzagBraided

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
variable {A' Y X X₁ : B}

/-- The square of the sink `e` under `− ⊗ f`: the unit constraint of `⊗`, then the interchange of the blocks `e` and `f`. -/
theorem whiskerNatRight_zbSinkNat (e : Y ⊗ A' ⟶ unitObj B) (f : X ⟶ X₁) :
    whiskerNatRight (zbSinkNat e) f =
      whiskerRightIso (tensorIdLeft Y A' f) (e ⊗ₘ 𝟙 X₁) ≪≫ blockInterchange e f := by
  have h := postNat_whiskerRight (tensorFun B)
    (Iso.prod ((tensorFun B).mapId (Y, A')) (Iso.refl f) : ((𝟙 Y ⊗ₘ 𝟙 A') ×ₘ f) ≅ (𝟙 (Y ⊗ A') ×ₘ f))
    (Iso.prod (idNat e).symm (idNat f) :
      (𝟙 (Y ⊗ A') ×ₘ f) ≫ (e ×ₘ 𝟙 X₁) ≅ (e ×ₘ 𝟙 X) ≫ (𝟙 (unitObj B) ×ₘ f))
  rw [whiskerNatRight_eq_postNat, blockInterchange_eq_postNat_idNat_weak]
  refine Eq.trans ?_ h.symm
  congr 1
  ext
  · simp [zbSinkNat]
  · simp

/-- The square of the braided sink `b_{A',Y} ⊙ e` under `f ⊗ −`: the unit constraint of `⊗`, then the inverse interchange of the
blocks `f` and `b ⊙ e`. -/
theorem whiskerNatLeft_zbSinkNat_braided (f : X ⟶ X₁) (e : Y ⊗ A' ⟶ unitObj B) :
    whiskerNatLeft f (compNat (braidNat (𝟙 A') (𝟙 Y)) (zbSinkNat e)) =
      whiskerRightIso (tensorIdRight f A' Y) (𝟙 X₁ ⊗ₘ (braid A' Y ≫ e)) ≪≫
        (blockInterchange f (braid A' Y ≫ e)).symm := by
  have hq : compNat (braidNat (𝟙 A') (𝟙 Y)) (zbSinkNat e) =
      whiskerRightIso ((tensorFun B).mapId (A', Y)) (braid A' Y ≫ e) ≪≫ (idNat (braid A' Y ≫ e)).symm :=
    compNat_unitSquares ((tensorFun B).mapId (A', Y)) ((tensorFun B).mapId (Y, A')) e (braidNat (𝟙 A') (𝟙 Y))
      (braidNat_id_id_hom A' Y)
  have h := postNat_whiskerRight (tensorFun B) (a' := (f ×ₘ (𝟙 A' ⊗ₘ 𝟙 Y))) (a := (f ×ₘ 𝟙 (A' ⊗ Y)))
    (g' := (𝟙 X₁ ×ₘ (braid A' Y ≫ e))) (g := (𝟙 X ×ₘ (braid A' Y ≫ e))) (b := (f ×ₘ 𝟙 (unitObj B)))
    (Iso.prod (Iso.refl f) ((tensorFun B).mapId (A', Y)))
    (Iso.prod (idNat f).symm (idNat (braid A' Y ≫ e))).symm
  rw [hq, whiskerNatLeft_eq_postNat, blockInterchange_eq_postNat_idNat_weak, postNat_symm']
  refine Eq.trans ?_ h.symm
  congr 1
  ext
  · simp
  · simp

/-- **ζ in sink form through its sink half**: `zigzagBraidedSnkGen c e` is the sink half `zbMidSnkGen X e` behind the source,
the source slide `zbSrcSnk Y c` and the tensorator at the source — the tensorator at the sink commutes with the last two (the
interchange law). -/
theorem zigzagBraidedSnkGen_eq_mid (c : unitObj B ⟶ A' ⊗ X) (e : Y ⊗ A' ⟶ unitObj B) :
    zigzagBraidedSnkGen c e =
      Iso.refl (runitInv Y ≫ (𝟙 Y ⊗ₘ c) ≫ assocInv Y A' X ≫ (e ⊗ₘ 𝟙 X) ≫ lunit X) ≪⊗≫
        whiskerLeftIso (runitInv Y ≫ (𝟙 Y ⊗ₘ c)) (zbMidSnkGen X e) ≪⊗≫
        whiskerRightIso (zbSrcSnk Y c)
          ((braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X) ≪⊗≫
        whiskerLeftIso (lunitInv Y)
          (whiskerRightIso (tensorRightComp c (braid A' X) Y)
            (assoc X A' Y ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X)) ≪⊗≫
        Iso.refl (lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X) := by
  have key := whisker_exchange
    (f := (runitInv Y ≫ ((𝟙 Y ⊗ₘ c) ≫ braid Y (A' ⊗ X))) ≫ ((braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y))
    (g := (lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y)) ≫ assoc X A' Y)
    ((zbSrcSnk Y c).hom ▷ ((braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y) ⊗≫
      lunitInv Y ◁ (tensorRightComp c (braid A' X) Y).hom ▷ assoc X A' Y ⊗≫
      𝟙 ((lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y)) ≫ assoc X A' Y))
    ((tensorLeftComp X (braid A' Y) e).hom ▷ runit X)
  have key' := congrArg
    (fun t : ((runitInv Y ≫ ((𝟙 Y ⊗ₘ c) ≫ braid Y (A' ⊗ X))) ≫ ((braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y)) ≫
          ((𝟙 X ⊗ₘ braid A' Y) ≫ (𝟙 X ⊗ₘ e)) ≫ runit X ⟶
        ((lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y)) ≫ assoc X A' Y) ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X =>
      (𝟙 (runitInv Y ≫ (𝟙 Y ⊗ₘ c) ≫ assocInv Y A' X ≫ (e ⊗ₘ 𝟙 X) ≫ lunit X) ⊗≫
        (runitInv Y ≫ (𝟙 Y ⊗ₘ c) ≫ assocInv Y A' X) ◁ (sinkSlideUp e X).hom ⊗≫
        (runitInv Y ≫ (𝟙 Y ⊗ₘ c)) ◁ (zbThetaSnk Y A' X).hom ▷ ((𝟙 X ⊗ₘ e) ≫ runit X) ⊗≫
        𝟙 (((runitInv Y ≫ ((𝟙 Y ⊗ₘ c) ≫ braid Y (A' ⊗ X))) ≫ ((braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y)) ≫
          ((𝟙 X ⊗ₘ braid A' Y) ≫ (𝟙 X ⊗ₘ e)) ≫ runit X)) ≫ t ⊗≫
        𝟙 (lunitInv Y ≫ ((c ≫ braid A' X) ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X)) key
  beta_reduce at key'
  apply Iso.ext
  unfold zigzagBraidedSnkGen zbMidSnkGen
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine Eq.trans ?_ (key'.symm.trans ?_) <;> bicategory

end Cattrace.ZigzagBraided
