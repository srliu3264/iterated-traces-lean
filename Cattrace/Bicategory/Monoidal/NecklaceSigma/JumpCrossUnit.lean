import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarTopSinkUnder
import Cattrace.Bicategory.Monoidal.NecklaceSigma.JumpCross

/-!
# The Σ-commutation library, part 12: the single-strand jump against the empty rest and the events below it (`NecklaceSigma.JumpCrossUnit`)

(G1 hand CRB, 2026-10-31; for the right side-A leaf's mixed heads `rcRbrAslotStep10`, `rcRg1rAOpStep59`; the one-strand twins of
JumpCrossTwoTransport's `_rest_past` / `_src_above` / `_sink_pair` rows.) `J(w; R)` is the engine's jump letter of the pair `(z₁, z₂)` under
the strand `w` with the rest `R` (`assocInv z₁ z₂ (w ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w R ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R) ≫ assoc w (z₁ ⊗ z₂) R ≫
(𝟙 w ⊗ₘ assoc z₁ z₂ R)`), `J₀(w) = assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w` the bare jump (no rest).

* §1 The empty rest: `J(w; 𝟙)` is `J₀(w)` between the right unitors (`jumpCross_unit_rest`, `jumpCross_unit_rest_inv`): the associators,
  the unitors and `braid ⊗ₘ 𝟙 𝟙` (`tensorHom_id_unit_eq`) are casts.
* §2 An event born or dying at the bottom of the strand `w` passes the jump: a source inserted below `w` before the jump is the source
  inserted below `z₂` after it (`jumpCross_src_below`); a bottom sink of the rest before the bare jump is the sink below `z₂` after the jump
  with the rest (`jumpCross_sink_below`). Both are StarTopSinkUnder's `underCross_comp_rest` (the event on the rest passes `J(w; ·)`)
  followed by §1.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-! ## §1 The empty rest -/

/-- The jump with the empty rest, followed by the right unitor of `z₂`, is the right unitor of `w` followed by the bare jump
(`runit_eqToHom`, `assoc_eqToHom`, `assocInv_eqToHom`, `tensorHom_id_unit_eq`: every factor but the braid is a cast). -/
theorem jumpCross_unit_rest (z₁ z₂ w : B) :
    (assocInv z₁ z₂ (w ⊗ unitObj B) ≫ assocInv (z₁ ⊗ z₂) w (unitObj B) ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 (unitObj B)) ≫
        assoc w (z₁ ⊗ z₂) (unitObj B) ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ (unitObj B))) ≫ (𝟙 w ⊗ₘ (𝟙 z₁ ⊗ₘ runit z₂)) =
      (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ runit w)) ≫ (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) := by
  simp only [runit_eqToHom, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, tensorHom_id_unit_eq, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]

/-- The inverse unitors: the right unitor inverse of `w` followed by the jump with the empty rest is the bare jump followed by the right
unitor inverse of `z₂`. -/
theorem jumpCross_unit_rest_inv (z₁ z₂ w : B) :
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ runitInv w)) ≫ (assocInv z₁ z₂ (w ⊗ unitObj B) ≫ assocInv (z₁ ⊗ z₂) w (unitObj B) ≫
        (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 (unitObj B)) ≫ assoc w (z₁ ⊗ z₂) (unitObj B) ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ (unitObj B))) =
      (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) ≫ (𝟙 w ⊗ₘ (𝟙 z₁ ⊗ₘ runitInv z₂)) := by
  simp only [runitInv_eqToHom, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, tensorHom_id_unit_eq, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]

/-! ## §2 Events at the bottom of the jumped strand -/

/-- **A source inserted below the strand passes the jump**: the source `S` inserted below `w` (`runitInv w ≫ (𝟙 w ⊗ₘ S)`), then the pair's
jump under `w` carrying the new pair as its rest, is the bare jump followed by `S` inserted below `z₂` (`underCross_comp_rest` at `g := S`,
then `jumpCross_unit_rest_inv`). -/
theorem jumpCross_src_below (z₁ z₂ w : B) {R : B} (S : unitObj B ⟶ R) :
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (runitInv w ≫ (𝟙 w ⊗ₘ S)))) ≫ (assocInv z₁ z₂ (w ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w R ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R) ≫
        assoc w (z₁ ⊗ z₂) R ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ R)) =
      (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) ≫ (𝟙 w ⊗ₘ (𝟙 z₁ ⊗ₘ (runitInv z₂ ≫ (𝟙 z₂ ⊗ₘ S)))) := by
  have hC := underCross_comp_rest z₁ z₂ w S
  have hU := jumpCross_unit_rest_inv z₁ z₂ w
  simp only [id_tensorHom_comp, Category.assoc] at hC hU ⊢
  rw [← hC, reassoc_of% hU]

/-- **A bottom sink of the rest passes the jump**: the sink `G` of the rest `R` below `w` (`(𝟙 w ⊗ₘ G) ≫ runit w`), then the bare jump, is
the jump carrying `R` followed by the sink below `z₂` (`underCross_comp_rest` at `g := G`, then `jumpCross_unit_rest`). -/
theorem jumpCross_sink_below (z₁ z₂ w : B) {R : B} (G : R ⟶ unitObj B) :
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ ((𝟙 w ⊗ₘ G) ≫ runit w))) ≫ (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) =
      (assocInv z₁ z₂ (w ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w R ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R) ≫ assoc w (z₁ ⊗ z₂) R ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ R)) ≫
        (𝟙 w ⊗ₘ (𝟙 z₁ ⊗ₘ ((𝟙 z₂ ⊗ₘ G) ≫ runit z₂))) := by
  have hC := underCross_comp_rest z₁ z₂ w G
  have hU := jumpCross_unit_rest z₁ z₂ w
  simp only [id_tensorHom_comp, Category.assoc] at hC hU ⊢
  rw [reassoc_of% hC, hU]

end

end Cattrace.MonoidalBicategory
