import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMateKit2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMateKit2Left

/-!
# The bridge of the weak unit leaves, rule (K3): a tensored (V2) mate is the tensored cell followed by the tensored counit

Part module of the family of the weak unit leaves (owner of the bridge: G3 hand KT; this module: G3 hand TT, 2026-12-02; statements
typed by KT, `lean/.sandbox/G3/unit_leaves_KT/scratch/P1Hyps.lean` 19d54156, regions T6, T7 of its `FOR TT:`). Node
`lem_braiding_naturality_unitor_bridge_weak`. Generic, class `MonoidalBicategoryWeak`.

For a 2-isomorphism `θ : F ≅ e ≫ G'` and a counit `ε : e' ≫ e ≅ 𝟙`, the (V2) variation `varTgtFirst ε θ : e' ≫ F ≅ G'` under
`U_X ⊗ −` (`tlComp₂₁`, two letters into one) is `θ` under the tensor (`tlComp₁₂`, one letter into two) behind `U_X ⊗ e'`, followed by
the tensored counit `whiskerLeftEquivCounit X ε`; and the same under `− ⊗ U_W`. The bridge uses them at the solved 2-unitors
`μ•`, `λ•`, `ρ•` (which are (V2) variations of `μ`, `λ`, `ρ` along `a`), four times.

**Proof.** The landed `tensorLeft_map₂_varTgtFirst` (`SlotMateKit2Left`) and `tensorRight_map₂_varTgtFirst` (`SlotMateKit2`) are
these statements on the 2-cells of `⊗`, between the tensorators; the tensorator pair cancels; coherence. (PX's landed
`unit_tlComp₂₁_varTgtFirst`, `unit_trComp₂₁_varTgtFirst` of `PentRevUnitMates/TensorCells` are other statements: the same cells behind
a unit, under a triangle identity.)
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- T6, (K3) under `U_X ⊗ −`: the (V2) mate `varTgtFirst ε θ : e' ≫ F ≅ G'` of `θ : F ≅ e ≫ G'`, tensored (two events into one), is `θ` tensored
(one event into two) followed by the tensored counit. From `tensorLeft_map₂_varTgtFirst` (`Weak/ThreeBlockCells/SlotMateKit2Left`). -/
theorem tlComp₂₁_varTgtFirst (X : B) {a b c : B} {e : a ⟶ b} {e' : b ⟶ a} (ε : e' ≫ e ≅ 𝟙 b) {F : a ⟶ c} {G' : b ⟶ c}
    (θ : F ≅ e ≫ G') :
    (tlComp₂₁ X (varTgtFirst ε θ)).hom =
      (𝟙 X ⊗ₘ e') ◁ (tlComp₁₂ X θ).hom ⊗≫ (whiskerLeftEquivCounit X ε).hom ▷ (𝟙 X ⊗ₘ G') ⊗≫ 𝟙 _ := by
  have e1 : (tlComp₂₁ X (varTgtFirst ε θ)).hom =
      (𝟙 X ⊗ₘ e') ◁ (tlComp₁₂ X θ).hom ≫ (α_ (𝟙 X ⊗ₘ e') (𝟙 X ⊗ₘ e) (𝟙 X ⊗ₘ G')).inv ≫
        (whiskerLeftEquivCounit X ε).hom ▷ (𝟙 X ⊗ₘ G') ≫ (λ_ (𝟙 X ⊗ₘ G')).hom := by
    simp only [tlComp₂₁, tlComp₁₂, tlWhisk, varTgtFirst, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    rw [tensorLeft_map₂_varTgtFirst, Iso.hom_inv_id_assoc]
  rw [e1]
  bicategory

/-- T7, (K3) under `− ⊗ U_W`: the right twin of `tlComp₂₁_varTgtFirst`. From `tensorRight_map₂_varTgtFirst` (`Weak/ThreeBlockCells/SlotMateKit2`). -/
theorem trComp₂₁_varTgtFirst {a b c : B} {e : a ⟶ b} {e' : b ⟶ a} (ε : e' ≫ e ≅ 𝟙 b) {F : a ⟶ c} {G' : b ⟶ c}
    (θ : F ≅ e ≫ G') (W : B) :
    (trComp₂₁ (varTgtFirst ε θ) W).hom =
      (e' ⊗ₘ 𝟙 W) ◁ (trComp₁₂ θ W).hom ⊗≫ (whiskerRightEquivCounit ε W).hom ▷ (G' ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
  have e1 : (trComp₂₁ (varTgtFirst ε θ) W).hom =
      (e' ⊗ₘ 𝟙 W) ◁ (trComp₁₂ θ W).hom ≫ (α_ (e' ⊗ₘ 𝟙 W) (e ⊗ₘ 𝟙 W) (G' ⊗ₘ 𝟙 W)).inv ≫
        (whiskerRightEquivCounit ε W).hom ▷ (G' ⊗ₘ 𝟙 W) ≫ (λ_ (G' ⊗ₘ 𝟙 W)).hom := by
    simp only [trComp₂₁, trComp₁₂, trWhisk, varTgtFirst, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    rw [tensorRight_map₂_varTgtFirst, Iso.hom_inv_id_assoc]
  rw [e1]
  bicategory

end Cattrace.MonoidalBicategory
