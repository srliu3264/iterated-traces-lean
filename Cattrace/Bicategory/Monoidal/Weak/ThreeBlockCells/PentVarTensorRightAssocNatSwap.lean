import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMateKit2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocNatAssocInvMidDemateWeak
import Cattrace.Bicategory.AdjunctionTriangle

/-!
# The (6)(7) swap of the pair-Z right tail (G1 hand RB, 2026-11-18)

Kit for the un-mating of `pentK5Right` (DAG node `lem_three_block_openings_residue_tail_pentagon`, R4b, `OpeningsResidue.TailPentagonPairZ`):
* generic (G4) `unit_whiskerLeft_varTgtFirst_cancel`, (G5) `varTgtLast_varSrcLast_cancel`, (G6) `comp_rightUnitor_inv_whiskerLeft_assoc`;
* `pentVar₂_inv_varSrcLast`: `(pentVar₂ X Y Z W).inv` as a (V3) mate of a (V2) mate of `π_{X,Y,Z,W}` (explicit form of `pentVar₂_inv_normal`);
* (M2a) `pentVar₂_inv_tensorRight_varSrcLast`: the same under `− ⊗ U_V`, in slot-free letters (the tensorRight slot pipeline);
* the triangle identities of the doubly whiskered letter `(U_X ⊗ a_{Y,Z,W}) ⊗ U_V` (from `(tensorRight V).mapAdjunction ((tensorLeft X).mapAdjunction
  (assocAdj Y Z W))`, SlotMateKit2's identifications of its unit and counit);
* `assocNat_assocInv_mid_whiskerRight_varTgtFirst`: KIT's `assocNat_assocInv_mid_demate_weak` under `− ▷ L4` as a (V2) mate along `L2ᴿ`;
* (M2b) `pentVar₂_tensorRight_assocNat_swap`: the swap of steps (6) and (7).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- (G6) A 2-cell in front of a unit insertion `ρ⁻¹ ≫ (−) ◁ θ` moves behind it (`whisker_exchange`, naturality of `ρ`). -/
theorem comp_rightUnitor_inv_whiskerLeft_assoc {a b c : C} {P Q : a ⟶ b} (φ : P ⟶ Q) {g : b ⟶ c} {h : c ⟶ b}
    (θ : 𝟙 b ⟶ g ≫ h) {K : a ⟶ b} (k : Q ≫ g ≫ h ⟶ K) :
    φ ≫ (ρ_ Q).inv ≫ Q ◁ θ ≫ k = (ρ_ P).inv ≫ P ◁ θ ≫ φ ▷ (g ≫ h) ≫ k := by
  have hx := whisker_exchange φ θ
  calc φ ≫ (ρ_ Q).inv ≫ Q ◁ θ ≫ k = (ρ_ P).inv ≫ (φ ▷ 𝟙 b ≫ Q ◁ θ) ≫ k := by bicategory
    _ = (ρ_ P).inv ≫ (P ◁ θ ≫ φ ▷ (g ≫ h)) ≫ k := by rw [← hx]
    _ = _ := by simp only [Category.assoc]


/-- (G4) The unit `η` in front, then under `e ◁` the (V2) mate along `e` of `Ψ : F ⟶ e ≫ G'`, is `Ψ` (the mate of the mate,
left triangle `tri`). -/
theorem unit_whiskerLeft_varTgtFirst_cancel {a b c : C} {e : a ⟶ b} {e' : b ⟶ a} (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {F : a ⟶ c} {G' : b ⟶ c} (Ψ : F ⟶ e ≫ G') :
    (λ_ F).inv ≫ η.hom ▷ F ≫ (α_ e e' F).hom ≫ e ◁ (e' ◁ Ψ ≫ (α_ e' e G').inv ≫ ε.hom ▷ G' ≫ (λ_ G').hom) = Ψ := by
  have hx := whisker_exchange η.hom Ψ
  calc (λ_ F).inv ≫ η.hom ▷ F ≫ (α_ e e' F).hom ≫ e ◁ (e' ◁ Ψ ≫ (α_ e' e G').inv ≫ ε.hom ▷ G' ≫ (λ_ G').hom)
      = (λ_ F).inv ≫ (η.hom ▷ F ≫ (e ≫ e') ◁ Ψ) ≫ (α_ (e ≫ e') e G').inv ≫ (α_ e e' e).hom ▷ G' ≫
          (e ◁ ε.hom) ▷ G' ≫ (α_ e (𝟙 b) G').hom ≫ e ◁ (λ_ G').hom := by
        bicategory
    _ = (λ_ F).inv ≫ (𝟙 a ◁ Ψ ≫ η.hom ▷ (e ≫ G')) ≫ (α_ (e ≫ e') e G').inv ≫ (α_ e e' e).hom ▷ G' ≫
          (e ◁ ε.hom) ▷ G' ≫ (α_ e (𝟙 b) G').hom ≫ e ◁ (λ_ G').hom := by
        rw [← hx]
    _ = Ψ ≫ (λ_ (e ≫ G')).inv ≫ (α_ (𝟙 a) e G').inv ≫ (η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom) ▷ G' ≫
          (α_ e (𝟙 b) G').hom ≫ e ◁ (λ_ G').hom := by
        bicategory
    _ = Ψ ≫ (λ_ (e ≫ G')).inv ≫ (α_ (𝟙 a) e G').inv ≫ ((λ_ e).hom ≫ (ρ_ e).inv) ▷ G' ≫
          (α_ e (𝟙 b) G').hom ≫ e ◁ (λ_ G').hom := by
        rw [tri]
    _ = Ψ := by
        bicategory

/-- (G5) (V4) after (V3) along the same letter is the identity: for `θ : Cw ≫ e ⟶ D`,
`(ρ⁻¹ ≫ Cw ◁ η₁ ≫ α⁻¹ ≫ θ ▷ e') ▷ e ≫ α ≫ D ◁ η₂⁻¹ ≫ ρ = θ`, where `η₁ : 𝟙 ≅ e ≫ e'`, `η₂ : 𝟙 ≅ e' ≫ e` satisfy the left
triangle `tri : η₁ ▷ e ≫ α ≫ e ◁ η₂⁻¹ = λ ≫ ρ⁻¹`. -/
theorem varTgtLast_varSrcLast_cancel {a b c : C} {e : a ⟶ b} {e' : b ⟶ a} (η₁ : 𝟙 a ≅ e ≫ e') (η₂ : 𝟙 b ≅ e' ≫ e)
    (tri : η₁.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ η₂.inv = (λ_ e).hom ≫ (ρ_ e).inv)
    {Cw : c ⟶ a} {D : c ⟶ b} (θ : Cw ≫ e ⟶ D) :
    ((ρ_ Cw).inv ≫ Cw ◁ η₁.hom ≫ (α_ Cw e e').inv ≫ θ ▷ e') ▷ e ≫ (α_ D e' e).hom ≫ D ◁ η₂.inv ≫ (ρ_ D).hom = θ := by
  have hx := whisker_exchange θ η₂.inv
  calc ((ρ_ Cw).inv ≫ Cw ◁ η₁.hom ≫ (α_ Cw e e').inv ≫ θ ▷ e') ▷ e ≫ (α_ D e' e).hom ≫ D ◁ η₂.inv ≫ (ρ_ D).hom
      = (ρ_ Cw).inv ▷ e ≫ (Cw ◁ η₁.hom) ▷ e ≫ (α_ Cw (e ≫ e') e).hom ≫ Cw ◁ (α_ e e' e).hom ≫
          (α_ Cw e (e' ≫ e)).inv ≫ (θ ▷ (e' ≫ e) ≫ D ◁ η₂.inv) ≫ (ρ_ D).hom := by
        bicategory
    _ = (ρ_ Cw).inv ▷ e ≫ (Cw ◁ η₁.hom) ▷ e ≫ (α_ Cw (e ≫ e') e).hom ≫ Cw ◁ (α_ e e' e).hom ≫
          (α_ Cw e (e' ≫ e)).inv ≫ ((Cw ≫ e) ◁ η₂.inv ≫ θ ▷ 𝟙 b) ≫ (ρ_ D).hom := by
        rw [hx]
    _ = (ρ_ Cw).inv ▷ e ≫ (α_ Cw (𝟙 a) e).hom ≫ Cw ◁ (η₁.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ η₂.inv) ≫
          (α_ Cw e (𝟙 b)).inv ≫ (ρ_ (Cw ≫ e)).hom ≫ θ := by
        bicategory
    _ = (ρ_ Cw).inv ▷ e ≫ (α_ Cw (𝟙 a) e).hom ≫ Cw ◁ ((λ_ e).hom ≫ (ρ_ e).inv) ≫
          (α_ Cw e (𝟙 b)).inv ≫ (ρ_ (Cw ≫ e)).hom ≫ θ := by
        rw [tri]
    _ = θ := by
        bicategory


end Generic

section TensorRightSlot

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `(pentVar₂ X Y Z W).inv` as a (V3) mate along `U_X ⊗ a_{Y,Z,W}` of a (V2) mate along `a_{X⊗Y,Z,W}` of `π_{X,Y,Z,W}` (explicit form of
`pentVar₂_inv_normal`). -/
theorem pentVar₂_inv_varSrcLast (X Y Z W : B) :
    (pentVar₂ X Y Z W).inv =
      (ρ_ ((assocInv (X ⊗ Y) Z W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W))).inv ≫ ((assocInv (X ⊗ Y) Z W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W)) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ≫ (α_ ((assocInv (X ⊗ Y) Z W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W)) (𝟙 X ⊗ₘ assoc Y Z W) (𝟙 X ⊗ₘ assocInv Y Z W)).inv ≫ ((α_ (assocInv (X ⊗ Y) Z W) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W)) (𝟙 X ⊗ₘ assoc Y Z W)).hom ≫ (assocInv (X ⊗ Y) Z W) ◁ (α_ (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W)).hom ≫ ((assocInv (X ⊗ Y) Z W) ◁ (pentagonator X Y Z W).hom ≫ (α_ (assocInv (X ⊗ Y) Z W) (assoc (X ⊗ Y) Z W) (assoc X Y (Z ⊗ W))).inv ≫ (assocCounit (X ⊗ Y) Z W).hom ▷ (assoc X Y (Z ⊗ W)) ≫ (λ_ (assoc X Y (Z ⊗ W))).hom)) ▷ (𝟙 X ⊗ₘ assocInv Y Z W) := by
  rw [pentVar₂_inv_normal]
  bicategory

/-- (M2a) **Step (6) of the pair-Z right tail in slot-free letters**: `(pentVar₂ X Y Z W).inv` under `− ⊗ U_V` (between the tensorators
`tensorRightComp₃`, `tensorRightComp⁻¹`) is the (V3) mate along `L2ᴿ = (U_X ⊗ a_{Y,Z,W}) ⊗ U_V` (unit `whiskerRightEquivUnit (whiskerLeftEquivUnit X
(assocUnit Y Z W)) V`) of the (V2) mate along `a_{X⊗Y,Z,W} ⊗ U_V` (counit `whiskerRightEquivCounit (assocCounit (X⊗Y) Z W) V`) of
`g1 = (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom`: the tensorRight slot pipeline (`tensorRight_map₂_varSrcLast`, `_varTgtFirst`,
`_associator`, `_whiskerLeft_weak`, `_comp_slot`, `pentagonator_tensorRight_hom`), the tensorators cancelled, one `whisker_exchange` (G6). -/
theorem pentVar₂_inv_tensorRight_varSrcLast (X Y Z W V : B) :
    (tensorRightComp₃ (assocInv (X ⊗ Y) Z W) (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) V).hom ≫ (tensorFun B).map₂ ((pentVar₂ X Y Z W).inv ×ₘ 𝟙 (𝟙 V)) ≫
        (tensorRightComp (assoc X Y (Z ⊗ W)) (𝟙 X ⊗ₘ assocInv Y Z W) V).inv =
      (ρ_ ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V))).inv ≫ ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)) ◁ (whiskerRightEquivUnit (whiskerLeftEquivUnit X (assocUnit Y Z W)) V).hom ≫ (α_ ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).inv ≫
        ((α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).hom ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (α_ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).hom ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom ≫
          (α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V)).inv ≫ (whiskerRightEquivCounit (assocCounit (X ⊗ Y) Z W) V).hom ▷ (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ≫ (λ_ (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V)).hom) ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) := by
  rw [pentVar₂_inv_varSrcLast, tensorRight_map₂_varSrcLast, tensorRight_map₂_comp_slot, tensorRight_map₂_comp_slot,
    tensorRight_map₂_varTgtFirst, tensorRight_map₂_associator, tensorRight_map₂_whiskerLeft_weak, tensorRight_map₂_associator,
    pentagonator_tensorRight_hom]
  simp only [tensorRightComp₃, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_hom_inv_assoc,
    wl2_hom_inv_assoc]
  rw [comp_rightUnitor_inv_whiskerLeft_assoc, comp_rightUnitor_inv_whiskerLeft_assoc]
  have hmid : ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) V).hom) ▷ (((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)) ≫ (tensorRightComp (assocInv (X ⊗ Y) Z W) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W)) V).hom ▷ (((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)) ≫ (α_ (((assocInv (X ⊗ Y) Z W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W)) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).inv ≫
        (tensorRightComp (assocInv (X ⊗ Y) Z W) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W)) V).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫ (α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W)) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫ ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) V).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)) ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) =
      (α_ ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).inv ≫ (α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) := by
    calc _ = (α_ ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).inv ≫ (((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) V).hom) ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ (tensorRightComp (assocInv (X ⊗ Y) Z W) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W)) V).hom ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ (tensorRightComp (assocInv (X ⊗ Y) Z W) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W)) V).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫
            (α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W)) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).hom ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((tensorRightComp (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) V).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V))) ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) := by
          bicategory
      _ = (α_ ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).inv ≫ (((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) V).hom) ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ (α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W)) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).hom ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((tensorRightComp (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) V).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V))) ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) := by
          rw [hom_inv_whiskerRight_assoc]
      _ = (α_ ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).inv ≫ ((α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).hom ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((tensorRightComp (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) V).hom ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)) ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((tensorRightComp (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) V).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V))) ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) := by
          rw [whisker_assoc]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = _ := by
          rw [← whiskerLeft_comp, hom_inv_whiskerRight, whiskerLeft_id, Category.comp_id]
  rw [reassoc_of% hmid]

/-- The adjunction `L2ᴿ ⊣ L2•ᴿ` of the doubly whiskered letter `(U_X ⊗ a_{Y,Z,W}) ⊗ U_V`, with unit `whiskerRightEquivUnit
(whiskerLeftEquivUnit X (assocUnit Y Z W)) V` and counit `whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V`. -/
theorem whiskerRightLeftEquiv_assocUnit_assocCounit_left (X Y Z W V : B) :
    (whiskerRightEquivUnit (whiskerLeftEquivUnit X (assocUnit Y Z W)) V).hom ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ (α_ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).hom ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).hom = (λ_ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).hom ≫ (ρ_ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).inv := by
  have h := ((tensorRight V).mapAdjunction ((tensorLeft X).mapAdjunction (assocAdj Y Z W))).left_triangle_explicit
  rwa [tensorRight_mapAdjunction_unit_eq V _ (tensorLeft_mapAdjunction_unit_eq X (assocAdj Y Z W) (assocAdj_unit Y Z W)),
    tensorRight_mapAdjunction_counit_eq V _ (tensorLeft_mapAdjunction_counit_eq X (assocAdj Y Z W) (assocAdj_counit Y Z W))] at h

theorem whiskerRightLeftEquiv_assocUnit_assocCounit_right (X Y Z W V : B) :
    ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ◁ (whiskerRightEquivUnit (whiskerLeftEquivUnit X (assocUnit Y Z W)) V).hom ≫ (α_ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).inv ≫ (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).hom ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) = (ρ_ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).hom ≫ (λ_ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).inv := by
  have h := ((tensorRight V).mapAdjunction ((tensorLeft X).mapAdjunction (assocAdj Y Z W))).right_triangle_explicit
  rwa [tensorRight_mapAdjunction_unit_eq V _ (tensorLeft_mapAdjunction_unit_eq X (assocAdj Y Z W) (assocAdj_unit Y Z W)),
    tensorRight_mapAdjunction_counit_eq V _ (tensorLeft_mapAdjunction_counit_eq X (assocAdj Y Z W) (assocAdj_counit Y Z W))] at h

/-- Step (7) of the right tail (KIT's `assocNat_assocInv_mid_demate_weak`) under `− ▷ L4`, as a (V2) mate along `L2ᴿ` of
`Ψ₀ := V3(η_{L2})(f1⁻¹) ▷ L4` (rebracketed). -/
theorem assocNat_assocInv_mid_whiskerRight_varTgtFirst (X Y Z W V : B) :
    (α_ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) (assoc X ((Y ⊗ Z) ⊗ W) V) (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)).inv ≫ (assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V)).hom ▷ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V) =
      ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ◁ (((ρ_ (assoc X ((Y ⊗ Z) ⊗ W) V)).inv ≫ (assoc X ((Y ⊗ Z) ⊗ W) V) ◁ (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)).hom ≫ (α_ (assoc X ((Y ⊗ Z) ⊗ W) V) (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))).inv ≫ (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).inv ▷ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ▷ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V) ≫ (α_ (((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ (Z ⊗ W)) V)) (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)).hom ≫ (α_ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) (assoc X (Y ⊗ (Z ⊗ W)) V) ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).hom ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ◁ (α_ (assoc X (Y ⊗ (Z ⊗ W)) V) (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)).inv) ≫ (α_ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) (((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).inv ≫ (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).hom ▷ (((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) ≫ (λ_ (((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).hom := by
  rw [assocNat_assocInv_mid_demate_weak]
  simp only [varSrcLast, varTgtFirst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- (M2b) **The (6)(7) swap of the pair-Z right tail**: step (6) (M2a's left side, creating `L2•ᴿ`) under `− ▷ (a_{X,(Y⊗Z)⊗W,V} ≫ U_X ⊗ a_{Y⊗Z,W,V})`
followed by step (7) `assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V)` (consuming `L2•ᴿ`; KIT's `assocNat_assocInv_mid_demate_weak`) equals the (V3) mate
along `L2 = U_X ⊗ (a_{Y,Z,W} ⊗ U_V)` of `f1⁻¹ = (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).inv` first (under `(a₅• ≫ d ≫ d') ◁`, whiskered by `L4`), then the
(V2) mate along `a_{X⊗Y,Z,W} ⊗ U_V` of `g1`: the `L2ᴿ`-mating cancels (`mate_swap`, (G4), (G5), the triangles of `L2ᴿ ⊣ L2•ᴿ`). -/
theorem pentVar₂_tensorRight_assocNat_swap (X Y Z W V : B) :
    ((tensorRightComp₃ (assocInv (X ⊗ Y) Z W) (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) V).hom ≫ (tensorFun B).map₂ ((pentVar₂ X Y Z W).inv ×ₘ 𝟙 (𝟙 V)) ≫ (tensorRightComp (assoc X Y (Z ⊗ W)) (𝟙 X ⊗ₘ assocInv Y Z W) V).inv) ▷ ((assoc X ((Y ⊗ Z) ⊗ W) V) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) ≫ (α_ (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ((assoc X ((Y ⊗ Z) ⊗ W) V) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).hom ≫ (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ◁ ((α_ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) (assoc X ((Y ⊗ Z) ⊗ W) V) (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)).inv ≫ (assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V)).hom ▷ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) =
      ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)) ◁ (((ρ_ (assoc X ((Y ⊗ Z) ⊗ W) V)).inv ≫ (assoc X ((Y ⊗ Z) ⊗ W) V) ◁ (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)).hom ≫ (α_ (assoc X ((Y ⊗ Z) ⊗ W) V) (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))).inv ≫ (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).inv ▷ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ▷ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V) ≫ (α_ (((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ (Z ⊗ W)) V)) (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)).hom ≫ (α_ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) (assoc X (Y ⊗ (Z ⊗ W)) V) ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).hom ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ◁ (α_ (assoc X (Y ⊗ (Z ⊗ W)) V) (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)).inv) ≫ (α_ ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) (((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).inv ≫ ((α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).hom ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (α_ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).hom ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom ≫ (α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V)).inv ≫ (whiskerRightEquivCounit (assocCounit (X ⊗ Y) Z W) V).hom ▷ (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ≫ (λ_ (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V)).hom) ▷ (((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) := by
  rw [assocNat_assocInv_mid_whiskerRight_varTgtFirst, pentVar₂_inv_tensorRight_varSrcLast]
  have ms := mate_swap (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).symm (whiskerRightEquivUnit (whiskerLeftEquivUnit X (assocUnit Y Z W)) V).symm (by simpa only [Iso.symm_hom, Iso.symm_inv] using whiskerRightLeftEquiv_assocUnit_assocCounit_right X Y Z W V)
    ((ρ_ ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V))).inv ≫ ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)) ◁ (whiskerRightEquivUnit (whiskerLeftEquivUnit X (assocUnit Y Z W)) V).hom ≫ (α_ ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).inv ≫ ((α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).hom ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (α_ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).hom ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom ≫ (α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V)).inv ≫ (whiskerRightEquivCounit (assocCounit (X ⊗ Y) Z W) V).hom ▷ (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ≫ (λ_ (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V)).hom) ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V))
    (((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ◁ (((ρ_ (assoc X ((Y ⊗ Z) ⊗ W) V)).inv ≫ (assoc X ((Y ⊗ Z) ⊗ W) V) ◁ (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)).hom ≫ (α_ (assoc X ((Y ⊗ Z) ⊗ W) V) (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))).inv ≫ (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).inv ▷ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ▷ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V) ≫ (α_ (((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ (Z ⊗ W)) V)) (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)).hom ≫ (α_ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) (assoc X (Y ⊗ (Z ⊗ W)) V) ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).hom ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ◁ (α_ (assoc X (Y ⊗ (Z ⊗ W)) V) (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)).inv) ≫ (α_ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) (((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).inv ≫ (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).hom ▷ (((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) ≫ (λ_ (((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).hom)
  simp only [Iso.symm_inv] at ms
  have g5 := varTgtLast_varSrcLast_cancel (whiskerRightEquivUnit (whiskerLeftEquivUnit X (assocUnit Y Z W)) V) (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).symm (by simpa only [Iso.symm_inv] using whiskerRightLeftEquiv_assocUnit_assocCounit_left X Y Z W V) ((α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).hom ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (α_ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).hom ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom ≫ (α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V)).inv ≫ (whiskerRightEquivCounit (assocCounit (X ⊗ Y) Z W) V).hom ▷ (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ≫ (λ_ (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V)).hom)
  simp only [Iso.symm_inv] at g5
  rw [ms, unit_whiskerLeft_varTgtFirst_cancel (whiskerRightEquivUnit (whiskerLeftEquivUnit X (assocUnit Y Z W)) V) (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V) (whiskerRightLeftEquiv_assocUnit_assocCounit_left X Y Z W V), g5]


end TensorRightSlot

end Cattrace.MonoidalBicategory
