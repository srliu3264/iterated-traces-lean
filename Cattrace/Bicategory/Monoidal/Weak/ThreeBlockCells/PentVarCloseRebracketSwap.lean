import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMateKit2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesInv

/-!
# Mate cancellations and the (2)(3) swap of the pair-Z right tail (G1 hand RB, 2026-11-18)

Generic bicategory kit for the un-mating of `pentK5Right` (DAG node `lem_three_block_openings_residue_tail_pentagon`, R4b,
`OpeningsResidue.TailPentagonPairZ`):
* `whiskerLeft_varSrcFirst_hom` (G1): whiskering a (V1) mate by its letter puts the unit at the target;
* `varSrcLast_varTgtLast_cancel` (G2): a (V3) mate of a (V4) mate along the same letter is the cell itself;
* `varTgtFirst_varSrcFirst_cancel` (G3): a (V2) mate of a (V1) mate along the same letter is the cell itself;
* `pentVar₂_closeRebracket_swap` (M1): in the right tail, step (2) `pentVar₂ X Y Z (W ⊗ V)` (creating `a•_{X⊗Y,Z,W⊗V}`) followed by
  step (3), the (V4) mate along `a_{X⊗Y,Z,W⊗V}` of `pentagonInvPair (X ⊗ Y) Z W V` (consuming it), is `pentagonInvPair` first and then
  `π⁻¹_{X,Y,Z,W⊗V}` closed by the unit of `U_X ⊗ a_{Y,Z,W⊗V}`: `mate_swap'` (SlotMateKit2) and (G2), (G3) with the triangle identities of
  `a_{X⊗Y,Z,W⊗V}` (AssocEquivTrianglesInv).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- (G1) Whiskering a (V1) mate by its letter puts the unit at the target: for `Φ : e ≫ F' ⟶ G`,
`e ◁ V1(ε)(Φ) = Φ ≫ λ⁻¹ ≫ η ▷ G ≫ α`, from the left triangle identity `tri`. -/
theorem whiskerLeft_varSrcFirst_hom {a b c : C} {e : a ⟶ b} {e' : b ⟶ a} (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {F' : b ⟶ c} {G : a ⟶ c} (Φ : e ≫ F' ⟶ G) :
    e ◁ ((λ_ F').inv ≫ ε.inv ▷ F' ≫ (α_ e' e F').hom ≫ e' ◁ Φ) =
      Φ ≫ (λ_ G).inv ≫ η.hom ▷ G ≫ (α_ e e' G).hom := by
  have tri' : e ◁ ε.inv = (ρ_ e).hom ≫ (λ_ e).inv ≫ η.hom ▷ e ≫ (α_ e e' e).hom := by
    rw [← cancel_mono (e ◁ ε.hom), Category.assoc, Category.assoc, Category.assoc, tri]
    simp
  have hx := whisker_exchange η.hom Φ
  calc e ◁ ((λ_ F').inv ≫ ε.inv ▷ F' ≫ (α_ e' e F').hom ≫ e' ◁ Φ)
      = e ◁ (λ_ F').inv ≫ (α_ e (𝟙 b) F').inv ≫ (e ◁ ε.inv) ▷ F' ≫ (α_ e (e' ≫ e) F').hom ≫
          e ◁ (α_ e' e F').hom ≫ (α_ e e' (e ≫ F')).inv ≫ (e ≫ e') ◁ Φ ≫ (α_ e e' G).hom := by
        bicategory
    _ = e ◁ (λ_ F').inv ≫ (α_ e (𝟙 b) F').inv ≫
          ((ρ_ e).hom ≫ (λ_ e).inv ≫ η.hom ▷ e ≫ (α_ e e' e).hom) ▷ F' ≫ (α_ e (e' ≫ e) F').hom ≫
          e ◁ (α_ e' e F').hom ≫ (α_ e e' (e ≫ F')).inv ≫ (e ≫ e') ◁ Φ ≫ (α_ e e' G).hom := by
        rw [tri']
    _ = (λ_ (e ≫ F')).inv ≫ (η.hom ▷ (e ≫ F') ≫ (e ≫ e') ◁ Φ) ≫ (α_ e e' G).hom := by
        bicategory
    _ = (λ_ (e ≫ F')).inv ≫ (𝟙 a ◁ Φ ≫ η.hom ▷ G) ≫ (α_ e e' G).hom := by
        rw [← hx]
    _ = _ := by
        bicategory

/-- (G2) (V3) after (V4) along the same letter is the identity: for `ψ₀ : Cw ⟶ D ≫ e'`,
`ρ⁻¹ ≫ Cw ◁ η₁ ≫ α⁻¹ ≫ (ψ₀ ▷ e ≫ α ≫ D ◁ η₂⁻¹ ≫ ρ) ▷ e' = ψ₀`, where `η₁ : 𝟙 ≅ e ≫ e'` and
`η₂ : 𝟙 ≅ e' ≫ e` satisfy the triangle `tri : e' ◁ η₁.hom ≫ α⁻¹ ≫ η₂.inv ▷ e' = ρ ≫ λ⁻¹`. -/
theorem varSrcLast_varTgtLast_cancel {a b c : C} {e : a ⟶ b} {e' : b ⟶ a} (η₁ : 𝟙 a ≅ e ≫ e') (η₂ : 𝟙 b ≅ e' ≫ e)
    (tri : e' ◁ η₁.hom ≫ (α_ e' e e').inv ≫ η₂.inv ▷ e' = (ρ_ e').hom ≫ (λ_ e').inv)
    {Cw : c ⟶ a} {D : c ⟶ b} (ψ₀ : Cw ⟶ D ≫ e') :
    (ρ_ Cw).inv ≫ Cw ◁ η₁.hom ≫ (α_ Cw e e').inv ≫
        (ψ₀ ▷ e ≫ (α_ D e' e).hom ≫ D ◁ η₂.inv ≫ (ρ_ D).hom) ▷ e' = ψ₀ := by
  have hx := whisker_exchange ψ₀ η₁.hom
  calc (ρ_ Cw).inv ≫ Cw ◁ η₁.hom ≫ (α_ Cw e e').inv ≫
        (ψ₀ ▷ e ≫ (α_ D e' e).hom ≫ D ◁ η₂.inv ≫ (ρ_ D).hom) ▷ e'
      = (ρ_ Cw).inv ≫ (Cw ◁ η₁.hom ≫ ψ₀ ▷ (e ≫ e')) ≫ (α_ (D ≫ e') e e').inv ≫
          ((α_ D e' e).hom ≫ D ◁ η₂.inv ≫ (ρ_ D).hom) ▷ e' := by
        bicategory
    _ = (ρ_ Cw).inv ≫ (ψ₀ ▷ 𝟙 a ≫ (D ≫ e') ◁ η₁.hom) ≫ (α_ (D ≫ e') e e').inv ≫
          ((α_ D e' e).hom ≫ D ◁ η₂.inv ≫ (ρ_ D).hom) ▷ e' := by
        rw [hx]
    _ = ψ₀ ≫ (ρ_ (D ≫ e')).inv ≫ (α_ D e' (𝟙 a)).hom ≫
          D ◁ (e' ◁ η₁.hom ≫ (α_ e' e e').inv ≫ η₂.inv ▷ e') ≫ (α_ D (𝟙 b) e').inv ≫ (ρ_ D).hom ▷ e' := by
        bicategory
    _ = ψ₀ ≫ (ρ_ (D ≫ e')).inv ≫ (α_ D e' (𝟙 a)).hom ≫
          D ◁ ((ρ_ e').hom ≫ (λ_ e').inv) ≫ (α_ D (𝟙 b) e').inv ≫ (ρ_ D).hom ▷ e' := by
        rw [tri]
    _ = ψ₀ := by
        bicategory

/-- (G3) (V2) after (V1) along the same letter is the identity: for `R : e ≫ F' ⟶ G`,
`e ◁ (λ⁻¹ ≫ ε⁻¹ ▷ F' ≫ α ≫ e' ◁ R) ≫ α⁻¹ ≫ η⁻¹ ▷ G ≫ λ = R`, where `ε : e' ≫ e ≅ 𝟙` and `η : 𝟙 ≅ e ≫ e'`
satisfy `tri : e ◁ ε.inv ≫ α⁻¹ ≫ η.inv ▷ e = ρ ≫ λ⁻¹`. -/
theorem varTgtFirst_varSrcFirst_cancel {a b c : C} {e : a ⟶ b} {e' : b ⟶ a} (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : e ◁ ε.inv ≫ (α_ e e' e).inv ≫ η.inv ▷ e = (ρ_ e).hom ≫ (λ_ e).inv)
    {F' : b ⟶ c} {G : a ⟶ c} (R : e ≫ F' ⟶ G) :
    e ◁ ((λ_ F').inv ≫ ε.inv ▷ F' ≫ (α_ e' e F').hom ≫ e' ◁ R) ≫ (α_ e e' G).inv ≫ η.inv ▷ G ≫ (λ_ G).hom = R := by
  have hx := whisker_exchange η.inv R
  calc e ◁ ((λ_ F').inv ≫ ε.inv ▷ F' ≫ (α_ e' e F').hom ≫ e' ◁ R) ≫ (α_ e e' G).inv ≫ η.inv ▷ G ≫ (λ_ G).hom
      = e ◁ (λ_ F').inv ≫ (α_ e (𝟙 b) F').inv ≫ (e ◁ ε.inv) ▷ F' ≫ (α_ e (e' ≫ e) F').hom ≫
          e ◁ (α_ e' e F').hom ≫ (α_ e e' (e ≫ F')).inv ≫ ((e ≫ e') ◁ R ≫ η.inv ▷ G) ≫ (λ_ G).hom := by
        bicategory
    _ = e ◁ (λ_ F').inv ≫ (α_ e (𝟙 b) F').inv ≫ (e ◁ ε.inv) ▷ F' ≫ (α_ e (e' ≫ e) F').hom ≫
          e ◁ (α_ e' e F').hom ≫ (α_ e e' (e ≫ F')).inv ≫ (η.inv ▷ (e ≫ F') ≫ 𝟙 a ◁ R) ≫ (λ_ G).hom := by
        rw [← hx]
    _ = e ◁ (λ_ F').inv ≫ (α_ e (𝟙 b) F').inv ≫ (e ◁ ε.inv ≫ (α_ e e' e).inv ≫ η.inv ▷ e) ▷ F' ≫
          (α_ (𝟙 a) e F').hom ≫ (λ_ (e ≫ F')).hom ≫ R := by
        bicategory
    _ = e ◁ (λ_ F').inv ≫ (α_ e (𝟙 b) F').inv ≫ ((ρ_ e).hom ≫ (λ_ e).inv) ▷ F' ≫
          (α_ (𝟙 a) e F').hom ≫ (λ_ (e ≫ F')).hom ≫ R := by
        rw [tri]
    _ = R := by
        bicategory

end Generic

section Swap23

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- (M1) The (2)(3) swap of the pair-Z right tail: `U_{X⊗Y} ⊗ a_{Z,W,V}` under `pentVar₂ X Y Z (W⊗V)` (the virtual `π(X,Y,Z,W⊗V)` in
normal-form letters, creating `a•_{X⊗Y,Z,W⊗V}`) followed by the (V4) mate along `a_{X⊗Y,Z,W⊗V}` of `pentagonInvPair (X⊗Y) Z W V` (consuming it)
equals `pentagonInvPair (X⊗Y) Z W V` first, then `π⁻¹_{X,Y,Z,W⊗V}` closed by the unit of `U_X ⊗ a_{Y,Z,W⊗V}`: the `a_{X⊗Y,Z,W⊗V}`-mating cancels
(`mate_swap'` and the two triangle identities). -/
theorem pentVar₂_closeRebracket_swap (X Y Z W V : B) :
    (𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V) ◁ (pentVar₂ X Y Z (W ⊗ V)).hom ≫ (α_ (𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V) (assocInv (X ⊗ Y) Z (W ⊗ V)) ((assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫ (assoc X (Y ⊗ Z) (W ⊗ V)))).inv ≫ (((pentagonInvPair (X ⊗ Y) Z W V).hom ≫ (assocInv (X ⊗ Y) (Z ⊗ W) V) ◁ (α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (assoc ((X ⊗ Y) ⊗ Z) W V) (assoc (X ⊗ Y) Z (W ⊗ V))).inv ≫ (α_ (assocInv (X ⊗ Y) (Z ⊗ W) V) ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ (assoc ((X ⊗ Y) ⊗ Z) W V)) (assoc (X ⊗ Y) Z (W ⊗ V))).inv) ▷ (assocInv (X ⊗ Y) Z (W ⊗ V)) ≫ (α_ ((assocInv (X ⊗ Y) (Z ⊗ W) V) ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ (assoc ((X ⊗ Y) ⊗ Z) W V)) (assoc (X ⊗ Y) Z (W ⊗ V)) (assocInv (X ⊗ Y) Z (W ⊗ V))).hom ≫ ((assocInv (X ⊗ Y) (Z ⊗ W) V) ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ (assoc ((X ⊗ Y) ⊗ Z) W V)) ◁ (assocUnit (X ⊗ Y) Z (W ⊗ V)).inv ≫ (ρ_ ((assocInv (X ⊗ Y) (Z ⊗ W) V) ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ (assoc ((X ⊗ Y) ⊗ Z) W V))).hom) ▷ ((assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫ (assoc X (Y ⊗ Z) (W ⊗ V))) =
    (pentagonInvPair (X ⊗ Y) Z W V).hom ▷ ((assoc X Y (Z ⊗ (W ⊗ V))) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))) ⊗≫ ((assocInv (X ⊗ Y) (Z ⊗ W) V) ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ (assoc ((X ⊗ Y) ⊗ Z) W V)) ◁ ((pentagonator X Y Z (W ⊗ V)).inv ▷ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V)) ⊗≫ ((assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫ (assoc X (Y ⊗ Z) (W ⊗ V))) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z (W ⊗ V))).inv ⊗≫ 𝟙 ((assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫ (assoc X (Y ⊗ Z) (W ⊗ V)))) := by
  have tri₂ : (assocCounit (X ⊗ Y) Z (W ⊗ V)).inv ▷ (assocInv (X ⊗ Y) Z (W ⊗ V)) ≫ (α_ (assocInv (X ⊗ Y) Z (W ⊗ V)) (assoc (X ⊗ Y) Z (W ⊗ V)) (assocInv (X ⊗ Y) Z (W ⊗ V))).hom ≫ (assocInv (X ⊗ Y) Z (W ⊗ V)) ◁ (assocUnit (X ⊗ Y) Z (W ⊗ V)).inv = (λ_ (assocInv (X ⊗ Y) Z (W ⊗ V))).hom ≫ (ρ_ (assocInv (X ⊗ Y) Z (W ⊗ V))).inv := by
    have h := assocCounit_inv_assocUnit_inv_left_id (X ⊗ Y) Z (W ⊗ V)
    rw [← cancel_epi (λ_ (assocInv (X ⊗ Y) Z (W ⊗ V))).inv, ← cancel_mono (ρ_ (assocInv (X ⊗ Y) Z (W ⊗ V))).hom]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h
  have triR := assocCounit_inv_assocUnit_inv_right (X ⊗ Y) Z (W ⊗ V)
  have h2 : (pentVar₂ X Y Z (W ⊗ V)).hom =
      (λ_ ((assoc X Y (Z ⊗ (W ⊗ V))) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V)))).inv ≫ (assocCounit (X ⊗ Y) Z (W ⊗ V)).inv ▷ ((assoc X Y (Z ⊗ (W ⊗ V))) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))) ≫ (α_ (assocInv (X ⊗ Y) Z (W ⊗ V)) (assoc (X ⊗ Y) Z (W ⊗ V)) ((assoc X Y (Z ⊗ (W ⊗ V))) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V)))).hom ≫ (assocInv (X ⊗ Y) Z (W ⊗ V)) ◁ ((α_ (assoc (X ⊗ Y) Z (W ⊗ V)) (assoc X Y (Z ⊗ (W ⊗ V))) (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))).inv ≫ ((pentagonator X Y Z (W ⊗ V)).inv ▷ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V)) ⊗≫ ((assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫ (assoc X (Y ⊗ Z) (W ⊗ V))) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z (W ⊗ V))).inv ⊗≫ 𝟙 ((assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫ (assoc X (Y ⊗ Z) (W ⊗ V))))) := by
    simp only [pentVar₂, varTgtLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
    bicategory
  have ms := mate_swap' (assocCounit (X ⊗ Y) Z (W ⊗ V)).symm (assocUnit (X ⊗ Y) Z (W ⊗ V)).symm (by simpa only [Iso.symm_hom] using tri₂) (pentVar₂ X Y Z (W ⊗ V)).hom (((pentagonInvPair (X ⊗ Y) Z W V).hom ≫ (assocInv (X ⊗ Y) (Z ⊗ W) V) ◁ (α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (assoc ((X ⊗ Y) ⊗ Z) W V) (assoc (X ⊗ Y) Z (W ⊗ V))).inv ≫ (α_ (assocInv (X ⊗ Y) (Z ⊗ W) V) ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ (assoc ((X ⊗ Y) ⊗ Z) W V)) (assoc (X ⊗ Y) Z (W ⊗ V))).inv) ▷ (assocInv (X ⊗ Y) Z (W ⊗ V)) ≫ (α_ ((assocInv (X ⊗ Y) (Z ⊗ W) V) ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ (assoc ((X ⊗ Y) ⊗ Z) W V)) (assoc (X ⊗ Y) Z (W ⊗ V)) (assocInv (X ⊗ Y) Z (W ⊗ V))).hom ≫ ((assocInv (X ⊗ Y) (Z ⊗ W) V) ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ (assoc ((X ⊗ Y) ⊗ Z) W V)) ◁ (assocUnit (X ⊗ Y) Z (W ⊗ V)).inv ≫ (ρ_ ((assocInv (X ⊗ Y) (Z ⊗ W) V) ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ (assoc ((X ⊗ Y) ⊗ Z) W V))).hom)
  simp only [Iso.symm_hom] at ms
  have g2 := varSrcLast_varTgtLast_cancel (assocCounit (X ⊗ Y) Z (W ⊗ V)).symm (assocUnit (X ⊗ Y) Z (W ⊗ V)) (by simpa only [Iso.symm_hom] using triR) ((pentagonInvPair (X ⊗ Y) Z W V).hom ≫ (assocInv (X ⊗ Y) (Z ⊗ W) V) ◁ (α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (assoc ((X ⊗ Y) ⊗ Z) W V) (assoc (X ⊗ Y) Z (W ⊗ V))).inv ≫ (α_ (assocInv (X ⊗ Y) (Z ⊗ W) V) ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ (assoc ((X ⊗ Y) ⊗ Z) W V)) (assoc (X ⊗ Y) Z (W ⊗ V))).inv)
  simp only [Iso.symm_hom] at g2
  have g3 := varTgtFirst_varSrcFirst_cancel (assocUnit (X ⊗ Y) Z (W ⊗ V)) (assocCounit (X ⊗ Y) Z (W ⊗ V)) triR ((α_ (assoc (X ⊗ Y) Z (W ⊗ V)) (assoc X Y (Z ⊗ (W ⊗ V))) (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))).inv ≫ ((pentagonator X Y Z (W ⊗ V)).inv ▷ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V)) ⊗≫ ((assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫ (assoc X (Y ⊗ Z) (W ⊗ V))) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z (W ⊗ V))).inv ⊗≫ 𝟙 ((assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫ (assoc X (Y ⊗ Z) (W ⊗ V)))))
  rw [ms, g2, h2, g3]
  bicategory

end Swap23

end Cattrace.MonoidalBicategory
