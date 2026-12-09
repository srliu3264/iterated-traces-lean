import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.TailPentagon
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.FrontTailSlot
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.FrontTailStrand

/-!
# The right tetrahedron T2 of (Σ), region F3: the front-tail identity on the cells

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`), part
`TetraRight/FrontTailCore` of the front-tail identity `tetraRight_front_tail` (G3 hand PX for G2's hand t2, 2026-12-02; text protocol).

After the landed tail pentagon `openingsResidue_tail_pentagon Y Y' Z Z' X X'` the front-tail identity reads: the link slot, the bottom tail slot
behind `U_{Y'} ⊗ ρ` and the second to eighth cells of the upper tail cell compose to the left tail followed by the lower tail cell. Both sides
are one normal form: the tensorators and `closeRebracket Z Z' X X'` on `U_{Y'} ⊗ (U_Y ⊗ −)`, the inverse counit of `a_{Y,Ez,Ex}` under
`U_{Y'} ⊗ −`, and `pentagonCell Y' Y Ez Ex` inverted.

* `pseudofunctor_strand_pair` (any pseudofunctor `F`): the identity `hcore` of `tetraRightFiveStrand_fiveStrand_inv` carried through `F`,
  between the constraints of `F` that merge and split the letters;
* `link_slot_post_exchange` (plain bicategory): the slot cell passes the five-strand cell (two interchanges);
* `tetraRightFrontTail_leftTail_postCell`: the landed tail pentagon read as: the left tail is the link slot, the bottom tail slot behind
  `U_{Y'} ⊗ ρ` and the post cell `rebracketPostA ≪≫ rebracketPostB` (the form the head uses);
* `tetraRightFrontTail_cells`: the identity, from the slot (`tetraRightFrontTail_botTailSlot_post`), the two five-strand cells at
  `F = tensorLeft Y'` and the right side (`tetraRightFrontTail_leftTail_slide`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Generic

variable {C D : Type u} [Bicategory.{w, v} C] [Bicategory.{w, v} D]

/-- An identity `hcore` of `C` between a pasting `fS⁻¹ ; τ ▷ b` and the cell `c₁ ◁ (mm ; d₂ ◁ ε⁻¹)` (structural isomorphisms written out),
carried through a pseudofunctor `F`: the images of `fS⁻¹` and `τ` between the constraints of `F` compose to the images of `mm` and `ε⁻¹`
behind `F c₁`. -/
theorem pseudofunctor_strand_pair (F : Pseudofunctor C D) {A₀ A₁ A₂ A₃ A₄ E : C}
    {c₁ : A₀ ⟶ A₁} {h₁ : A₁ ⟶ A₂} {h₂ : A₂ ⟶ A₃} {d₂ : A₁ ⟶ A₃} {a' : A₃ ⟶ A₄} {b : A₄ ⟶ A₃} {ρ : A₀ ⟶ E} {β : E ⟶ A₄}
    (fS : ρ ≫ β ≫ b ≅ (c₁ ≫ h₁) ≫ h₂) (τ : ρ ≫ β ≅ c₁ ≫ d₂ ≫ a') (mm : h₁ ≫ h₂ ⟶ d₂) (ε : a' ≫ b ≅ 𝟙 A₃)
    (hcore : fS.inv ≫ (α_ ρ β b).inv ≫ τ.hom ▷ b =
      (α_ c₁ h₁ h₂).hom ≫ c₁ ◁ (mm ≫ (ρ_ d₂).inv ≫ d₂ ◁ ε.inv ≫ (α_ d₂ a' b).inv) ≫ (α_ c₁ (d₂ ≫ a') b).inv) :
    ((F.mapComp c₁ h₁).inv ▷ F.map h₂ ≫ (F.mapComp (c₁ ≫ h₁) h₂).inv ≫ F.map₂ fS.inv ≫ (F.mapComp ρ (β ≫ b)).hom ≫
          F.map ρ ◁ (F.mapComp β b).hom) ≫ (α_ _ _ _).inv ≫
        ((F.mapComp ρ β).inv ≫ F.map₂ τ.hom ≫ (F.mapComp c₁ (d₂ ≫ a')).hom ≫ F.map c₁ ◁ (F.mapComp d₂ a').hom) ▷ F.map b =
      (α_ _ _ _).hom ≫ F.map c₁ ◁ ((F.mapComp h₁ h₂).inv ≫ F.map₂ mm ≫ (ρ_ _).inv ≫
          F.map d₂ ◁ ((F.mapId A₃).inv ≫ F.map₂ ε.inv ≫ (F.mapComp a' b).hom) ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv := by
  have h1 := F.mapComp_assoc_right_hom ρ β b
  have hF := congrArg (fun t => F.map₂ t ≫ (F.mapComp (c₁ ≫ d₂ ≫ a') b).hom) hcore
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right, Category.assoc, Iso.inv_hom_id, Category.comp_id] at hF
  have h5 := F.mapComp_assoc_right_hom c₁ (d₂ ≫ a') b
  have h5' : F.map₂ (α_ c₁ (d₂ ≫ a') b).inv ≫ (F.mapComp (c₁ ≫ d₂ ≫ a') b).hom ≫ (F.mapComp c₁ (d₂ ≫ a')).hom ▷ F.map b =
      (F.mapComp c₁ ((d₂ ≫ a') ≫ b)).hom ≫ F.map c₁ ◁ (F.mapComp (d₂ ≫ a') b).hom ≫ (α_ _ _ _).inv := by
    rw [reassoc_of% h5, Iso.hom_inv_id, Category.comp_id]
  have h6 := F.mapComp_assoc_right_hom d₂ a' b
  have h6' : F.map₂ (α_ d₂ a' b).inv ≫ (F.mapComp (d₂ ≫ a') b).hom ≫ (F.mapComp d₂ a').hom ▷ F.map b =
      (F.mapComp d₂ (a' ≫ b)).hom ≫ F.map d₂ ◁ (F.mapComp a' b).hom ≫ (α_ _ _ _).inv := by
    rw [reassoc_of% h6, Iso.hom_inv_id, Category.comp_id]
  have h7 := F.whiskerLeft_mapId_inv d₂
  have hX : F.map₂ (mm ≫ (ρ_ d₂).inv ≫ d₂ ◁ ε.inv ≫ (α_ d₂ a' b).inv) ≫ (F.mapComp (d₂ ≫ a') b).hom ≫
        (F.mapComp d₂ a').hom ▷ F.map b =
      F.map₂ mm ≫ (ρ_ _).inv ≫ F.map d₂ ◁ (F.mapId A₃).inv ≫ F.map d₂ ◁ F.map₂ ε.inv ≫ F.map d₂ ◁ (F.mapComp a' b).hom ≫
        (α_ _ _ _).inv := by
    simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Category.assoc]
    rw [h6', Iso.inv_hom_id_assoc, h7]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hX' := congrArg (fun t => F.map c₁ ◁ t) hX
  simp only [Bicategory.whiskerLeft_comp] at hX'
  simp only [Category.assoc, comp_whiskerRight, Bicategory.whiskerLeft_comp]
  rw [reassoc_of% h1, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, reassoc_of% hF, F.mapComp_assoc_left_inv_assoc c₁ h₁ h₂,
    ← PrelaxFunctor.map₂_comp_assoc, Iso.inv_hom_id, PrelaxFunctor.map₂_id, Category.id_comp, Pseudofunctor.map₂_whisker_left]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h5', Iso.inv_hom_id_assoc, ← associator_inv_naturality_middle, reassoc_of% hX']

end Generic

section Exchange

variable {C : Type u} [Bicategory.{w, v} C] {T₀ T₁ T₂ T₃ T₄ T₅ : C}

/-- The slot cell `M = β₁ ◁ (β₂ ◁ Pinv)` between the splitting `m` of the letter `Fβ` and its merging passes the cell `Λ₂` (two
interchanges, `m ; m⁻¹`): what is left in front is the pasting `Λ₁ ; Λ₂ ▷ Fb = ΩD`. -/
theorem link_slot_post_exchange {Fρ : T₀ ⟶ T₁} {β₁ : T₁ ⟶ T₂} {β₂ : T₂ ⟶ T₃} {Fβ : T₁ ⟶ T₃} {Fb : T₃ ⟶ T₄} {e : T₄ ⟶ T₅}
    {e' : T₃ ⟶ T₅} {s : T₀ ⟶ T₄} {t : T₀ ⟶ T₃} (m : Fβ ≅ β₁ ≫ β₂) (Λ₁ : s ⟶ Fρ ≫ Fβ ≫ Fb) (Λ₂ : Fρ ≫ Fβ ⟶ t)
    (M : β₁ ≫ β₂ ≫ Fb ≫ e ⟶ β₁ ≫ β₂ ≫ e') (Pinv : Fb ≫ e ⟶ e') (hM : M = β₁ ◁ (β₂ ◁ Pinv))
    {ΩD : s ⟶ t ≫ Fb} (hΛ : Λ₁ ≫ (α_ Fρ Fβ Fb).inv ≫ Λ₂ ▷ Fb = ΩD) :
    (𝟙 _ ⊗≫ Λ₁ ▷ e ⊗≫ Fρ ◁ (m.hom ▷ (Fb ≫ e)) ⊗≫ Fρ ◁ M ⊗≫ (Fρ ◁ m.inv) ▷ e' ⊗≫ Λ₂ ▷ e' ⊗≫ 𝟙 _ : s ≫ e ⟶ t ≫ e') =
      𝟙 _ ⊗≫ ΩD ▷ e ⊗≫ t ◁ Pinv ⊗≫ 𝟙 _ := by
  subst hM hΛ
  calc _ = 𝟙 _ ⊗≫ Λ₁ ▷ e ⊗≫ Fρ ◁ (m.hom ▷ (Fb ≫ e) ≫ (β₁ ≫ β₂) ◁ Pinv) ⊗≫ (Fρ ◁ m.inv) ▷ e' ⊗≫ Λ₂ ▷ e' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ Λ₁ ▷ e ⊗≫ Fρ ◁ (Fβ ◁ Pinv ≫ m.hom ▷ e') ⊗≫ (Fρ ◁ m.inv) ▷ e' ⊗≫ Λ₂ ▷ e' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ Λ₁ ▷ e ⊗≫ (Fρ ≫ Fβ) ◁ Pinv ⊗≫ (Fρ ◁ (m.hom ≫ m.inv)) ▷ e' ⊗≫ Λ₂ ▷ e' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ Λ₁ ▷ e ⊗≫ ((Fρ ≫ Fβ) ◁ Pinv ≫ Λ₂ ▷ e') ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ Λ₁ ▷ e ⊗≫ (Λ₂ ▷ (Fb ≫ e) ≫ t ◁ Pinv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

end Exchange

-- PIECE INSTANCE
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The front-tail identity on the cells.** Left: the link slot, the bottom tail slot behind `U_{Y'} ⊗ ρ`, then the second to eighth cells of
the upper tail cell `tetraRightFrontTailTop` (R0 of `Θ_R(X, X', W, Y')`, `pentagonCell Y' Y Z' Z` under `− ⊗ U_{Ex}`, the inverse tensorator, the
naturality of `a•` at `(U_{Y'}, a_{Y,Z',Z}, U_{Ex})`, the tensorator, the five-strand cell under `U_{Y'} ⊗ −`, the inverse tensorator). Right: the
left tail, then the five cells of the lower tail cell `tetraRightFrontTailBot` (the first three grouped with the left tail, as in
`tetraRightFrontTail_leftTail_slide`). -/
theorem tetraRightFrontTail_cells (X X' Y Y' Z Z' : B) :
    (openingsResidueLinkSlot Y Y' Z Z' X X').hom ⊗≫
        (𝟙 Y' ⊗ₘ (assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X))) ◁ (openingsResidueBotTailSlot Y Y' Z Z' X X').hom ⊗≫
        (𝟙 Y' ⊗ₘ (assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X))) ◁ ((cyclicShiftPentR0 X X' ((Y ⊗ Z') ⊗ Z) Y').inv ▷ (((assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) ⊗ₘ 𝟙 (X' ⊗ X)) ≫ assoc (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X))) ⊗≫
        ((𝟙 Y' ⊗ₘ (assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X))) ≫ (𝟙 Y' ⊗ₘ assoc ((Y ⊗ Z') ⊗ Z) X' X) ≫ assocInv Y' ((Y ⊗ Z') ⊗ Z) (X' ⊗ X)) ◁
          ((tensorRightIso₁₁ (pentagonCell Y' Y Z' Z) (X' ⊗ X)).hom ▷ assoc (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X)) ⊗≫
        ((𝟙 Y' ⊗ₘ (assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X))) ≫ (𝟙 Y' ⊗ₘ assoc ((Y ⊗ Z') ⊗ Z) X' X) ≫ assocInv Y' ((Y ⊗ Z') ⊗ Z) (X' ⊗ X)) ◁
          ((tensorRightComp (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z)) (X' ⊗ X)).inv ▷ assoc (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X)) ⊗≫
        ((𝟙 Y' ⊗ₘ (assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X))) ≫ (𝟙 Y' ⊗ₘ assoc ((Y ⊗ Z') ⊗ Z) X' X)) ◁
          ((assocInvNat (𝟙 Y') (assoc Y Z' Z) (𝟙 (X' ⊗ X))).inv ▷ ((assocInv Y' Y (Z' ⊗ Z) ⊗ₘ 𝟙 (X' ⊗ X)) ≫ assoc (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X))) ⊗≫
        (tensorLeftComp₃ Y' (assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) (assoc ((Y ⊗ Z') ⊗ Z) X' X) (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))).hom ▷
          (assocInv Y' (Y ⊗ (Z' ⊗ Z)) (X' ⊗ X) ≫ (assocInv Y' Y (Z' ⊗ Z) ⊗ₘ 𝟙 (X' ⊗ X)) ≫ assoc (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X)) ⊗≫
        (tensorLeftIso₁₁ Y' (Iso.refl ((assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' X ≫ (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))) ≪⊗≫ tetraRightFiveStrand X X' Y Z Z')).hom ▷
          (assocInv Y' (Y ⊗ (Z' ⊗ Z)) (X' ⊗ X) ≫ (assocInv Y' Y (Z' ⊗ Z) ⊗ₘ 𝟙 (X' ⊗ X)) ≫ assoc (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X)) ⊗≫
        (tensorLeftComp₃ Y' (assoc Y Z' ((Z ⊗ X') ⊗ X)) (𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)) (assocInv Y (Z' ⊗ Z) (X' ⊗ X))).inv ▷
          (assocInv Y' (Y ⊗ (Z' ⊗ Z)) (X' ⊗ X) ≫ (assocInv Y' Y (Z' ⊗ Z) ⊗ₘ 𝟙 (X' ⊗ X)) ≫ assoc (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X)) ⊗≫ 𝟙 _ =
      (((openingsResidueLeftTail Y Y' Z Z' X X').hom ⊗≫
          (cyclicShiftPentR0 ((Z ⊗ X') ⊗ X) Z' Y Y').inv ▷ (𝟙 (Y' ⊗ Y) ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)) ⊗≫
          ((𝟙 Y' ⊗ₘ assoc Y Z' ((Z ⊗ X') ⊗ X)) ≫ assocInv Y' Y (Z' ⊗ ((Z ⊗ X') ⊗ X))) ◁ (tensorIdLeft Y' Y (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)).inv ⊗≫
          (𝟙 Y' ⊗ₘ assoc Y Z' ((Z ⊗ X') ⊗ X)) ◁ (assocInvNat (𝟙 Y') (𝟙 Y) (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)).inv ⊗≫ 𝟙 _ :
            (𝟙 Y' ⊗ₘ assoc Y Z' ((Z ⊗ X') ⊗ X)) ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' X))) ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ X))) ≫ assocInv Y' Y ((Z' ⊗ Z) ⊗ (X' ⊗ X)) ⟶
              (𝟙 Y' ⊗ₘ assoc Y Z' ((Z ⊗ X') ⊗ X)) ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X))) ≫ assocInv Y' Y ((Z' ⊗ Z) ⊗ (X' ⊗ X))) ⊗≫
        ((𝟙 Y' ⊗ₘ assoc Y Z' ((Z ⊗ X') ⊗ X)) ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)))) ◁
          ((whiskerLeftEquivCounit Y' (assocCounit Y (Z' ⊗ Z) (X' ⊗ X))).inv ▷ assocInv Y' Y ((Z' ⊗ Z) ⊗ (X' ⊗ X))) ⊗≫
        ((𝟙 Y' ⊗ₘ assoc Y Z' ((Z ⊗ X') ⊗ X)) ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X))) ≫ (𝟙 Y' ⊗ₘ assocInv Y (Z' ⊗ Z) (X' ⊗ X))) ◁
          (pentagonCell Y' Y (Z' ⊗ Z) (X' ⊗ X)).inv ⊗≫ 𝟙 _ :
        (𝟙 Y' ⊗ₘ assoc Y Z' ((Z ⊗ X') ⊗ X)) ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' X))) ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ X))) ≫ assocInv Y' Y ((Z' ⊗ Z) ⊗ (X' ⊗ X)) ⟶
          (𝟙 Y' ⊗ₘ assoc Y Z' ((Z ⊗ X') ⊗ X)) ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X))) ≫ (𝟙 Y' ⊗ₘ assocInv Y (Z' ⊗ Z) (X' ⊗ X)) ≫ assocInv Y' (Y ⊗ (Z' ⊗ Z)) (X' ⊗ X) ≫
            (assocInv Y' Y (Z' ⊗ Z) ⊗ₘ 𝟙 (X' ⊗ X)) ≫ assoc (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X)) := by
  have hR := tetraRightFrontTail_leftTail_slide X X' Y Y' Z Z'
  have hM := tetraRightFrontTail_botTailSlot_post X X' Y Y' Z Z'
  have hΛ := pseudofunctor_strand_pair (tensorLeft Y') (fiveStrand Y Z Z' X X')
    (Iso.refl ((assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' X ≫ (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))) ≪⊗≫ tetraRightFiveStrand X X' Y Z Z')
    ((tensorLeftComp Y (𝟙 Z' ⊗ₘ assoc Z X' X) (assocInv Z' Z (X' ⊗ X))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (closeRebracket Z Z' X X').hom))
    (assocCounit Y (Z' ⊗ Z) (X' ⊗ X)) (tetraRightFiveStrand_fiveStrand_inv X X' Y Z Z')
  simp only [PrelaxFunctor.map₂_comp] at hΛ
  dsimp only [tensorLeft_obj, tensorLeft_map, tensorLeft_map₂] at hΛ
  simp only [tensorLeft_mapComp_eq, tensorLeft_mapId, Iso.symm_hom, Iso.symm_inv] at hΛ
  have key := link_slot_post_exchange (tensorLeftComp Y' (assoc ((Y ⊗ Z') ⊗ Z) X' X) (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))).symm _ _ _ _ hM hΛ
  have key' := congrArg (fun t => (𝟙 _ ⊗≫ t ⊗≫ 𝟙 _ :
    (𝟙 Y' ⊗ₘ assoc Y Z' ((Z ⊗ X') ⊗ X)) ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' X))) ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ X))) ≫ assocInv Y' Y ((Z' ⊗ Z) ⊗ (X' ⊗ X)) ⟶
      (𝟙 Y' ⊗ₘ assoc Y Z' ((Z ⊗ X') ⊗ X)) ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X))) ≫ (𝟙 Y' ⊗ₘ assocInv Y (Z' ⊗ Z) (X' ⊗ X)) ≫ assocInv Y' (Y ⊗ (Z' ⊗ Z)) (X' ⊗ X) ≫
        (assocInv Y' Y (Z' ⊗ Z) ⊗ₘ 𝟙 (X' ⊗ X)) ≫ assoc (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X))) key
  refine Eq.trans ?_ (key'.trans ?_)
  · simp only [openingsResidueLinkSlot, openRebracket, openTailBot, tensorLeftComp₃, tensorLeftIso₁₁, bicategoricalIsoComp,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
    bicategory
  · rw [hR]
    simp only [whiskerLeftEquivCounit, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
    bicategory

/-- **The landed tail pentagon in the form the head uses**: `openingsResidue_tail_pentagon Y Y' Z Z' X X'` with its right tail unfolded — the
left tail is the link slot, the bottom tail slot behind `U_{Y'} ⊗ ρ`, then the post cell `rebracketPostA ≪≫ rebracketPostB` at
`(Y', Y, Z', Z, X', X)`. -/
theorem tetraRightFrontTail_leftTail_postCell (X X' Y Y' Z Z' : B) :
    (openingsResidueLeftTail Y Y' Z Z' X X').hom =
      ((openingsResidueLinkSlot Y Y' Z Z' X X').hom ⊗≫
          (𝟙 Y' ⊗ₘ (assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X))) ◁ (openingsResidueBotTailSlot Y Y' Z Z' X X').hom ⊗≫ 𝟙 _ :
        openingsResidueTailTop Y Y' Z Z' X X' ⟶
          (𝟙 Y' ⊗ₘ openRebracket Y Z Z' X X') ≫ openingsResidueFirstTail Y Y' Z Z' X X') ⊗≫
        (rebracketPostA Y' Y Z' Z X' X ≪≫ rebracketPostB Y' Y Z' Z X' X).hom ⊗≫ 𝟙 _ := by
  rw [openingsResidue_tail_pentagon]
  simp only [openingsResidueRightTail, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom]
  bicategory

end Cattrace.BraidedMonoidalBicategory
