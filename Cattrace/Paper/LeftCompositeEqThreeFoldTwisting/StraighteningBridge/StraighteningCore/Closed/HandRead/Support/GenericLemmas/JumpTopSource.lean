import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.GenericLemmas.Defs

/-!
# Part H: the cube lemma (3) `hsGen_jumpTopSource` (body by group 2)

Statement text as in `GENERIC_LEMMAS.lean` (frozen); the body as spliced by `gen_generic.py` (BODIES, OPTS).
-/

universe u v w

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedVariables false

noncomputable section

/-- **Jump = braiding–unit law + `braidNat` at the source** (rung `hsL_B1ab`, rows B1a, B1b): the hand's `runitInv_iso_lunitInv_braidUnit X`
and `(braidNat S (𝟙 X)).symm` equal, through the dictionaries, the engine's `jumpUnderTop W₂ S`, `jumpUnderStrand W₁ W₂ S` and the hexagon
merge `'r'` (`hexRVar₁ (Z₁ ⊗ Z₂) W₁ W₂`, `rebr`) creating `⟦(Z₁ Z₂) ▷ (W₁ W₂)⟧`. -/
theorem hsGen_jumpTopSource (W₁ W₂ Z₁ Z₂ : B) (S : unitObj B ⟶ Z₁ ⊗ Z₂) :
    (hsGenJumpDict0 W₁ W₂ Z₁ Z₂ S).hom ≫ (hsGenJumpHand W₁ W₂ Z₁ Z₂ S).hom ≫ (hsGenJumpDict2 W₁ W₂ Z₁ Z₂ S).hom =
      (hsGenJumpStep1 W₁ W₂ Z₁ Z₂ S ≪≫ hsGenJumpStep2 W₁ W₂ Z₁ Z₂ S ≪≫ hsGenJumpStep3 W₁ W₂ Z₁ Z₂ S).hom := by
  -- (a) the hand's cells B1a, B1b are the syllepsis-free jump `top_insert_cross S (W₁ ⊗ W₂)` (Inserts), whiskered by
  -- the associator: `runitInv_iso_lunitInv_braidUnit X` is `(braidUnitInvU X).symm` (both solve `u_X` along `L_X`, `R_X`).
  have hU : runitInv_iso_lunitInv_braidUnit (W₁ ⊗ W₂) = (braidUnitInvU (W₁ ⊗ W₂)).symm := by
    ext
    set_option backward.isDefEq.respectTransparency false in
    simp only [runitInv_iso_lunitInv_braidUnit, lunitRunitInv_iso_braidUnit, braidUnitInvU, varSrcFirst, varTgtLast,
      varTgtFirst, varSrcLast, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  have hHand : (hsGenJumpHand W₁ W₂ Z₁ Z₂ S).hom =
      (α_ (runitInv (W₁ ⊗ W₂)) (𝟙 (W₁ ⊗ W₂) ⊗ₘ S) (assoc W₁ W₂ (Z₁ ⊗ Z₂))).inv ≫
        (top_insert_cross S (W₁ ⊗ W₂)).hom ▷ assoc W₁ W₂ (Z₁ ⊗ Z₂) ≫
        (α_ (lunitInv (W₁ ⊗ W₂)) ((S ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂)) (assoc W₁ W₂ (Z₁ ⊗ Z₂))).hom ≫
        lunitInv (W₁ ⊗ W₂) ◁ (α_ (S ⊗ₘ 𝟙 (W₁ ⊗ W₂)) (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂)) (assoc W₁ W₂ (Z₁ ⊗ Z₂))).hom := by
    simp only [hsGenJumpHand, top_insert_cross, hU, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory
  -- (b) the syllepsis-free jump is the engine's jump cell: `top_insert_cross S X = jumpUnderCell X S` (at `X = W₁ ⊗ W₂`).
  -- Inputs: `syllepsis_unit_left X` (the unit law of `ν` at `(I, X)`, a coherence input), the symmetry axiom
  -- `syllepsis_symmetry X I` (turning it into the law at `(X, I)`, `hSUR`), the mate identity of `braidUnitInvZeta X`
  -- (`hζ`, from the (V3) round trip and the left triangle of `L_X`), the inverse-unit form `hstar`
  -- (`ρ⁻¹ ≫ R• ◁ ν⁻¹ ≫ α⁻¹ ≫ ζ• ▷ b_{I,X} = u•⁻¹`, closed by the right triangle of `R_X`), and the modification law
  -- of `ν` at `(U_X, S)` (`syllepsis_insert_either_side`), which moves `ν_{X,Z}` and `b_{(U_X,S)}` to `ν_{X,I}` and `b_{(S,U_X)}`.
  have hb : ∀ (X : B) {Z : B} (S : unitObj B ⟶ Z), top_insert_cross S X = jumpUnderCell X S := by
    intro X Z S
    have hSUR : (α_ (braid X (unitObj B)) (braid (unitObj B) X) (runit X)).hom ≫
          braid X (unitObj B) ◁ (braidUnitUIso X).hom ≫ (braidUnitZetaIso X).hom =
        (syllepsis X (unitObj B)).hom ▷ runit X ≫ (λ_ (runit X)).hom := by
      have hL := syllepsis_unit_left X
      have hS := SymmetricMonoidalBicategory.syllepsis_symmetry X (unitObj B)
      rw [← cancel_epi ((braid X (unitObj B) ≫ braid (unitObj B) X) ◁ (braidUnitZetaIso X).hom)]
      calc (braid X (unitObj B) ≫ braid (unitObj B) X) ◁ (braidUnitZetaIso X).hom ≫
            (α_ (braid X (unitObj B)) (braid (unitObj B) X) (runit X)).hom ≫
              braid X (unitObj B) ◁ (braidUnitUIso X).hom ≫ (braidUnitZetaIso X).hom
          = (α_ _ _ _).hom ≫ braid X (unitObj B) ◁ ((α_ _ _ _).inv ≫
              ((α_ (braid (unitObj B) X) (braid X (unitObj B)) (lunit X)).hom ≫
                braid (unitObj B) X ◁ braidUnitZeta X ≫ braidUnitU X)) ≫ (braidUnitZetaIso X).hom := by
            bicategory
        _ = (α_ _ _ _).hom ≫ braid X (unitObj B) ◁ ((α_ _ _ _).inv ≫
              ((syllepsis (unitObj B) X).hom ▷ lunit X ≫ (λ_ (lunit X)).hom)) ≫ (braidUnitZetaIso X).hom := by
            rw [hL]
        _ = (α_ (braid X (unitObj B) ≫ braid (unitObj B) X) (braid X (unitObj B)) (lunit X)).inv ≫
              ((α_ (braid X (unitObj B)) (braid (unitObj B) X) (braid X (unitObj B))).hom ≫
                braid X (unitObj B) ◁ (syllepsis (unitObj B) X).hom ≫ (ρ_ (braid X (unitObj B))).hom) ▷ lunit X ≫
              (braidUnitZetaIso X).hom := by
            bicategory
        _ = (α_ (braid X (unitObj B) ≫ braid (unitObj B) X) (braid X (unitObj B)) (lunit X)).inv ≫
              ((syllepsis X (unitObj B)).hom ▷ braid X (unitObj B) ≫ (λ_ (braid X (unitObj B))).hom) ▷ lunit X ≫
              (braidUnitZetaIso X).hom := by
            rw [hS]
        _ = (syllepsis X (unitObj B)).hom ▷ (braid X (unitObj B) ≫ lunit X) ≫ 𝟙 _ ◁ (braidUnitZetaIso X).hom ≫
              (λ_ (runit X)).hom := by
            bicategory
        _ = (braid X (unitObj B) ≫ braid (unitObj B) X) ◁ (braidUnitZetaIso X).hom ≫
              ((syllepsis X (unitObj B)).hom ▷ runit X ≫ (λ_ (runit X)).hom) := by
            rw [whisker_exchange_assoc]
    have hζ : (braidUnitInvZeta X).hom ▷ lunit X ≫ (lunitCounit X).hom =
        (α_ (runitInv X) (braid X (unitObj B)) (lunit X)).hom ≫ runitInv X ◁ (braidUnitZetaIso X).hom ≫
          (runitCounit X).hom := by
      have hrt := varSrcLast_whiskerRight_cancel (lunitUnit X) (lunitCounit X) (lunit_left_triangle X)
        (braidUnitZetaIso X)
      rw [← hrt]
      set_option backward.isDefEq.respectTransparency false in
      simp only [braidUnitInvZeta, varTgtFirst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Category.assoc, comp_whiskerRight]
      calc _ = 𝟙 _ ⊗≫ runitInv X ◁ ((varSrcLast (lunitUnit X) (braidUnitZetaIso X)).hom ▷ lunit X) ⊗≫
            ((runitCounit X).hom ▷ (lunitInv X ≫ lunit X) ≫ 𝟙 X ◁ (lunitCounit X).hom) ⊗≫ 𝟙 _ := by
            bicategory
        _ = 𝟙 _ ⊗≫ runitInv X ◁ ((varSrcLast (lunitUnit X) (braidUnitZetaIso X)).hom ▷ lunit X) ⊗≫
            ((runitInv X ≫ runit X) ◁ (lunitCounit X).hom ≫ (runitCounit X).hom ▷ 𝟙 X) ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange]
        _ = _ := by bicategory
    have hstar : (ρ_ (runitInv X)).inv ≫ runitInv X ◁ (syllepsis X (unitObj B)).inv ≫
          (α_ (runitInv X) (braid X (unitObj B)) (braid (unitObj B) X)).inv ≫
          (braidUnitInvZeta X).hom ▷ braid (unitObj B) X =
        (braidUnitInvU X).inv := by
      rw [← Iso.comp_hom_eq_id]
      have hT := ((runitEquiv B).app X).adj.rightUnitor_inv_right_triangle
      calc _ = 𝟙 _ ⊗≫ runitInv X ◁ (syllepsis X (unitObj B)).inv ⊗≫
            ((braidUnitInvZeta X).hom ▷ braid (unitObj B) X ≫
              lunitInv X ◁ (varSrcLast (runitUnit X) (braidUnitUIso X)).hom) ⊗≫
            ((lunitCounit X).hom ▷ runitInv X) ⊗≫ 𝟙 _ := by
            set_option backward.isDefEq.respectTransparency false in
            simp only [braidUnitInvU, varTgtFirst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
              Category.assoc]
            bicategory
        _ = 𝟙 _ ⊗≫ runitInv X ◁ (syllepsis X (unitObj B)).inv ⊗≫
            ((runitInv X ≫ braid X (unitObj B)) ◁ (varSrcLast (runitUnit X) (braidUnitUIso X)).hom ≫
              (braidUnitInvZeta X).hom ▷ (lunit X ≫ runitInv X)) ⊗≫
            ((lunitCounit X).hom ▷ runitInv X) ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]
        _ = 𝟙 _ ⊗≫ runitInv X ◁ (syllepsis X (unitObj B)).inv ⊗≫
            (runitInv X ≫ braid X (unitObj B)) ◁ (varSrcLast (runitUnit X) (braidUnitUIso X)).hom ⊗≫
            ((braidUnitInvZeta X).hom ▷ lunit X ≫ (lunitCounit X).hom) ▷ runitInv X ⊗≫ 𝟙 _ := by
            bicategory
        _ = 𝟙 _ ⊗≫ runitInv X ◁ (syllepsis X (unitObj B)).inv ⊗≫
            (runitInv X ≫ braid X (unitObj B)) ◁ (varSrcLast (runitUnit X) (braidUnitUIso X)).hom ⊗≫
            ((α_ (runitInv X) (braid X (unitObj B)) (lunit X)).hom ≫ runitInv X ◁ (braidUnitZetaIso X).hom ≫
              (runitCounit X).hom) ▷ runitInv X ⊗≫ 𝟙 _ := by
            rw [hζ]
        _ = (ρ_ (runitInv X)).inv ≫ runitInv X ◁ ((syllepsis X (unitObj B)).inv ≫ (ρ_ _).inv ≫
              (braid X (unitObj B) ≫ braid (unitObj B) X) ◁ (runitUnit X).hom ≫ (α_ _ _ _).inv ≫
              ((α_ (braid X (unitObj B)) (braid (unitObj B) X) (runit X)).hom ≫
                braid X (unitObj B) ◁ (braidUnitUIso X).hom ≫ (braidUnitZetaIso X).hom) ▷ runitInv X) ≫
            (α_ _ _ _).inv ≫ (runitCounit X).hom ▷ runitInv X ≫ (λ_ _).hom := by
            set_option backward.isDefEq.respectTransparency false in
            simp only [varSrcLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
              whiskerLeft_comp, comp_whiskerRight]
            bicategory
        _ = (ρ_ (runitInv X)).inv ≫ runitInv X ◁ ((syllepsis X (unitObj B)).inv ≫ (ρ_ _).inv ≫
              (braid X (unitObj B) ≫ braid (unitObj B) X) ◁ (runitUnit X).hom ≫ (α_ _ _ _).inv ≫
              ((syllepsis X (unitObj B)).hom ▷ runit X ≫ (λ_ (runit X)).hom) ▷ runitInv X) ≫
            (α_ _ _ _).inv ≫ (runitCounit X).hom ▷ runitInv X ≫ (λ_ _).hom := by
            rw [hSUR]
        _ = (ρ_ (runitInv X)).inv ≫ runitInv X ◁ ((syllepsis X (unitObj B)).inv ≫ (ρ_ _).inv ≫
              ((braid X (unitObj B) ≫ braid (unitObj B) X) ◁ (runitUnit X).hom ≫
                (syllepsis X (unitObj B)).hom ▷ (runit X ≫ runitInv X)) ≫ (α_ _ _ _).inv ≫
              (λ_ (runit X)).hom ▷ runitInv X) ≫
            (α_ _ _ _).inv ≫ (runitCounit X).hom ▷ runitInv X ≫ (λ_ _).hom := by
            bicategory
        _ = (ρ_ (runitInv X)).inv ≫ runitInv X ◁ ((syllepsis X (unitObj B)).inv ≫ (ρ_ _).inv ≫
              ((syllepsis X (unitObj B)).hom ▷ 𝟙 _ ≫ 𝟙 _ ◁ (runitUnit X).hom) ≫ (α_ _ _ _).inv ≫
              (λ_ (runit X)).hom ▷ runitInv X) ≫
            (α_ _ _ _).inv ≫ (runitCounit X).hom ▷ runitInv X ≫ (λ_ _).hom := by
            rw [whisker_exchange]
        _ = (ρ_ (runitInv X)).inv ≫ runitInv X ◁ (((syllepsis X (unitObj B)).inv ≫ (syllepsis X (unitObj B)).hom) ≫
              (ρ_ _).inv ≫ 𝟙 _ ◁ (runitUnit X).hom ≫ (α_ _ _ _).inv ≫ (λ_ (runit X)).hom ▷ runitInv X) ≫
            (α_ _ _ _).inv ≫ (runitCounit X).hom ▷ runitInv X ≫ (λ_ _).hom := by
            bicategory
        _ = (ρ_ (runitInv X)).inv ≫ runitInv X ◁ (runitUnit X).hom ≫
            (α_ _ _ _).inv ≫ (runitCounit X).hom ▷ runitInv X ≫ (λ_ _).hom := by
            rw [Iso.inv_hom_id, Category.id_comp]
            bicategory
        _ = 𝟙 _ := hT
    have h := syllepsis_insert_either_side (𝟙 X) S
    ext
    simp only [top_insert_cross, jumpUnderCell, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp, comp_whiskerRight]
    rw [← hstar]
    calc _ = 𝟙 _ ⊗≫ runitInv X ◁ ((λ_ (𝟙 X ⊗ₘ S)).inv ≫ (syllepsis X (unitObj B)).inv ▷ (𝟙 X ⊗ₘ S) ≫
              (α_ (braid X (unitObj B)) (braid (unitObj B) X) (𝟙 X ⊗ₘ S)).hom) ⊗≫
            ((braidUnitInvZeta X).hom ▷ (braid (unitObj B) X ≫ (𝟙 X ⊗ₘ S)) ≫ lunitInv X ◁ (braidNat S (𝟙 X)).inv) ⊗≫
            𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ runitInv X ◁ ((λ_ (𝟙 X ⊗ₘ S)).inv ≫ (syllepsis X (unitObj B)).inv ▷ (𝟙 X ⊗ₘ S) ≫
              (α_ (braid X (unitObj B)) (braid (unitObj B) X) (𝟙 X ⊗ₘ S)).hom) ⊗≫
            ((runitInv X ≫ braid X (unitObj B)) ◁ (braidNat S (𝟙 X)).inv ≫
              (braidUnitInvZeta X).hom ▷ ((S ⊗ₘ 𝟙 X) ≫ braid Z X)) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ runitInv X ◁ ((λ_ (𝟙 X ⊗ₘ S)).inv ≫ (syllepsis X (unitObj B)).inv ▷ (𝟙 X ⊗ₘ S) ≫
              (α_ (braid X (unitObj B)) (braid (unitObj B) X) (𝟙 X ⊗ₘ S)).hom ≫
              braid X (unitObj B) ◁ (braidNat S (𝟙 X)).inv) ⊗≫
            (braidUnitInvZeta X).hom ▷ ((S ⊗ₘ 𝟙 X) ≫ braid Z X) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ runitInv X ◁ ((ρ_ (𝟙 X ⊗ₘ S)).inv ≫ (𝟙 X ⊗ₘ S) ◁ (syllepsis X Z).inv ≫
              (α_ (𝟙 X ⊗ₘ S) (braid X Z) (braid Z X)).inv ≫ (braidNat (𝟙 X) S).hom ▷ braid Z X ≫
              (α_ (braid X (unitObj B)) (S ⊗ₘ 𝟙 X) (braid Z X)).hom) ⊗≫
            (braidUnitInvZeta X).hom ▷ ((S ⊗ₘ 𝟙 X) ≫ braid Z X) ⊗≫ 𝟙 _ := by
          rw [← h]
      _ = _ := by bicategory
  -- (c) the engine's three steps are the nested jump of `S` under `W₂` then under `W₁`, merged (`mergeTop₂`), and this
  -- is the un-nesting `topInsertUnnest'`, the jump under the bundle `W₁ ⊗ W₂` whiskered by `a_{W₁,W₂,Z}`, and the inserted
  -- unit of `a_{Z₁,Z₂,W₁⊗W₂}` (the S1-based bookkeeping; the statement `nestedJumpTop_eq` of G2's JumpXiCore work).
  have hN : tlComp₁₂ W₁ (jumpUnderTop W₂ S) ≪≫
        whiskerRightIso (jumpUnderStrand W₁ W₂ S) (𝟙 W₁ ⊗ₘ crossTop Z₁ Z₂ W₂) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (srcIns (W₁ ⊗ W₂) S) (mergeTop₂ Z₁ Z₂ W₁ W₂) =
      topInsertUnnest' W₁ W₂ S ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (jumpUnderCell (W₁ ⊗ W₂) S) (assoc W₁ W₂ (Z₁ ⊗ Z₂)) ≪⊗≫
        whiskerLeftIso (lunitInv (W₁ ⊗ W₂) ≫ (S ⊗ₘ 𝟙 (W₁ ⊗ W₂)))
          (whiskerRightIso (assocUnit Z₁ Z₂ (W₁ ⊗ W₂)) (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂))) ≪⊗≫
        Iso.refl _ :=
    -- `nestedJumpTop_eq` (JumpNaturality), its `nestedJumpTop`, `mergedJumpTop` unfolded (definitional).
    nestedJumpTop_eq W₁ W₂ S
  -- assembly: the engine side is the nested jump (Step 3's `rebr` and `hexRVar₁` are `mergeTop₂`, by definition).
  have hR : (hsGenJumpStep1 W₁ W₂ Z₁ Z₂ S ≪≫ hsGenJumpStep2 W₁ W₂ Z₁ Z₂ S ≪≫ hsGenJumpStep3 W₁ W₂ Z₁ Z₂ S).hom =
      (tlComp₁₂ W₁ (jumpUnderTop W₂ S) ≪≫
        whiskerRightIso (jumpUnderStrand W₁ W₂ S) (𝟙 W₁ ⊗ₘ crossTop Z₁ Z₂ W₂) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (srcIns (W₁ ⊗ W₂) S) (mergeTop₂ Z₁ Z₂ W₁ W₂)).hom := by
    simp only [hsGenJumpStep1, hsGenJumpStep2, hsGenJumpStep3, Iso.trans_hom, Category.assoc]
    rfl
  rw [hR, hN, hHand, hb, hsGenJumpDict0, topInsertUnnest_eq]
  simp only [hsGenJumpDict2, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp,
    comp_whiskerRight]
  bicategory


end

end TwoDualizableData

end Cattrace
