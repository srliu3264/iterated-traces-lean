import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.SlotGenericCells

/-!
# SlotUnitForms, part: the composition laws of the carry brick (`SrcCarry`)

A part of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (DAG node `lem_slot_unit_forms`), written for the block squares of
`lem_3_fold_twisting_gamma1_eq_slot` (side A, the `EqStepsA{k}` modules of the γ₁ bridge): the carry brick
`srcBottomPast S E` (a source `S` on the bottom strands passing an event `E`) composed in the passed 1-cell `E`.

* Composition laws of its components: `lunitInvNaturality_comp` (the pseudonaturality of `L•` at `E₁ ⊙ E₂`, from
  `StrongTrans.naturality_comp`), `blockInterchange_comp_right` (the interchange with a composite in the second argument),
  `slotKappa_comp` (the square `κ` at a composite, from `transport_comp_assoc` at the atoms), with the bookkeeping
  `tlComp₂₁_tensorLeftComp_symm`, `tensorIdLeft_symm_trans_tensorLeftComp`, `squarePaste_whiskerRight_left`, the `compNat`
  conjugations `compNat_conj_last`, `compNat_conj_first`, `whiskerRightIso_symm_cancel` and the grid `compNat_squarePaste`
  (= `squarePaste_hcomp_refl`).
* **`srcBottomPast_comp`**: `srcBottomPast S (E₁ ⊙ E₂)` is the pasting of the two carries followed by the merging of the
  two whiskered factors, `tlComp₂₁ z₁ (tensorLeftComp z₂ E₁ E₂)`.
* The bare square identities `srcBottomPast_split` (a splitting `h : E ≅ E₁ ⊙ E₂` of the passed 1-cell commutes with the
  carry, the carried source ending above the deepened `h`) and `srcBottomPast_swap` (a 2-cell `g : E₁ ⊙ E₂ ≅ E₁' ⊙ E₂'`
  between passed composites), from `srcBottomPast_natural_right` and the composition law.
* The lifts through one wrapper `𝟙 X ⊗ −`: `tlComp_lift_split`, `tlComp_lift_swap` (the tensorator sandwich: both sides
  brought to `χ⁻¹ ; ⊗(2-cell of B × B) ; χ`, then `Prod.ext`), with `tlComp₂₂_eq_tlComp₁₂`, `tlComp₁₂_refl_trans_tlComp₂₂`,
  `tlComp₁₂_refl_trans_tlComp₂₂'`, `prodAssocHomSnd`, `prodAssocInvSnd`; the concrete one-wrapper forms
  `tlComp_carry_split`, `tlComp_carry_swap`.
* The generated shapes with the rest of the word: `tlComp_carry_split_rest`, `tlComp_carry_swap_rest`, `swap_rest_of`,
  `yb_rest_of` (square 26, the bare carries in inverse form), `merge_rest_of` (square 23, with `tlComp₂₁_hom_eq`,
  `tlComp₂₁₃_hom_eq`): two `bicategory` coherence steps around the identity.

The section `Braided` is stated under `[BraidedMonoidalBicategory B]` only because `slotKappa_comp` reuses
`transport_comp_assoc` of `SlotRemovalSteps`; its content needs the monoidal structure only.

Pitfalls, for the block squares: bind the lifted identity first (`have H := tlComp_lift_swap X (… (srcBottomPast_swap S g))`)
and then `exact swap_rest_of H _` — the one-shot `exact swap_rest_of (lifts) _` times out in `isDefEq`; an unused implicit
variable in a shape lemma makes `exact` burn the whole heartbeat budget searching for it; `rw` on the deepened brick must name
the deep `Aux` cell (`g1eAD23x8Aux1`), while `exact` tolerates its definitional equality with the shallow one; the generated
carries sit under as many `tlComp₂₂` wrappers as the carried source is strands deep (one for 20–23, 26, 28; three for 30, 32,
34), so lift as many times.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory

section Mono

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The pseudonaturality of `L•` at a composite is the pasting of its two components, through `tensorLeftComp I`. -/
theorem lunitInvNaturality_comp {R R' R'' : B} (E₁ : R ⟶ R') (E₂ : R' ⟶ R'') :
    lunitInvNaturality (E₁ ≫ E₂) =
      squarePaste (lunitInvNaturality E₁) (lunitInvNaturality E₂) ≪≫
        whiskerLeftIso (lunitInv R) (tensorLeftComp (unitObj B) E₁ E₂) := by
  have hc : (lunitInvNaturality (E₁ ≫ E₂)).hom ≫ lunitInv R ◁ ((tensorLeft (unitObj B)).mapComp E₁ E₂).hom =
      (Iso.refl (E₁ ≫ E₂)).hom ▷ lunitInv R'' ≫ (α_ _ _ _).hom ≫ E₁ ◁ (lunitInvNaturality E₂).hom ≫
        (α_ _ _ _).inv ≫ (lunitInvNaturality E₁).hom ▷ (𝟙 (unitObj B) ⊗ₘ E₂) ≫ (α_ _ _ _).hom :=
    (lunitEquiv B).inv.naturality_comp E₁ E₂
  rw [tensorLeft_mapComp_eq] at hc
  simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp, Iso.symm_hom] at hc
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, squarePaste_hom]
  rw [← cancel_mono (lunitInv R ◁ (tensorLeftComp (unitObj B) E₁ E₂).inv)]
  simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]
  exact hc

/-- The interchange of `f` with a composite `g₁ ⊙ g₂` is the pasting of the two interchanges, through `tensorLeftComp`. -/
theorem blockInterchange_comp_right {X X' Y Y' Y'' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y') (g₂ : Y' ⟶ Y'') :
    blockInterchange f (g₁ ≫ g₂) =
      whiskerRightIso (tensorLeftComp X g₁ g₂).symm (f ⊗ₘ 𝟙 Y'') ≪≫
        squarePaste (blockInterchange f g₁) (blockInterchange f g₂) ≪≫
        whiskerLeftIso (f ⊗ₘ 𝟙 Y) (tensorLeftComp X' g₁ g₂) := by
  ext
  simp only [blockInterchange, unitBlockMerge, blockUnitMerge, tensorLeftComp, squarePaste_hom, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  rw [map₂_whiskerRight_eq_assoc,
    mapComp_whiskerRight_assoc_hom_assoc (tensorFun B) (𝟙 X ×ₘ g₁) (𝟙 X ×ₘ g₂) (f ×ₘ 𝟙 Y''), Iso.hom_inv_id_assoc,
    ← whiskerLeft_comp_assoc, ← PrelaxFunctor.map₂_comp, whiskerLeft_map₂_eq_assoc, Iso.hom_inv_id_assoc,
    whiskerLeft_mapComp_assoc_inv_assoc (tensorFun B) (𝟙 X ×ₘ g₁) (f ×ₘ 𝟙 Y') (𝟙 X' ×ₘ g₂), Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, ← PrelaxFunctor.map₂_comp, map₂_whiskerRight_eq_assoc, Iso.hom_inv_id_assoc,
    mapComp_whiskerRight_assoc_hom_assoc (tensorFun B) (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g₁) (𝟙 X' ×ₘ g₂), Iso.hom_inv_id_assoc,
    whiskerLeft_map₂_eq, Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  apply Prod.ext
  all_goals (dsimp; simp)

omit [MonoidalBicategory B] in
/-- Whiskered isos on the two left edges of a pasting come out in front (interchange). -/
theorem squarePaste_whiskerRight_left {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} {a₀ : X ⟶ X'} {b₀ : X' ⟶ X''} (e₁ : a₀ ≅ a) (e₂ : b₀ ≅ b)
    (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste (whiskerRightIso e₁ w' ≪≫ σ) (whiskerRightIso e₂ w'' ≪≫ τ) =
      whiskerRightIso (whiskerRightIso e₁ b₀ ≪≫ whiskerLeftIso a e₂) w'' ≪≫ squarePaste σ τ := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    comp_whiskerRight, whiskerLeft_comp]
  symm
  rw [← comp_whiskerRight_assoc (e₁.hom ▷ b₀) (a ◁ e₂.hom) w'', ← whisker_exchange e₁.hom e₂.hom,
    comp_whiskerRight_assoc, associator_naturality_left_assoc, associator_naturality_middle_assoc,
    ← whisker_exchange_assoc e₁.hom τ.hom, associator_inv_naturality_left_assoc]

/-- (K2) The whiskered tensorator on the right edge of `transport_comp_assoc` at the atoms is `tlComp₂₁⁻¹`. -/
theorem tlComp₂₁_tensorLeftComp_symm (y₁ y₂ : B) {R R' R'' : B} (G₁ : R ⟶ R') (G₂ : R' ⟶ R'') :
    (tlComp₂₁ y₁ (tensorLeftComp y₂ G₁ G₂)).symm =
      (tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 y₁)).symm
          ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 y₂)).symm (Iso.refl (G₁ ≫ G₂))) ≪≫
            (tensorFun B).mapComp (𝟙 y₂ ×ₘ G₁) (𝟙 y₂ ×ₘ G₂))) ≪≫
        (tensorFun B).mapComp (𝟙 y₁ ×ₘ (𝟙 y₂ ⊗ₘ G₁)) (𝟙 y₁ ×ₘ (𝟙 y₂ ⊗ₘ G₂)) := by
  ext
  simp only [tlComp₂₁, tlWhisk, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    ← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  apply Prod.ext
  all_goals (dsimp; simp)

/-- (K1) The tensorator on the left edge of `transport_comp_assoc` at the atoms, through `tensorIdLeft`, is
`tensorLeftComp (y₁ ⊗ y₂)` with the two `tensorIdLeft`s (the unit axiom of `⊗` at `(U_{y₁}, U_{y₂})`). -/
theorem tensorIdLeft_symm_trans_tensorLeftComp (y₁ y₂ : B) {R R' R'' : B} (G₁ : R ⟶ R') (G₂ : R' ⟶ R'') :
    (tensorIdLeft y₁ y₂ (G₁ ≫ G₂)).symm ≪≫
        ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 y₁)).symm (λ_ (𝟙 y₂)).symm) ≪≫
            (tensorFun B).mapComp (𝟙 y₁ ×ₘ 𝟙 y₂) (𝟙 y₁ ×ₘ 𝟙 y₂)) (Iso.refl (G₁ ≫ G₂))) ≪≫
          (tensorFun B).mapComp ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ×ₘ G₁) ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ×ₘ G₂)) =
      (tensorLeftComp (y₁ ⊗ y₂) G₁ G₂).symm ≪≫
        (whiskerRightIso (tensorIdLeft y₁ y₂ G₁).symm (𝟙 (y₁ ⊗ y₂) ⊗ₘ G₂) ≪≫
          whiskerLeftIso ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ G₁) (tensorIdLeft y₁ y₂ G₂).symm) := by
  ext
  simp only [tensorIdLeft, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [map₂_whiskerRight_eq_assoc, Iso.hom_inv_id_assoc, whiskerLeft_map₂_eq, Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  apply Prod.ext
  · dsimp
    have u := (tensorFun B).mapComp_id_right_hom (𝟙 y₁ ×ₘ 𝟙 y₂)
    erw [u]
    rw [← PrelaxFunctor.map₂_comp_assoc]
    have e : ((λ_ (𝟙 y₁)).inv ×ₘ (λ_ (𝟙 y₂)).inv) = (ρ_ (𝟙 y₁ ×ₘ 𝟙 y₂)).inv := by
      rw [unitors_inv_equal, unitors_inv_equal]; rfl
    rw [e, Iso.inv_hom_id, PrelaxFunctor.map₂_id, Category.id_comp, rightUnitor_inv_naturality_assoc,
      unitors_inv_equal]
  · dsimp; simp

/-- `transport_comp_assoc` with the constraints `homComp` replaced by arbitrary isomorphisms `I₁ : u ≅ f ≫ f'`, `I₂`, `I₃`,
in the monoidal setting: `a_{(u,v,w)}` is the pasting of `a_{(f,g,h)}`, `a_{(f',g',h')}` through the tensorators and the
`Iᵢ` (`assocNat_natural` at the `Iᵢ` and `assocNat_comp`). -/
theorem assocNat_comp_conj {X X' X'' Y Y' Y'' Z Z' Z'' : B} {f : X ⟶ X'} {f' : X' ⟶ X''} {g : Y ⟶ Y'} {g' : Y' ⟶ Y''}
    {h : Z ⟶ Z'} {h' : Z' ⟶ Z''} {u : X ⟶ X''} {v : Y ⟶ Y''} {w : Z ⟶ Z''} (I₁ : u ≅ f ≫ f') (I₂ : v ≅ g ≫ g')
    (I₃ : w ≅ h ≫ h') :
    assocNat u v w =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod I₁ I₂) ≪≫
            (tensorFun B).mapComp (f ×ₘ g) (f' ×ₘ g')) I₃) ≪≫
          (tensorFun B).mapComp ((f ⊗ₘ g) ×ₘ h) ((f' ⊗ₘ g') ×ₘ h')) (assoc X'' Y'' Z'') ≪≫
        squarePaste (assocNat f g h) (assocNat f' g' h') ≪≫
        whiskerLeftIso (assoc X Y Z) ((tensorFun B).map₂Iso (Iso.prod I₁ ((tensorFun B).map₂Iso (Iso.prod I₂ I₃) ≪≫
            (tensorFun B).mapComp (g ×ₘ h) (g' ×ₘ h'))) ≪≫
          (tensorFun B).mapComp (f ×ₘ (g ⊗ₘ h)) (f' ×ₘ (g' ⊗ₘ h'))).symm := by
  have hn := assocNat_natural I₁.hom I₂.hom I₃.hom
  rw [BraidedMonoidalBicategory.assocNat_comp] at hn
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at hn
  rw [← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom, ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom,
    ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom, ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom] at hn
  rw [BraidedMonoidalBicategory.map₂Iso_prod_trans_left, BraidedMonoidalBicategory.map₂Iso_prod_trans_right]
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [← cancel_mono (assoc _ _ _ ◁ ((tensorFun B).map₂Iso (Iso.prod I₁
    ((tensorFun B).map₂Iso (Iso.prod I₂ I₃)))).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  simp only [Iso.trans_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc] at hn
  exact hn.symm

/-- The square `κ` at a composite is the pasting of its two components (`assocNat_comp_conj` at the unit constraints
`(λ_ (𝟙 y₁))⁻¹`, `(λ_ (𝟙 y₂))⁻¹`, i.e. `transport_comp_assoc` at the atoms, in the monoidal setting). -/
theorem slotKappa_comp (y₁ y₂ : B) {R R' R'' : B} (G₁ : R ⟶ R') (G₂ : R' ⟶ R'') :
    slotKappa y₁ y₂ (G₁ ≫ G₂) =
      whiskerRightIso (tensorLeftComp (y₁ ⊗ y₂) G₁ G₂).symm (assoc y₁ y₂ R'') ≪≫
        squarePaste (slotKappa y₁ y₂ G₁) (slotKappa y₁ y₂ G₂) ≪≫
        whiskerLeftIso (assoc y₁ y₂ R) (tlComp₂₁ y₁ (tensorLeftComp y₂ G₁ G₂)) := by
  have h := assocNat_comp_conj (λ_ (𝟙 y₁)).symm (λ_ (𝟙 y₂)).symm (Iso.refl (G₁ ≫ G₂))
  rw [← tlComp₂₁_tensorLeftComp_symm, Iso.symm_symm_eq] at h
  have k := congrArg Iso.hom (tensorIdLeft_symm_trans_tensorLeftComp y₁ y₂ G₁ G₂)
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at k
  unfold slotKappa
  rw [h, squarePaste_whiskerRight_left]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, k]

end Mono

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

open BraidedMonoidalBicategory

omit [BraidedMonoidalBicategory B] in
/-- `e ▷ s ; e⁻¹ ▷ s` cancels in front of an iso. -/
theorem whiskerRightIso_symm_cancel {X Y Z : B} {x x' : X ⟶ Y} (e : x ≅ x') (s : Y ⟶ Z) {m : X ⟶ Z} (n : x ≫ s ≅ m) :
    whiskerRightIso e s ≪≫ (whiskerRightIso e.symm s ≪≫ n) = n := by
  ext; simp

omit [BraidedMonoidalBicategory B] in
/-- An iso on the last edge of `compNat` comes out, whiskered by the composite of the lower edges. -/
theorem compNat_conj_last {P Q R S T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y y' : U ⟶ S} (n : x ≫ s₁ ≅ t₁ ≫ y₁) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) (e : y ≅ y') :
    compNat n (m ≪≫ whiskerLeftIso t₂ e) = compNat n m ≪≫ whiskerLeftIso (t₁ ≫ t₂) e := by
  ext
  simp only [compNat_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right]

omit [BraidedMonoidalBicategory B] in
/-- An iso on the first edge of `compNat` comes out in front, whiskered by the composite of the upper edges. -/
theorem compNat_conj_first {P Q R S T U : B} {x x' : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (e : x' ≅ x) (n : x ≫ s₁ ≅ t₁ ≫ y₁) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    compNat (whiskerRightIso e s₁ ≪≫ n) m = whiskerRightIso e (s₁ ≫ s₂) ≪≫ compNat n m := by
  ext
  simp only [compNat_hom, Iso.trans_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc,
    associator_inv_naturality_left_assoc]

omit [BraidedMonoidalBicategory B] in
/-- The 2×2 grid: pasting vertically then horizontally is pasting horizontally then vertically. -/
theorem compNat_squarePaste {X X' X'' Y Y' Y'' Z Z' Z'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {a'' : Z ⟶ Z'} {b'' : Z' ⟶ Z''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} {v : Y ⟶ Z} {v' : Y' ⟶ Z'}
    {v'' : Y'' ⟶ Z''} (σ₁ : a ≫ w' ≅ w ≫ a') (τ₁ : b ≫ w'' ≅ w' ≫ b') (σ₂ : a' ≫ v' ≅ v ≫ a'')
    (τ₂ : b' ≫ v'' ≅ v' ≫ b'') :
    compNat (squarePaste σ₁ τ₁) (squarePaste σ₂ τ₂) = squarePaste (compNat σ₁ σ₂) (compNat τ₁ τ₂) :=
  squarePaste_hcomp_refl σ₁ τ₁ σ₂ τ₂

/-- **The composition law of the carry brick**. -/
theorem srcBottomPast_comp {R R' R'' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E₁ : R ⟶ R') (E₂ : R' ⟶ R'') :
    srcBottomPast S (E₁ ≫ E₂) =
      squarePaste (srcBottomPast S E₁) (srcBottomPast S E₂) ≪≫
        whiskerLeftIso (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R) (tlComp₂₁ z₁ (tensorLeftComp z₂ E₁ E₂)) := by
  rw [srcBottomPast_eq_compNat, srcBottomPast_eq_compNat, srcBottomPast_eq_compNat, lunitInvNaturality_comp,
    blockInterchange_comp_right, slotKappa_comp, compNat_conj_middle,
    ← Iso.trans_assoc (whiskerRightIso (tensorLeftComp (unitObj B) E₁ E₂).symm (S ⊗ₘ 𝟙 R'')),
    compNat_conj_middle, whiskerRightIso_symm_cancel, compNat_conj_last, compNat_conj_first,
    Iso.trans_assoc (whiskerRightIso (tensorLeftComp (unitObj B) E₁ E₂).symm _),
    whiskerRightIso_symm_cancel, compNat_conj_last, compNat_squarePaste, compNat_squarePaste]

/-- The carry past `E` and the carries past the two factors of `E ≅ E₁ ⊙ E₂`: the splitting `h` of the passed 1-cell
commutes with the carry, the carried source ending above the two factors merged by `tlComp₁₂` (naturality of
`srcBottomPast` in `E` and its composition law). -/
theorem srcBottomPast_split {R R' R'' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {E : R ⟶ R''} {E₁ : R ⟶ R'}
    {E₂ : R' ⟶ R''} (h : E ≅ E₁ ≫ E₂) :
    h.hom ▷ (lunitInv R'' ≫ (S ⊗ₘ 𝟙 R'') ≫ assoc z₁ z₂ R'') ≫
        (squarePaste (srcBottomPast S E₁) (srcBottomPast S E₂)).hom =
      (srcBottomPast S E).hom ≫
        (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R) ◁ (tlComp₁₂ z₁ (tlComp₁₂ z₂ h)).hom := by
  have n := srcBottomPast_natural_right S h.hom
  rw [srcBottomPast_comp] at n
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc] at n
  rw [← whiskerLeftIso_hom, ← Category.assoc, ← Iso.eq_comp_inv] at n
  rw [n, Category.assoc, whiskerLeftIso_inv, ← Bicategory.whiskerLeft_comp]
  congr 2
  show (tlWhisk z₁ (tlWhisk z₂ h) ≪≫ (tlComp₂₁ z₁ (tensorLeftComp z₂ E₁ E₂)).symm).hom =
    (tlComp₁₂ z₁ (tlComp₁₂ z₂ h)).hom
  congr 1
  simp only [tlComp₁₂, tlComp₂₁, tlWhisk_trans, tlWhisk_symm, Iso.trans_symm, Iso.trans_assoc]

omit [BraidedMonoidalBicategory B] in
/-- The second component of the product bicategory's associator (by definition). -/
theorem prodAssocHomSnd {C : Type u} [Bicategory.{w, v} C] {a b c d : B × C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).hom.2 = (α_ f.2 g.2 h.2).hom := rfl

omit [BraidedMonoidalBicategory B] in
theorem prodAssocInvSnd {C : Type u} [Bicategory.{w, v} C] {a b c d : B × C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).inv.2 = (α_ f.2 g.2 h.2).inv := rfl

/-- The pattern of the 1 ↦ 2 block squares (rest-free core): the slot brick `tlComp₁₂ X h` followed by the two carries
`tlComp₂₂ X (srcBottomPast S E₂)`, `tlComp₂₂ X (srcBottomPast S E₁)` equals the carry `tlComp₂₂ X (srcBottomPast S E)`
followed by the brick one level deeper. -/
theorem tlComp_carry_split (X : B) {R R' R'' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {E : R ⟶ R''} {E₁ : R ⟶ R'}
    {E₂ : R' ⟶ R''} (h : E ≅ E₁ ≫ E₂) :
    (tlComp₁₂ X h).hom ▷ (𝟙 X ⊗ₘ (lunitInv R'' ≫ (S ⊗ₘ 𝟙 R'') ≫ assoc z₁ z₂ R'')) ≫
        (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ E₁) ◁ (tlComp₂₂ X (srcBottomPast S E₂)).hom ≫ (α_ _ _ _).inv ≫
        (tlComp₂₂ X (srcBottomPast S E₁)).hom ▷ (𝟙 X ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂))) ≫ (α_ _ _ _).hom =
      (tlComp₂₂ X (srcBottomPast S E)).hom ≫
        (𝟙 X ⊗ₘ (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R)) ◁ (tlComp₁₂ X (tlComp₁₂ z₁ (tlComp₁₂ z₂ h))).hom := by
  simp only [tlComp₁₂, tlComp₂₂, tlWhisk, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [map₂_whiskerRight_eq_assoc, map₂_whiskerRight_eq_assoc, Iso.hom_inv_id_assoc,
    mapComp_whiskerRight_assoc_hom_assoc (tensorFun B) (𝟙 X ×ₘ E₁) (𝟙 X ×ₘ E₂)
      (𝟙 X ×ₘ (lunitInv R'' ≫ (S ⊗ₘ 𝟙 R'') ≫ assoc z₁ z₂ R'')), Iso.hom_inv_id_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp,
    whiskerLeft_map₂_eq_assoc, Iso.hom_inv_id_assoc,
    whiskerLeft_mapComp_assoc_inv_assoc (tensorFun B) (𝟙 X ×ₘ E₁)
      (𝟙 X ×ₘ (lunitInv R' ≫ (S ⊗ₘ 𝟙 R') ≫ assoc z₁ z₂ R')) (𝟙 X ×ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂))), Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp,
    map₂_whiskerRight_eq_assoc, Iso.hom_inv_id_assoc]
  rw [← cancel_mono ((𝟙 X ⊗ₘ (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R)) ◁
    ((tensorFun B).mapComp (𝟙 X ×ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₁))) (𝟙 X ×ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂)))).inv)]
  simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]
  rw [mapComp_whiskerRight_assoc_hom (tensorFun B) (𝟙 X ×ₘ (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R))
      (𝟙 X ×ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₁))) (𝟙 X ×ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂))), Iso.hom_inv_id_assoc,
    whiskerLeft_map₂_eq_assoc, Iso.hom_inv_id_assoc, whiskerLeft_map₂_eq, Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  apply Prod.ext
  · dsimp; simp
  · have u := srcBottomPast_split S h
    simp only [squarePaste_hom, tlComp₁₂, tlWhisk, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
      Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
      Iso.refl_inv, Category.assoc, ← PrelaxFunctor.map₂_comp_assoc] at u
    dsimp at u
    simp only [Category.id_comp, Category.comp_id, Category.assoc] at u
    dsimp
    simp only [prodAssocHomSnd, prodAssocInvSnd, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id,
      Category.assoc]
    exact u

/-- `tlComp_carry_split` whiskered by the rest of the word, in the shape the generated block squares take after
`simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, ← whiskerLeft_comp]`. -/
theorem tlComp_carry_split_rest (X : B) {R R' R'' z₁ z₂ T : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {E : R ⟶ R''}
    {E₁ : R ⟶ R'} {E₂ : R' ⟶ R''} (h : E ≅ E₁ ≫ E₂) (rest : X ⊗ (z₁ ⊗ (z₂ ⊗ R'')) ⟶ T) :
    (tlComp₁₂ X h).hom ▷ ((𝟙 X ⊗ₘ (lunitInv R'' ≫ (S ⊗ₘ 𝟙 R'') ≫ assoc z₁ z₂ R'')) ≫ rest) ≫
        (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ E₁) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ X (srcBottomPast S E₂)).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫
        (tlComp₂₂ X (srcBottomPast S E₁)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂))) ≫ rest) ≫ (α_ _ _ _).hom =
      (α_ _ _ _).inv ≫ (tlComp₂₂ X (srcBottomPast S E)).hom ▷ rest ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R)) ◁
          ((tlComp₁₂ X (tlComp₁₂ z₁ (tlComp₁₂ z₂ h))).hom ▷ rest ≫ (α_ _ _ _).hom) := by
  have k := tlComp_carry_split X S h
  refine Eq.trans (b := (α_ _ _ _).inv ≫
      ((tlComp₁₂ X h).hom ▷ (𝟙 X ⊗ₘ (lunitInv R'' ≫ (S ⊗ₘ 𝟙 R'') ≫ assoc z₁ z₂ R'')) ≫
        (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ E₁) ◁ (tlComp₂₂ X (srcBottomPast S E₂)).hom ≫ (α_ _ _ _).inv ≫
        (tlComp₂₂ X (srcBottomPast S E₁)).hom ▷ (𝟙 X ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂))) ≫ (α_ _ _ _).hom) ▷ rest ≫
      (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R)) ◁ (α_ _ _ _).hom) ?_ ?_
  · bicategory
  · rw [k]
    bicategory

/-- (T1) A 2 ↦ 2 brick is a 1 ↦ 2 brick after the trivial 2 ↦ 1 merge. -/
theorem tlComp₂₂_eq_tlComp₁₂ (X : B) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    (g : a ≫ b ≅ a' ≫ b') :
    (tlComp₂₂ X g).hom = (tlComp₁₂ X (Iso.refl (a ≫ b))).inv ≫ (tlComp₁₂ X g).hom := by
  simp only [tlComp₂₂, tlComp₁₂, tlWhisk_refl, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    Iso.refl_inv, Iso.symm_symm_eq, Category.id_comp, Category.assoc]

/-- (T2) The deepened bricks: the trivial deepened merge followed by the deepened 2 ↦ 2 brick is the deepened 1 ↦ 2 brick. -/
theorem tlComp₁₂_refl_trans_tlComp₂₂ (X z₁ z₂ : B) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    (g : a ≫ b ≅ a' ≫ b') :
    (tlComp₁₂ X (tlComp₁₂ z₁ (tlComp₁₂ z₂ (Iso.refl (a ≫ b))))).hom ≫
        (tlComp₂₂ X (tlComp₂₂ z₁ (tlComp₂₂ z₂ g))).hom =
      (tlComp₁₂ X (tlComp₁₂ z₁ (tlComp₁₂ z₂ g))).hom := by
  simp only [tlComp₂₂, tlComp₁₂, tlWhisk_refl, tlWhisk_trans, tlWhisk_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, Iso.refl_trans, Iso.trans_refl, Category.id_comp, Category.comp_id,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

/-- The pattern of the 2 ↦ 2 block squares (rest-free core): the slot brick `tlComp₂₂ X g`, `g : E₁ ⊙ E₂ ≅ E₁' ⊙ E₂'`,
followed by the two carries past `E₂'`, `E₁'` equals the two carries past `E₂`, `E₁` followed by the brick deepened. -/
theorem tlComp_carry_swap (X : B) {R R' R'' R₁ z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {E₁ : R ⟶ R'} {E₂ : R' ⟶ R''}
    {E₁' : R ⟶ R₁} {E₂' : R₁ ⟶ R''} (g : E₁ ≫ E₂ ≅ E₁' ≫ E₂') :
    (tlComp₂₂ X g).hom ▷ (𝟙 X ⊗ₘ (lunitInv R'' ≫ (S ⊗ₘ 𝟙 R'') ≫ assoc z₁ z₂ R'')) ≫
        (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ E₁') ◁ (tlComp₂₂ X (srcBottomPast S E₂')).hom ≫ (α_ _ _ _).inv ≫
        (tlComp₂₂ X (srcBottomPast S E₁')).hom ▷ (𝟙 X ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂'))) ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ E₁) ◁ (tlComp₂₂ X (srcBottomPast S E₂)).hom ≫ (α_ _ _ _).inv ≫
        (tlComp₂₂ X (srcBottomPast S E₁)).hom ▷ (𝟙 X ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂))) ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R)) ◁ (tlComp₂₂ X (tlComp₂₂ z₁ (tlComp₂₂ z₂ g))).hom := by
  have k₁ := tlComp_carry_split X S g
  have k₀ := tlComp_carry_split X S (Iso.refl (E₁ ≫ E₂))
  rw [← cancel_epi ((tlComp₁₂ X (Iso.refl (E₁ ≫ E₂))).hom ▷ (𝟙 X ⊗ₘ (lunitInv R'' ≫ (S ⊗ₘ 𝟙 R'') ≫ assoc z₁ z₂ R''))),
    tlComp₂₂_eq_tlComp₁₂, comp_whiskerRight]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc]
  rw [k₁, reassoc_of% k₀, ← Bicategory.whiskerLeft_comp, tlComp₁₂_refl_trans_tlComp₂₂]

/-- `tlComp_carry_swap` whiskered by the rest of the word, in the generated shape of the 2 ↦ 2 block squares. -/
theorem tlComp_carry_swap_rest (X : B) {R R' R'' R₁ z₁ z₂ T : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {E₁ : R ⟶ R'}
    {E₂ : R' ⟶ R''} {E₁' : R ⟶ R₁} {E₂' : R₁ ⟶ R''} (g : E₁ ≫ E₂ ≅ E₁' ≫ E₂')
    (rest : X ⊗ (z₁ ⊗ (z₂ ⊗ R'')) ⟶ T) :
    (α_ _ _ _).inv ≫
        (tlComp₂₂ X g).hom ▷ ((𝟙 X ⊗ₘ (lunitInv R'' ≫ (S ⊗ₘ 𝟙 R'') ≫ assoc z₁ z₂ R'')) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ E₁') ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ X (srcBottomPast S E₂')).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫
        (tlComp₂₂ X (srcBottomPast S E₁')).hom ▷ ((𝟙 X ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂'))) ≫ rest) ≫ (α_ _ _ _).hom =
      (𝟙 X ⊗ₘ E₁) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ X (srcBottomPast S E₂)).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫
        (tlComp₂₂ X (srcBottomPast S E₁)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R)) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ X (tlComp₂₂ z₁ (tlComp₂₂ z₂ g))).hom ▷ rest ≫ (α_ _ _ _).hom) := by
  have k := tlComp_carry_swap X S g
  refine Eq.trans (b := (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
      ((tlComp₂₂ X g).hom ▷ (𝟙 X ⊗ₘ (lunitInv R'' ≫ (S ⊗ₘ 𝟙 R'') ≫ assoc z₁ z₂ R'')) ≫
        (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ E₁') ◁ (tlComp₂₂ X (srcBottomPast S E₂')).hom ≫ (α_ _ _ _).inv ≫
        (tlComp₂₂ X (srcBottomPast S E₁')).hom ▷ (𝟙 X ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂'))) ≫ (α_ _ _ _).hom) ▷ rest ≫
      (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R)) ◁ (α_ _ _ _).hom) ?_ ?_
  · bicategory
  · rw [k]
    bicategory

/-- **Lifting the split identity through one wrapper** `𝟙 X ⊗ −`: if the brick `h`, the carry `c` past `E`, the carries
`c₁`, `c₂` past the factors and the deepened brick `dd` satisfy the split identity, so do their images under `tlComp`. -/
theorem tlComp_lift_split (X : B) {R R' R'' P Q Q' : B} {E : R ⟶ R''} {E₁ : R ⟶ R'} {E₂ : R' ⟶ R''}
    {s'' : R'' ⟶ Q} {s' : R' ⟶ Q'} {s : R ⟶ P} {a : P ⟶ Q} {a₁ : P ⟶ Q'} {a₂ : Q' ⟶ Q}
    {h : E ≅ E₁ ≫ E₂} {c : E ≫ s'' ≅ s ≫ a} {c₂ : E₂ ≫ s'' ≅ s' ≫ a₂} {c₁ : E₁ ≫ s' ≅ s ≫ a₁} {dd : a ≅ a₁ ≫ a₂}
    (H : h.hom ▷ s'' ≫ (squarePaste c₁ c₂).hom = c.hom ≫ s ◁ dd.hom) :
    (tlComp₁₂ X h).hom ▷ (𝟙 X ⊗ₘ s'') ≫ (squarePaste (tlComp₂₂ X c₁) (tlComp₂₂ X c₂)).hom =
      (tlComp₂₂ X c).hom ≫ (𝟙 X ⊗ₘ s) ◁ (tlComp₁₂ X dd).hom := by
  simp only [squarePaste_hom, tlComp₁₂, tlComp₂₂, tlWhisk, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [map₂_whiskerRight_eq_assoc, map₂_whiskerRight_eq_assoc, Iso.hom_inv_id_assoc,
    mapComp_whiskerRight_assoc_hom_assoc (tensorFun B) (𝟙 X ×ₘ E₁) (𝟙 X ×ₘ E₂) (𝟙 X ×ₘ s''), Iso.hom_inv_id_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp,
    whiskerLeft_map₂_eq_assoc, Iso.hom_inv_id_assoc,
    whiskerLeft_mapComp_assoc_inv_assoc (tensorFun B) (𝟙 X ×ₘ E₁) (𝟙 X ×ₘ s') (𝟙 X ×ₘ a₂), Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp,
    map₂_whiskerRight_eq_assoc, Iso.hom_inv_id_assoc]
  rw [← cancel_mono ((𝟙 X ⊗ₘ s) ◁ ((tensorFun B).mapComp (𝟙 X ×ₘ a₁) (𝟙 X ×ₘ a₂)).inv)]
  simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]
  rw [mapComp_whiskerRight_assoc_hom (tensorFun B) (𝟙 X ×ₘ s) (𝟙 X ×ₘ a₁) (𝟙 X ×ₘ a₂), Iso.hom_inv_id_assoc,
    whiskerLeft_map₂_eq_assoc, Iso.hom_inv_id_assoc, whiskerLeft_map₂_eq, Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  apply Prod.ext
  · dsimp; simp
  · simp only [squarePaste_hom, Category.assoc] at H
    dsimp
    simp only [prodAssocHomSnd, prodAssocInvSnd, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id,
      Category.assoc]
    exact H

/-- (T2') One level: the trivial merge followed by the 2 ↦ 2 brick is the 1 ↦ 2 brick. -/
theorem tlComp₁₂_refl_trans_tlComp₂₂' (X : B) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    (g : a ≫ b ≅ a' ≫ b') :
    (tlComp₁₂ X (Iso.refl (a ≫ b))).hom ≫ (tlComp₂₂ X g).hom = (tlComp₁₂ X g).hom := by
  simp only [tlComp₂₂, tlComp₁₂, tlWhisk_refl, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Category.id_comp,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- **Lifting the swap identity through one wrapper.** -/
theorem tlComp_lift_swap (X : B) {R R' R'' R₁ P Q Q' Q₁ : B} {E₁ : R ⟶ R'} {E₂ : R' ⟶ R''} {E₁' : R ⟶ R₁}
    {E₂' : R₁ ⟶ R''} {s'' : R'' ⟶ Q} {s' : R' ⟶ Q'} {s₁ : R₁ ⟶ Q₁} {s : R ⟶ P} {a₁ : P ⟶ Q'} {a₂ : Q' ⟶ Q}
    {a₁' : P ⟶ Q₁} {a₂' : Q₁ ⟶ Q} {g : E₁ ≫ E₂ ≅ E₁' ≫ E₂'} {c₂' : E₂' ≫ s'' ≅ s₁ ≫ a₂'} {c₁' : E₁' ≫ s₁ ≅ s ≫ a₁'}
    {c₂ : E₂ ≫ s'' ≅ s' ≫ a₂} {c₁ : E₁ ≫ s' ≅ s ≫ a₁} {dd : a₁ ≫ a₂ ≅ a₁' ≫ a₂'}
    (H : g.hom ▷ s'' ≫ (squarePaste c₁' c₂').hom = (squarePaste c₁ c₂).hom ≫ s ◁ dd.hom) :
    (tlComp₂₂ X g).hom ▷ (𝟙 X ⊗ₘ s'') ≫ (squarePaste (tlComp₂₂ X c₁') (tlComp₂₂ X c₂')).hom =
      (squarePaste (tlComp₂₂ X c₁) (tlComp₂₂ X c₂)).hom ≫ (𝟙 X ⊗ₘ s) ◁ (tlComp₂₂ X dd).hom := by
  have k₁ := tlComp_lift_split X (c := squarePaste c₁ c₂) H
  have k₀ := tlComp_lift_split X (h := Iso.refl (E₁ ≫ E₂)) (c := squarePaste c₁ c₂) (c₂ := c₂) (c₁ := c₁)
    (dd := Iso.refl (a₁ ≫ a₂)) (by simp)
  rw [← cancel_epi ((tlComp₁₂ X (Iso.refl (E₁ ≫ E₂))).hom ▷ (𝟙 X ⊗ₘ s'')), tlComp₂₂_eq_tlComp₁₂, comp_whiskerRight]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc]
  rw [k₁, reassoc_of% k₀, ← Bicategory.whiskerLeft_comp, tlComp₁₂_refl_trans_tlComp₂₂']

/-- (U2) The bare swap identity of the carry brick: a 2-cell `g : E₁ ⊙ E₂ ≅ E₁' ⊙ E₂'` between the passed composites
commutes with the carries, the carried source ending above the deepened `g` (naturality and composition law of
`srcBottomPast`). -/
theorem srcBottomPast_swap {R R' R'' R₁ z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {E₁ : R ⟶ R'} {E₂ : R' ⟶ R''}
    {E₁' : R ⟶ R₁} {E₂' : R₁ ⟶ R''} (g : E₁ ≫ E₂ ≅ E₁' ≫ E₂') :
    g.hom ▷ (lunitInv R'' ≫ (S ⊗ₘ 𝟙 R'') ≫ assoc z₁ z₂ R'') ≫
        (squarePaste (srcBottomPast S E₁') (srcBottomPast S E₂')).hom =
      (squarePaste (srcBottomPast S E₁) (srcBottomPast S E₂)).hom ≫
        (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R) ◁ (tlComp₂₂ z₁ (tlComp₂₂ z₂ g)).hom := by
  have n := srcBottomPast_natural_right S g.hom
  rw [srcBottomPast_comp, srcBottomPast_comp] at n
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc] at n
  rw [← whiskerLeftIso_hom, ← Category.assoc, ← Iso.eq_comp_inv] at n
  rw [n, Category.assoc, Category.assoc, whiskerLeftIso_inv, ← Bicategory.whiskerLeft_comp,
    ← Bicategory.whiskerLeft_comp]
  congr 2
  show (tlComp₂₁ z₁ (tensorLeftComp z₂ E₁ E₂) ≪≫ tlWhisk z₁ (tlWhisk z₂ g) ≪≫
      (tlComp₂₁ z₁ (tensorLeftComp z₂ E₁' E₂')).symm).hom = (tlComp₂₂ z₁ (tlComp₂₂ z₂ g)).hom
  congr 1
  simp only [tlComp₂₂, tlComp₂₁, tlWhisk_trans, tlWhisk_symm, Iso.trans_symm, Iso.trans_assoc]

/-- The swap identity for abstract cells, whiskered by the rest of the word, in the generated shape of the 2 ↦ 2 block
squares (`simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, ← whiskerLeft_comp]`). -/
theorem swap_rest_of {X R' R'' R₁ P Q Q' Q₁ T : B} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁} {F₂' : R₁ ⟶ R''}
    {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁} {A₂' : Q₁ ⟶ Q}
    {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'} {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂}
    {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (rest : Q ⟶ T) :
    (α_ _ _ _).inv ≫ G.hom ▷ (S'' ≫ rest) ≫ (α_ _ _ _).hom ≫
        F₁' ◁ ((α_ _ _ _).inv ≫ C₂'.hom ▷ rest ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        C₁'.hom ▷ (A₂' ≫ rest) ≫ (α_ _ _ _).hom =
      F₁ ◁ ((α_ _ _ _).inv ≫ C₂.hom ▷ rest ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ C₁.hom ▷ (A₂ ≫ rest) ≫
        (α_ _ _ _).hom ≫ S ◁ ((α_ _ _ _).inv ≫ DD.hom ▷ rest ≫ (α_ _ _ _).hom) := by
  simp only [squarePaste_hom, Category.assoc] at H
  refine Eq.trans (b := (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
      (G.hom ▷ S'' ≫ (α_ _ _ _).hom ≫ F₁' ◁ C₂'.hom ≫ (α_ _ _ _).inv ≫ C₁'.hom ▷ A₂' ≫ (α_ _ _ _).hom) ▷ rest ≫
      (α_ _ _ _).hom ≫ S ◁ (α_ _ _ _).hom) ?_ ?_
  · bicategory
  · rw [H]
    bicategory

/-- The Yang–Baxter shape (square 26): the two bare carries in inverse form, then the 2 ↦ 2 cell `G`, equals `DD` under
the source, then the two inverse carries past the swapped factors — from the swap identity. -/
theorem yb_rest_of {X R' R'' R₁ P Q Q' Q₁ T : B} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁} {F₂' : R₁ ⟶ R''}
    {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁} {A₂' : Q₁ ⟶ Q}
    {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'} {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂}
    {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (rest : Q ⟶ T) :
    (α_ _ _ _).inv ≫ C₁.inv ▷ (A₂ ≫ rest) ≫ (α_ _ _ _).hom ≫
        F₁ ◁ ((α_ _ _ _).inv ≫ C₂.inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ G.hom ▷ (S'' ≫ rest) ≫ (α_ _ _ _).hom =
      S ◁ ((α_ _ _ _).inv ≫ DD.hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ C₁'.inv ▷ (A₂' ≫ rest) ≫ (α_ _ _ _).hom ≫
        F₁' ◁ ((α_ _ _ _).inv ≫ C₂'.inv ▷ rest ≫ (α_ _ _ _).hom) := by
  have H' : (squarePaste C₁ C₂).inv ≫ G.hom ▷ S'' = S ◁ DD.hom ≫ (squarePaste C₁' C₂').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact H
  simp only [squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc] at H'
  refine Eq.trans (b := S ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
      ((α_ _ _ _).inv ≫ C₁.inv ▷ A₂ ≫ (α_ _ _ _).hom ≫ F₁ ◁ C₂.inv ≫ (α_ _ _ _).inv ≫ G.hom ▷ S'') ▷ rest ≫
      (α_ _ _ _).hom ≫ (α_ _ _ _).hom) ?_ ?_
  · bicategory
  · rw [H']
    bicategory

/-- (T3) The 2 ↦ 1 brick is the inverse of the 1 ↦ 2 brick of the inverse cell. -/
theorem tlComp₂₁_hom_eq (X : B) {Y Z W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {c : Y ⟶ W} (k : a ≫ b ≅ c) :
    (tlComp₂₁ X k).hom = (tlComp₁₂ X k.symm).inv := by
  simp only [tlComp₂₁, tlComp₁₂, tlWhisk_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Iso.symm_symm_eq]

theorem tlComp₂₁₃_hom_eq (X z₁ z₂ : B) {Y Z W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {c : Y ⟶ W} (k : a ≫ b ≅ c) :
    (tlComp₂₁ X (tlComp₂₁ z₁ (tlComp₂₁ z₂ k))).hom = (tlComp₁₂ X (tlComp₁₂ z₁ (tlComp₁₂ z₂ k.symm))).inv := by
  simp only [tlComp₂₁, tlComp₁₂, tlWhisk_symm, tlWhisk_trans, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv,
    Iso.symm_hom, Iso.symm_symm_eq, Iso.trans_symm, Category.assoc]

/-- The merge shape (square 23): the 2 ↦ 1 brick `G.inv` then the carry past the merged factor equals the two carries
then the deepened merge — from the split identity. -/
theorem merge_rest_of {X R' R'' P Q Q' T : B} {F : X ⟶ R''} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'}
    {S : X ⟶ P} {A : P ⟶ Q} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {G : F ≅ F₁ ≫ F₂} {C : F ≫ S'' ≅ S ≫ A} {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂}
    {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A ≅ A₁ ≫ A₂}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁ C₂).hom = C.hom ≫ S ◁ DD.hom) (rest : Q ⟶ T) :
    (α_ _ _ _).inv ≫ G.inv ▷ (S'' ≫ rest) ≫ (α_ _ _ _).inv ≫ C.hom ▷ rest ≫ (α_ _ _ _).hom =
      F₁ ◁ ((α_ _ _ _).inv ≫ C₂.hom ▷ rest ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ C₁.hom ▷ (A₂ ≫ rest) ≫
        (α_ _ _ _).hom ≫ S ◁ ((α_ _ _ _).inv ≫ DD.inv ▷ rest) := by
  have H' : G.inv ▷ S'' ≫ C.hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.inv := by
    rw [← cancel_epi (G.hom ▷ S''), ← Category.assoc, hom_inv_whiskerRight, Category.id_comp, ← Category.assoc, H,
      Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id, Bicategory.whiskerLeft_id, Category.comp_id]
  simp only [squarePaste_hom, Category.assoc] at H'
  refine Eq.trans (b := (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (G.inv ▷ S'' ≫ C.hom) ▷ rest ≫ (α_ _ _ _).hom) ?_ ?_
  · bicategory
  · rw [H']
    bicategory

end Braided

end Cattrace
