import Cattrace.Bicategory.Monoidal.SlotUnitForms.NestCarry

/-! # The un-nesting tower with a passenger, and the slot square's naturality

Generic tools for the regroup ends of the `gamma1Slot_eq` blocks: `slotKappa` is natural in its letter; the un-nesting
step `unnestStep` of a right insertion carrying a passenger 1-cell (`withPassenger`) and its behaviour under a change of
the inner word; `tlComp₂₂` of `compNat (srcBottomPastR S g) m`; small whisker-exchange tools for `Iso`s. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

open BraidedMonoidalBicategory

/-- The slot square is natural in its letter: `slotKappa X Y G` is `slotKappa X Y G'` conjugated by the whiskerings of
`μ : G ≅ G'`. -/
theorem slotKappa_conj (X Y : B) {R R' : B} {G G' : R ⟶ R'} (μ : G ≅ G') :
    slotKappa X Y G = whiskerRightIso (tlWhisk (X ⊗ Y) μ) (assoc X Y R') ≪≫ slotKappa X Y G' ≪≫
      whiskerLeftIso (assoc X Y R) (tlWhisk X (tlWhisk Y μ)).symm := by
  have h : IsModif (slotKappa X Y G).symm (slotKappa X Y G').symm (tlWhisk X (tlWhisk Y μ)).hom
      (tlWhisk (X ⊗ Y) μ).hom := slotKappa_symm_isModif X Y μ.hom
  have e := IsModif.conj_eq' h
  rw [← Iso.symm_symm_eq (slotKappa X Y G'), ← e]
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, 
    hom_inv_whiskerRight_assoc, Category.comp_id,
    whiskerLeft_hom_inv]

omit [SyllepticMonoidalBicategory B] in
/-- A right whiskering by a composite, followed by the inverse associator, is the inverse associator followed by the
iterated right whiskering. -/
theorem whiskerRightIso_comp_assoc_symm {a b c d : B} {f f' : a ⟶ b} (φ : f ≅ f') (g : b ⟶ c) (h : c ⟶ d) {k : a ⟶ d}
    (κ : (f' ≫ g) ≫ h ≅ k) :
    whiskerRightIso φ (g ≫ h) ≪≫ (α_ f' g h).symm ≪≫ κ =
      (α_ f g h).symm ≪≫ whiskerRightIso (whiskerRightIso φ g) h ≪≫ κ := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [associator_inv_naturality_left_assoc]

/-- A letter `p` after the un-nested letter `G` travels through the un-nesting `h` as a passenger. -/
def withPassenger {Y₀ Y Y' Y'' V₁ V₂ : B} {S : unitObj B ⟶ V₁ ⊗ V₂} {G : Y ⟶ Y'} {L : (Y₀ ⊗ Y) ⊗ (V₁ ⊗ V₂) ⟶ Y₀ ⊗ Y'}
    (h : 𝟙 Y₀ ⊗ₘ G ≅ runitInv (Y₀ ⊗ Y) ≫ ((𝟙 (Y₀ ⊗ Y) ⊗ₘ S) ≫ L)) (p : Y' ⟶ Y'') :
    𝟙 Y₀ ⊗ₘ (G ≫ p) ≅ runitInv (Y₀ ⊗ Y) ≫ ((𝟙 (Y₀ ⊗ Y) ⊗ₘ S) ≫ (L ≫ (𝟙 Y₀ ⊗ₘ p))) :=
  (tensorLeftComp Y₀ G p).symm ≪≫ whiskerRightIso h (𝟙 Y₀ ⊗ₘ p) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv (Y₀ ⊗ Y)) (α_ _ _ _)

/-- An un-nesting step through the un-nesting edge (`unnestStep_eq_unnestEdge` of `Hex25Unit` for `unnestStep`). -/
theorem unnestStep_eq_edge (X : B) {Y₀ Y Y' V₁ V₂ : B} {S : unitObj B ⟶ V₁ ⊗ V₂} {G : Y ⟶ Y'}
    {L : (Y₀ ⊗ Y) ⊗ (V₁ ⊗ V₂) ⟶ Y₀ ⊗ Y'} (h : 𝟙 Y₀ ⊗ₘ G ≅ runitInv (Y₀ ⊗ Y) ≫ ((𝟙 (Y₀ ⊗ Y) ⊗ₘ S) ≫ L)) :
    unnestStep X h = tlWhisk X (h ≪≫ (α_ _ _ _).symm) ≪≫ (unnestEdge X (Y₀ ⊗ Y) S L).symm ≪≫ α_ _ _ _ := by
  unfold unnestStep
  rw [← topInsertUnnest_eq, unnestStep_eq_unnestEdge, tlWhisk_trans, Iso.trans_assoc]

/-- An un-nesting step of a letter with a passenger is the step of the letter, the passenger carried along. -/
theorem unnestStep_withPassenger (X : B) {Y₀ Y Y' Y'' V₁ V₂ : B} {S : unitObj B ⟶ V₁ ⊗ V₂} {G : Y ⟶ Y'}
    {L : (Y₀ ⊗ Y) ⊗ (V₁ ⊗ V₂) ⟶ Y₀ ⊗ Y'} (h : 𝟙 Y₀ ⊗ₘ G ≅ runitInv (Y₀ ⊗ Y) ≫ ((𝟙 (Y₀ ⊗ Y) ⊗ₘ S) ≫ L)) (p : Y' ⟶ Y'') :
    unnestStep X (withPassenger h p) =
      tlWhisk X (tensorLeftComp Y₀ G p).symm ≪≫ (tensorLeftComp X (𝟙 Y₀ ⊗ₘ G) (𝟙 Y₀ ⊗ₘ p)).symm ≪≫
        whiskerRightIso (unnestStep X h) (𝟙 X ⊗ₘ (𝟙 Y₀ ⊗ₘ p)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (runitInv (X ⊗ (Y₀ ⊗ Y))) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (X ⊗ (Y₀ ⊗ Y)) ⊗ₘ S)
          (α_ _ _ _ ≪≫ whiskerLeftIso (assoc X (Y₀ ⊗ Y) (V₁ ⊗ V₂)) (tensorLeftComp X L (𝟙 Y₀ ⊗ₘ p)))) := by
  rw [unnestStep_eq_edge, unnestStep_eq_edge]
  unfold withPassenger
  simp only [tlWhisk_trans, Iso.trans_assoc]
  rw [tlWhisk_whiskerRightIso]
  simp only [Iso.trans_assoc]
  have hc : (α_ (runitInv (Y₀ ⊗ Y)) ((𝟙 (Y₀ ⊗ Y) ⊗ₘ S) ≫ L) (𝟙 Y₀ ⊗ₘ p) ≪≫
      whiskerLeftIso (runitInv (Y₀ ⊗ Y)) (α_ (𝟙 (Y₀ ⊗ Y) ⊗ₘ S) L (𝟙 Y₀ ⊗ₘ p))) ≪≫
      (α_ (runitInv (Y₀ ⊗ Y)) (𝟙 (Y₀ ⊗ Y) ⊗ₘ S) (L ≫ (𝟙 Y₀ ⊗ₘ p))).symm =
    whiskerRightIso (α_ (runitInv (Y₀ ⊗ Y)) (𝟙 (Y₀ ⊗ Y) ⊗ₘ S) L).symm (𝟙 Y₀ ⊗ₘ p) ≪≫
      α_ (runitInv (Y₀ ⊗ Y) ≫ (𝟙 (Y₀ ⊗ Y) ⊗ₘ S)) L (𝟙 Y₀ ⊗ₘ p) := by
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    bicategory
  have hK : ∀ {k} (κ : 𝟙 X ⊗ₘ ((runitInv (Y₀ ⊗ Y) ≫ (𝟙 (Y₀ ⊗ Y) ⊗ₘ S)) ≫ (L ≫ (𝟙 Y₀ ⊗ₘ p))) ≅ k),
      tensorLeftComp X (runitInv (Y₀ ⊗ Y) ≫ ((𝟙 (Y₀ ⊗ Y) ⊗ₘ S) ≫ L)) (𝟙 Y₀ ⊗ₘ p) ≪≫
        tlWhisk X (α_ (runitInv (Y₀ ⊗ Y)) ((𝟙 (Y₀ ⊗ Y) ⊗ₘ S) ≫ L) (𝟙 Y₀ ⊗ₘ p)) ≪≫
        tlWhisk X (whiskerLeftIso (runitInv (Y₀ ⊗ Y)) (α_ (𝟙 (Y₀ ⊗ Y) ⊗ₘ S) L (𝟙 Y₀ ⊗ₘ p))) ≪≫
        tlWhisk X (α_ (runitInv (Y₀ ⊗ Y)) (𝟙 (Y₀ ⊗ Y) ⊗ₘ S) (L ≫ (𝟙 Y₀ ⊗ₘ p))).symm ≪≫ κ =
      whiskerRightIso (tlWhisk X (α_ (runitInv (Y₀ ⊗ Y)) (𝟙 (Y₀ ⊗ Y) ⊗ₘ S) L).symm) (𝟙 X ⊗ₘ (𝟙 Y₀ ⊗ₘ p)) ≪≫
        tensorLeftComp X ((runitInv (Y₀ ⊗ Y) ≫ (𝟙 (Y₀ ⊗ Y) ⊗ₘ S)) ≫ L) (𝟙 Y₀ ⊗ₘ p) ≪≫
        tlWhisk X (α_ (runitInv (Y₀ ⊗ Y) ≫ (𝟙 (Y₀ ⊗ Y) ⊗ₘ S)) L (𝟙 Y₀ ⊗ₘ p)) ≪≫ κ := by
    intro k κ
    rw [← Iso.trans_assoc (tlWhisk X _), ← Iso.trans_assoc (tlWhisk X _ ≪≫ tlWhisk X _), ← tlWhisk_trans,
      ← tlWhisk_trans, hc, tlWhisk_trans, tlWhisk_whiskerRightIso]
    simp only [Iso.trans_assoc, Iso.self_symm_id_assoc]
  rw [hK, unnestEdge_tensorLeftComp_symm_assoc]
  simp only [Iso.trans_assoc, whiskerRightIso_trans']
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- An iso of the letters after the insertion passes through an un-nesting step, whiskered. -/
theorem unnestStep_after (X : B) {Y₀ Y Y' V₁ V₂ : B} {S : unitObj B ⟶ V₁ ⊗ V₂} {G : Y ⟶ Y'}
    {L L' : (Y₀ ⊗ Y) ⊗ (V₁ ⊗ V₂) ⟶ Y₀ ⊗ Y'} (h : 𝟙 Y₀ ⊗ₘ G ≅ runitInv (Y₀ ⊗ Y) ≫ ((𝟙 (Y₀ ⊗ Y) ⊗ₘ S) ≫ L)) (e : L ≅ L') :
    unnestStep X (h ≪≫ whiskerLeftIso (runitInv (Y₀ ⊗ Y)) (whiskerLeftIso (𝟙 (Y₀ ⊗ Y) ⊗ₘ S) e)) =
      unnestStep X h ≪≫ whiskerLeftIso (runitInv (X ⊗ (Y₀ ⊗ Y))) (whiskerLeftIso (𝟙 (X ⊗ (Y₀ ⊗ Y)) ⊗ₘ S)
        (whiskerLeftIso (assoc X (Y₀ ⊗ Y) (V₁ ⊗ V₂)) (tlWhisk X e))) := by
  rw [unnestStep_eq_edge, unnestStep_eq_edge]
  simp only [tlWhisk_trans, Iso.trans_assoc]
  have hc : whiskerLeftIso (runitInv (Y₀ ⊗ Y)) (whiskerLeftIso (𝟙 (Y₀ ⊗ Y) ⊗ₘ S) e) ≪≫
      (α_ (runitInv (Y₀ ⊗ Y)) (𝟙 (Y₀ ⊗ Y) ⊗ₘ S) L').symm =
    (α_ (runitInv (Y₀ ⊗ Y)) (𝟙 (Y₀ ⊗ Y) ⊗ₘ S) L).symm ≪≫ whiskerLeftIso (runitInv (Y₀ ⊗ Y) ≫ (𝟙 (Y₀ ⊗ Y) ⊗ₘ S)) e := by
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
    bicategory
  rw [← Iso.trans_assoc (tlWhisk X (whiskerLeftIso (runitInv (Y₀ ⊗ Y)) (whiskerLeftIso (𝟙 (Y₀ ⊗ Y) ⊗ₘ S) e))),
    ← tlWhisk_trans, hc, tlWhisk_trans]
  simp only [Iso.trans_assoc]
  rw [unnestEdge_natural_symm_assoc]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, 
    whiskerRightIso_inv, Category.assoc, comp_whiskerRight]
  bicategory

/-- `unnestStep_withPassenger` with the right-hand side written as a step with a passenger. -/
theorem unnestStep_withPassenger' (X : B) {Y₀ Y Y' Y'' V₁ V₂ : B} {S : unitObj B ⟶ V₁ ⊗ V₂} {G : Y ⟶ Y'}
    {L : (Y₀ ⊗ Y) ⊗ (V₁ ⊗ V₂) ⟶ Y₀ ⊗ Y'} (h : 𝟙 Y₀ ⊗ₘ G ≅ runitInv (Y₀ ⊗ Y) ≫ ((𝟙 (Y₀ ⊗ Y) ⊗ₘ S) ≫ L)) (p : Y' ⟶ Y'') :
    unnestStep X (withPassenger h p) =
      tlWhisk X (tensorLeftComp Y₀ G p).symm ≪≫ withPassenger (unnestStep X h) (𝟙 Y₀ ⊗ₘ p) ≪≫
        whiskerLeftIso (runitInv (X ⊗ (Y₀ ⊗ Y))) (whiskerLeftIso (𝟙 (X ⊗ (Y₀ ⊗ Y)) ⊗ₘ S)
          (α_ _ _ _ ≪≫ whiskerLeftIso (assoc X (Y₀ ⊗ Y) (V₁ ⊗ V₂)) (tensorLeftComp X L (𝟙 Y₀ ⊗ₘ p)))) := by
  rw [unnestStep_withPassenger]
  unfold withPassenger
  simp only [Iso.trans_assoc, whiskerLeftIso_trans']

/-- An un-nesting step of a letter preceded by a whiskered iso. -/
theorem unnestStep_tlWhisk_left (X : B) {Y₀ Y Y' V₁ V₂ : B} {S : unitObj B ⟶ V₁ ⊗ V₂} {G G₀ : Y ⟶ Y'}
    {L : (Y₀ ⊗ Y) ⊗ (V₁ ⊗ V₂) ⟶ Y₀ ⊗ Y'} (e : G₀ ≅ G) (h : 𝟙 Y₀ ⊗ₘ G ≅ runitInv (Y₀ ⊗ Y) ≫ ((𝟙 (Y₀ ⊗ Y) ⊗ₘ S) ≫ L)) :
    unnestStep X (tlWhisk Y₀ e ≪≫ h) = tlWhisk X (tlWhisk Y₀ e) ≪≫ unnestStep X h := by
  unfold unnestStep
  simp only [tlWhisk_trans, Iso.trans_assoc]

omit [SyllepticMonoidalBicategory B] in
/-- A left whiskering by a composite, against the inverse associator (naturality in the last factor). -/
theorem whiskerLeft_whiskerLeft_assoc_inv {a b c d : B} (x : a ⟶ b) (y : b ⟶ c) {L L' : c ⟶ d} (θ : L ≅ L') {k : a ⟶ d}
    (κ : (x ≫ y) ≫ L' ≅ k) :
    whiskerLeftIso x (whiskerLeftIso y θ) ≪≫ (α_ x y L').symm ≪≫ κ = (α_ x y L).symm ≪≫ whiskerLeftIso (x ≫ y) θ ≪≫ κ := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  bicategory

omit [SyllepticMonoidalBicategory B] in
/-- A left whiskering by a composite, against the associator (naturality in the last factor). -/
theorem whiskerLeft_assoc_nat {a b c d : B} (x : a ⟶ b) (y : b ⟶ c) {L L' : c ⟶ d} (θ : L ≅ L') {k : a ⟶ d}
    (κ : x ≫ (y ≫ L') ≅ k) :
    whiskerLeftIso (x ≫ y) θ ≪≫ α_ x y L' ≪≫ κ = α_ x y L ≪≫ whiskerLeftIso x (whiskerLeftIso y θ) ≪≫ κ := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom]
  bicategory

/-- A left whiskering by a composite cancels its inverse whiskered letter by letter, across the associator. -/
theorem whiskerLeft_comp_cancel {a b c d : B} (y₁ : a ⟶ b) (y₂ : b ⟶ c) {L L' : c ⟶ d} (θ : L ≅ L') {k : a ⟶ d}
    (κ : y₁ ≫ (y₂ ≫ L) ≅ k) :
    whiskerLeftIso (y₁ ≫ y₂) θ ≪≫ α_ y₁ y₂ L' ≪≫ whiskerLeftIso y₁ (whiskerLeftIso y₂ θ.symm) ≪≫ κ =
      α_ y₁ y₂ L ≪≫ κ := by
  rw [whiskerLeft_assoc_nat, ← whiskerLeftIso_symm'' y₂ θ, ← whiskerLeftIso_symm'' y₁, Iso.self_symm_id_assoc]

/-- `whiskerLeft_comp_cancel` under a further left whiskering, with the factors distributed. -/
theorem whiskerLeft_comp_cancel' {a₀ a b c d : B} (x : a₀ ⟶ a) (y₁ : a ⟶ b) (y₂ : b ⟶ c) {L L' : c ⟶ d} (θ : L ≅ L')
    {k : a₀ ⟶ d} (κ : x ≫ (y₁ ≫ (y₂ ≫ L)) ≅ k) :
    whiskerLeftIso x (whiskerLeftIso (y₁ ≫ y₂) θ) ≪≫ whiskerLeftIso x (α_ y₁ y₂ L') ≪≫
        whiskerLeftIso x (whiskerLeftIso y₁ (whiskerLeftIso y₂ θ.symm)) ≪≫ κ =
      whiskerLeftIso x (α_ y₁ y₂ L) ≪≫ κ := by
  have h := whiskerLeft_comp_cancel y₁ y₂ θ (Iso.refl _)
  simp only [Iso.trans_refl] at h
  rw [whiskerLeftIso_trans_assoc, whiskerLeftIso_trans_assoc]
  try simp only [Iso.trans_assoc]
  rw [h]

/-- `tlComp₂₂` of a left whiskering. -/
theorem tlComp₂₂_whiskerLeftIso (W : B) {Y Z V : B} (a : Y ⟶ Z) {b b' : Z ⟶ V} (φ : b ≅ b') :
    tlComp₂₂ W (whiskerLeftIso a φ) = whiskerLeftIso (𝟙 W ⊗ₘ a) (tlWhisk W φ) := by
  unfold tlComp₂₂
  rw [tlWhisk_whiskerLeftIso]
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id,
    Iso.trans_refl]

/-- `tlComp₂₂_srcBottomPastR_conj` solved for the whiskered carry-plus-rest. -/
theorem tlComp₂₂_compNat_srcBottomPastR_eq (X : B) {Y Y' Y₁ Y₁' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (g : Y ⟶ Y')
    {s : Y' ⊗ (z₁ ⊗ z₂) ⟶ Y₁'} {t : Y ⊗ (z₁ ⊗ z₂) ⟶ Y₁} {y : Y₁ ⟶ Y₁'} (m : (g ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ s ≅ t ≫ y) :
    tlComp₂₂ X (compNat (srcBottomPastR S g) m) =
      whiskerLeftIso (𝟙 X ⊗ₘ g) (α_ _ _ _ ≪≫ unnestEdge X Y' S s).symm ≪≫
        compNat (compNat (srcBottomPastR S (𝟙 X ⊗ₘ g)) (assocNat (𝟙 X) g (𝟙 (z₁ ⊗ z₂)))) (whiskerNatLeft (𝟙 X) m) ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ unnestEdge X Y S t) (𝟙 X ⊗ₘ y) := by
  rw [← tlComp₂₂_srcBottomPastR_conj]
  unfold unnestEdge
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, 
    Iso.symm_hom, Iso.symm_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_inv_hom_assoc,
    hom_inv_whiskerRight,
    Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_whiskerRight_assoc,
    whiskerLeft_inv_hom_whiskerRight_assoc, 
    hom_inv_whiskerRight_whiskerRight_assoc, inv_hom_whiskerRight_whiskerRight_assoc, 
    whiskerLeft_hom_inv, inv_hom_whiskerRight, Category.comp_id]

end Generic

end Cattrace.MonoidalBicategory
