import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.Hex25Pre

/-! The REF identities of block (25, 1): the constructed slot events against the generated ones (G3 worker a0426). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ### The post-crossing end: `τ25ρc = τ25ρ` -/

/-- The level-`W` part of `ref25`: the un-nesting of the nested right insertion on `Z` into the top-level one on
`W = A* ⊗ Z`, followed by the two nest letters. -/
def refW25 (d : TwoDualizableData A) :
    𝟙 d.dual ⊗ₘ t25 d ≅
      runitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ ((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual) ≫
        (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))) :=
  tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫
    whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)

theorem ref25_eq (d : TwoDualizableData A) :
    ref25 d = tlWhisk A (refW25 d) ≪≫ tlComp₁₂ A (α_ _ _ _).symm ≪≫
      whiskerRightIso (topInsertUnnest A (d.dual ⊗ (A ⊗ d.dual)) d.evDual)
        (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (α_ _ _ _) := rfl

/-- The constructed level-`W` slot event inside `τ25ρc`. -/
abbrev τW'25 (d : TwoDualizableData A) :=
  whiskerRightIso (α_ _ _ _ ≪≫ (topInsertUnnest' d.dual (A ⊗ d.dual) d.evDual).symm)
      ((𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)) ≫ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≪≫
    (α_ (𝟙 d.dual ⊗ₘ riZ25 d) (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))
      (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))).symm ≪≫
    whiskerRightIso (tlComp₁₂ d.dual (split25 d)).symm (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≪≫
    idNat (𝟙 d.dual ⊗ₘ t25 d)

/-- The level-`W` slot event in REF form: re-associate, read `refW25` backwards, `λ⁻¹`. -/
def τWρ25 (d : TwoDualizableData A) :
    ((runitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual)) ≫
        assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)) ≅
      𝟙 (d.dual ⊗ (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ t25 d) :=
  (α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ (refW25 d).symm) ≪≫ (λ_ _).symm

theorem τWρ25_def (d : TwoDualizableData A) :
    τWρ25 d = (α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ (refW25 d).symm) ≪≫ (λ_ _).symm := rfl

/-- The level-`W` identity: the constructed event is the right unitor of the trivial letter, then the REF form. -/
theorem τW'25_eq (d : TwoDualizableData A) :
    τW'25 d = whiskerLeftIso ((runitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual)) ≫
        assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) (ρ_ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))) ≪≫ τWρ25 d := by
  ext
  simp only [τW'25, τWρ25, refW25, split25, idNat, tlComp₁₂, topInsertUnnest_eq, tlWhisk_trans, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, comp_whiskerRight]
  bicategory

/-- **The first REF identity**: the constructed post-crossing slot event is the generated one. -/
theorem τ25ρc_eq (d : TwoDualizableData A) : τ25ρc d = τ25ρ d := by
  have e₁ : τ25ρc d =
      whiskerLeftIso ((runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual)) ≫
          (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A))))
        (tlWhisk A (ρ_ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))).symm ≪≫
      (whiskerRightIso (unnestEdge A (d.dual ⊗ (A ⊗ d.dual)) d.evDual (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)))
        (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)) ≫ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≪≫
      whiskerNatLeft (𝟙 A) (τW'25 d)) ≪≫
      whiskerRightIso (tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ t25 d)) := rfl
  have e₂ : τ25ρ d = α_ _ _ _ ≪≫
      whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual))
        (α_ _ _ _ ≪≫ whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))
          (tensorLeftComp A (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))) ≪≫
      α_ _ _ _ ≪≫ (tlWhisk A (refW25 d) ≪≫ tlComp₁₂ A (α_ _ _ _).symm ≪≫
        whiskerRightIso (topInsertUnnest A (d.dual ⊗ (A ⊗ d.dual)) d.evDual)
          (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (α_ _ _ _)).symm ≪≫ (λ_ _).symm := rfl
  rw [e₁, e₂, τW'25_eq, ← tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_whiskerLeft_first]
  simp only [Iso.trans_assoc]
  rw [whiskerLeftIso_exchange_cancel_assoc, τWρ25_def, tlComp₂₂_lunitInv_eq]
  simp only [tlComp₁₂, Iso.trans_symm, Iso.symm_symm_eq, tlWhisk_symm, tlWhisk_trans, Iso.trans_assoc]
  rw [unnestEdge_tensorLeftComp_assoc]
  ext
  simp only [unnestEdge, topInsertUnnest_eq, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-! ### The pre-crossing end: `τ25L1c = τ25L1` -/

/-- Level `Z`: the nested insertion followed by `a•_{A,A*,T}` is the top-level insertion on `Z` (the un-nesting
`split25`, then the counit of `a ⊣ a•`). -/
def absZ25 (d : TwoDualizableData A) : t25 d ≫ assocInv A d.dual (d.dual ⊗ A) ≅ riZ25 d :=
  whiskerRightIso (split25 d) (assocInv A d.dual (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (riZ25 d) (assocUnit A d.dual (d.dual ⊗ A)).symm ≪≫ ρ_ (riZ25 d)

/-- The constructed level-`Z` slot event inside `τ25L1c`. -/
abbrev τL1Z25 (d : TwoDualizableData A) :=
  (𝟙 A ⊗ₘ runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)) ◁ᵢ
    (tensorIdIso A (d.dual ⊗ d.dual ⊗ A) ▷ᵢ (assocInv A d.dual (d.dual ⊗ A) ≫ 𝟙 ((A ⊗ d.dual) ⊗ d.dual ⊗ A)) ≪≫ λ_
    (assocInv A d.dual (d.dual ⊗ A) ≫ 𝟙 ((A ⊗ d.dual) ⊗ d.dual ⊗ A)) ≪≫ ρ_ (assocInv A d.dual (d.dual ⊗ A))).symm ≪≫
    d.εL1 ▷ᵢ ((𝟙 A ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ assocInv A d.dual (d.dual ⊗ A) ≫ 𝟙 ((A ⊗ d.dual) ⊗ d.dual ⊗ A)) ≪≫
    (α_ (((runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual)) ≫ assoc A d.dual (d.dual ⊗ A)) ≫ 𝟙 (A ⊗ d.dual ⊗
    d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) (assocInv A d.dual (d.dual ⊗ A) ≫ 𝟙 ((A ⊗ d.dual) ⊗ d.dual ⊗
    A))).symm ≪≫ (α_ ((runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual)) ≫ assoc A d.dual (d.dual ⊗ A)) (𝟙 (A ⊗
    d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≪≫ ((runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ
    d.evDual)) ≫ assoc A d.dual (d.dual ⊗ A)) ◁ᵢ d.ηg25.symm ≪≫ ρ_ ((runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ
    d.evDual)) ≫ assoc A d.dual (d.dual ⊗ A))) ▷ᵢ (assocInv A d.dual (d.dual ⊗ A) ≫ 𝟙 ((A ⊗ d.dual) ⊗ d.dual ⊗ A))
    ≪≫ (α_ ((runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual)) ≫ assoc A d.dual (d.dual ⊗ A)) (assocInv A d.dual
    (d.dual ⊗ A)) (𝟙 ((A ⊗ d.dual) ⊗ d.dual ⊗ A))).symm ≪≫ (α_ (runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ
    d.evDual)) (assoc A d.dual (d.dual ⊗ A)) (assocInv A d.dual (d.dual ⊗ A)) ≪≫ (runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗
    d.dual) ⊗ₘ d.evDual)) ◁ᵢ (assocUnit A d.dual (d.dual ⊗ A)).symm ≪≫ ρ_ (runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual)
    ⊗ₘ d.evDual))) ▷ᵢ 𝟙 ((A ⊗ d.dual) ⊗ d.dual ⊗ A) ≪≫ idNat (runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual))

/-- `εL1` is the right unitor, then the un-nesting `split25` on the first letter. -/
theorem εL1_eq (d : TwoDualizableData A) :
    εL1 d = (ρ_ (t25 d)).symm ≪≫ whiskerRightIso (split25 d) (𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) := by
  ext
  simp only [εL1, split25, tlWhisk_symm, tlWhisk_rightUnitor, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, Category.assoc,
    comp_whiskerRight, Iso.hom_inv_id_assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc]
  simp

/-- `ηg25` is the unit constraint of `⊗`, then `λ⁻¹`. -/
theorem ηg25_eq (d : TwoDualizableData A) :
    ηg25 d = (tensorIdIso A (d.dual ⊗ (d.dual ⊗ A))).symm ≪≫ (λ_ _).symm := by
  ext
  simp only [ηg25, tlWhisk_symm, tlWhisk_leftUnitor_tensorIdIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, Iso.hom_inv_id_assoc,
    inv_hom_whiskerRight, Category.comp_id]

/-- The level-`Z` identity: the constructed event is `absZ25`, then `λ⁻¹`. -/
theorem τL1Z25_eq (d : TwoDualizableData A) : τL1Z25 d = absZ25 d ≪≫ (λ_ _).symm := by
  unfold τL1Z25
  rw [εL1_eq, ηg25_eq, whiskerLeftIso_whiskerRightIso_exchange_assoc, unit_letter_cancel_assoc]
  ext
  simp only [absZ25, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc,
    comp_whiskerRight]
  bicategory

/-- Level `W`: the lifted level-`Z` absorption, then the un-nesting of the insertion on `Z` into `W = A* ⊗ Z`. -/
def absW25 (d : TwoDualizableData A) :
    (𝟙 d.dual ⊗ₘ t25 d) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ A)) ≅
      (runitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual)) ≫
        assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) :=
  tensorLeftComp d.dual (t25 d) (assocInv A d.dual (d.dual ⊗ A)) ≪≫ tlWhisk d.dual (absZ25 d) ≪≫
    topInsertUnnest' d.dual (A ⊗ d.dual) d.evDual ≪≫ (α_ _ _ _).symm

/-- The constructed level-`W` slot event inside `τ25L1c`. -/
abbrev τL1W25 (d : TwoDualizableData A) :=
  whiskerNatLeft (𝟙 d.dual) (τL1Z25 d) ≪≫
    (𝟙 d.dual ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ᵢ (α_ (runitInv (d.dual ⊗ A ⊗ d.dual)) (𝟙 (d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual)
    (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≪≫ (topInsertUnnest' d.dual (A ⊗ d.dual) d.evDual).symm).symm

/-- The level-`W` identity: the constructed event is `absW25`, `λ⁻¹`, and the unit constraint on the trivial letter. -/
theorem τL1W25_eq (d : TwoDualizableData A) :
    τL1W25 d = (absW25 d ≪≫ (λ_ _).symm) ≪≫
      whiskerRightIso (tensorIdIso d.dual (A ⊗ d.dual)).symm
        ((runitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual)) ≫
          assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) := by
  unfold τL1W25
  rw [τL1Z25_eq, ← tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_lunitInv_eq']
  simp only [Iso.trans_assoc]
  rw [← whiskerLeftIso_whiskerRightIso_exchange]
  ext
  simp only [absW25, tlComp₁₂, tlWhisk_symm, Iso.trans_hom, Iso.symm_hom, Iso.trans_symm,
    Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, whiskerLeft_comp]
  bicategory

/-- The absorption `(U ⊗ a) ⊙ (U ⊗ a•) ≅ U` at level `W`. -/
def absL25 (d : TwoDualizableData A) :
    (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ A)) ≅
      𝟙 (d.dual ⊗ ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) :=
  tensorLeftComp d.dual _ _ ≪≫ tlWhisk d.dual (assocUnit A d.dual (d.dual ⊗ A)).symm ≪≫ tensorIdIso d.dual _

/-- The absorption of the letter `U_{A*} ⊗ a•` into the level-`W` nest word. -/
def cohW25 (d : TwoDualizableData A) :
    (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))) ≫
        (𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ A)) ≅ assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (absL25 d) ≪≫ ρ_ _

/-- **The level-`W` REF decomposition of `absW25`**: `refW25` followed by the absorption of the letter. -/
theorem absW25_eq (d : TwoDualizableData A) :
    absW25 d =
      whiskerRightIso (refW25 d ≪≫ (α_ _ _ _).symm) (𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual)) (cohW25 d) := by
  unfold absW25 absZ25
  simp only [tlWhisk_trans, tlWhisk_whiskerRightIso, tlWhisk_associator, tlWhisk_whiskerLeftIso, tlWhisk_rightUnitor,
    Iso.trans_assoc, Iso.self_symm_id_assoc]
  rw [rightUnitor_iso_natural_assoc]
  conv_lhs => rw [whiskerLeftIso_whiskerRightIso_exchange_assoc, whiskerLeftIso_whiskerRightIso_exchange_assoc,
    whiskerLeftIso_whiskerRightIso_exchange_assoc]
  ext
  simp only [refW25, cohW25, absL25, tlComp₁₂, topInsertUnnest_eq, tlWhisk_symm, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  bicategory

/-- The slot event of the pre-crossing end at the letter `L1` in REF form: the generated refinement `ref25`, the
absorption of `L1 = U_A ⊗ (U_{A*} ⊗ a•)` into the nest word, then `λ⁻¹`. -/
def τ25L1 (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ t25 d)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ A))) ≅
      𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (((runitInv (A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual)) ≫ assoc A (d.dual ⊗ A ⊗
    d.dual) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A))) :=
  whiskerRightIso (ref25 d) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))
      (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual)
        (α_ _ _ _ ≪≫ whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))
          (tensorLeftComp A (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))
            (𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ A)) ≪≫ tlWhisk A (cohW25 d)))) ≪≫
    (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ (λ_ _).symm

/-- **The REF identity of the pre-crossing end**: the constructed slot event at `L1` is the REF one. -/
theorem τ25L1c_eq (d : TwoDualizableData A) : τ25L1c d = τ25L1 d := by
  have e₁ : τ25L1c d = (whiskerNatLeft (𝟙 A) (τL1W25 d) ≪≫ (𝟙 A
    ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ᵢ (α_ (runitInv (A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ₘ
    d.evDual)) (assoc A (d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A)) (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≪≫
    unnestEdge A (d.dual ⊗ A ⊗ d.dual) d.evDual (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A))).symm) ≪≫
      whiskerRightIso (κw25 d) ((((runitInv (A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual)) ≫ assoc A (d.dual ⊗ A ⊗
    d.dual) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) := rfl
  rw [e₁, τL1W25_eq, ← tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_trans, tlComp₂₂_lunitInv_eq', tlComp₂₂_whiskerRight_only]
  simp only [Iso.trans_assoc, κw25, whiskerRightIso_trans', tlWhisk_symm]
  rw [whiskerRightIso_exchange_cancel_assoc, whiskerRightIso_exchange_cancel, absW25_eq, tlComp₁₂_symm_symm,
    tlWhisk_trans, tlWhisk_trans, tlWhisk_whiskerRightIso,
    Iso.trans_symm (α_ _ _ _) (unnestEdge A (d.dual ⊗ (A ⊗ d.dual)) d.evDual (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A))),
    leftUnitor_inv_iso_natural]
  simp only [Iso.trans_assoc]
  rw [Iso.self_symm_id_assoc, unnestEdge_natural_symm_assoc, unnestEdge_tensorLeftComp_symm_assoc]
  unfold τ25L1
  rw [ref25_eq, unnestStep_eq_unnestEdge]
  ext
  simp only [unnestEdge, tlWhisk_symm, tlWhisk_trans, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, Iso.trans_symm, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-! ### The middle: the carry of the crossing word and the bookkeeping cell -/

section Mid

variable (d : TwoDualizableData A)

local notation "oA" => Obj.atom A
local notation "oD" => Obj.atom d.dual
local notation "oZ" => Obj.tensor oA oD
local notation "oT" => Obj.tensor oD oA
local notation "oW" => Obj.tensor oD oZ
local notation "oZZT" => Obj.tensor (Obj.tensor oZ oZ) oT
local notation "Wl₁" => Word.assocInv oA oD oZ
local notation "Wl₂" => Word.braid oZ oZ
local notation "Wl₃" => Word.assoc oA oD oZ
local notation "WaR" => Word.assoc oA oW oT
local notation "WaW" => Word.assoc oD oZ oT
local notation "WaZ" => Word.assoc oA oD oT
local notation "Wn" => Word.whiskerL oD WaZ
local notation "WnestW" => Word.comp WaW Wn
local notation "Wnest" => Word.comp WaR (Word.whiskerL oA WnestW)
local notation "Wm'" => Word.whiskerL oD (Word.assocInv oA oD oT)
local notation "WL1" => Word.whiskerL oA Wm'
local notation "WL2" => Word.assocInv oA oD (Obj.tensor oZ oT)
local notation "WL3" => Word.assocInv oZ oZ oT
local notation "WL4" => Word.whiskerR Wl₂ oT
local notation "WL5" => Word.assoc oZ oZ oT
local notation "WL6" => Word.assoc oA oD (Obj.tensor oZ oT)
local notation "WL7" => Word.whiskerL oA Wn
local notation "Wwg" => Word.comp (Word.comp (Word.comp (Word.comp WL1 WL2) WL3) WL4) (Word.comp WL5 (Word.comp WL6 WL7))

/-- The splitting of `w ⊗ U_T` into its three letters, as a formal cell. -/
def TRCcell : Cell (Word.comp (Word.whiskerR Wl₁ oT) (Word.comp (Word.whiskerR Wl₂ oT) (Word.whiskerR Wl₃ oT)))
    (Word.whiskerR (Word.comp Wl₁ (Word.comp Wl₂ Wl₃)) oT) :=
  .trans (.compL (Word.whiskerR Wl₁ oT) (.whiskerRComp Wl₂ Wl₃ oT)) (.whiskerRComp Wl₁ (Word.comp Wl₂ Wl₃) oT)

/-- The absorption `(U ⊗ a) ⊙ (U ⊗ a•) ≅ U` at level `W`, as a formal cell (`absL25`). -/
def absL25cell : Cell (Word.comp Wn Wm') (Word.id (Obj.tensor oD (Obj.tensor oZ oT))) :=
  .trans (.whiskerLComp oD WaZ (Word.assocInv oA oD oT))
    (.trans (.whiskerL oD (.symm (.assocUnit oA oD oT))) (.whiskerLId oD (Obj.tensor oZ oT)))

/-- `cohW25` as a formal cell. -/
def cohW25cell : Cell (Word.comp (Word.comp WaW Wn) Wm') WaW :=
  .trans (.compAssoc WaW Wn Wm') (.trans (.compL WaW (absL25cell d)) (.compId WaW))

/-- The absorption of `L1` into the nest word, as a formal cell. -/
def coh₁cell : Cell (Word.comp Wnest WL1) (Word.comp WaR (Word.whiskerL oA WaW)) :=
  .trans (.compAssoc WaR (Word.whiskerL oA WnestW) WL1)
    (.compL WaR (.trans (.whiskerLComp oA WnestW Wm') (.whiskerL oA (cohW25cell d))))

/-- The coherence column of the letter `a•` (letters `L1 ⊙ L2 ⊙ L3`): the reversed pentagon with the units of the
nest letters, and the absorption of `L1`. -/
def A₁cell : Cell (Word.comp (Word.whiskerR Wl₁ oT) (Word.id oZZT)) (Word.comp Wnest (Word.comp WL1 (Word.comp WL2 WL3))) :=
  .trans (.compId (Word.whiskerR Wl₁ oT))
  (.trans (.symm (.idComp (Word.whiskerR Wl₁ oT)))
  (.trans (.compR (.assocUnit oA oW oT) (Word.whiskerR Wl₁ oT))
  (.trans (.compAssoc WaR (Word.assocInv oA oW oT) (Word.whiskerR Wl₁ oT))
  (.trans (.compL WaR (.symm (.idComp (Word.comp (Word.assocInv oA oW oT) (Word.whiskerR Wl₁ oT)))))
  (.trans (.compL WaR (.compR (.trans (.symm (.whiskerLId oA (Obj.tensor oW oT)))
      (.trans (.whiskerL oA (.assocUnit oD oZ oT)) (.symm (.whiskerLComp oA WaW (Word.assocInv oD oZ oT)))))
    (Word.comp (Word.assocInv oA oW oT) (Word.whiskerR Wl₁ oT))))
  (.trans (.compL WaR (.compAssoc (Word.whiskerL oA WaW) (Word.whiskerL oA (Word.assocInv oD oZ oT))
      (Word.comp (Word.assocInv oA oW oT) (Word.whiskerR Wl₁ oT))))
  (.trans (.compL WaR (.compL (Word.whiskerL oA WaW) (pentRevCell oA oD oZ oT)))
  (.trans (.symm (.compAssoc WaR (Word.whiskerL oA WaW) (Word.comp WL2 WL3)))
  (.trans (.compR (.symm (coh₁cell d)) (Word.comp WL2 WL3))
  (.compAssoc Wnest WL1 (Word.comp WL2 WL3)))))))))))

/-- The coherence column of the braid letter (`L4`): trivial. -/
def A₂cell : Cell (Word.comp (Word.whiskerR Wl₂ oT) (Word.id oZZT)) (Word.comp (Word.id oZZT) WL4) :=
  .trans (.compId (Word.whiskerR Wl₂ oT)) (.symm (.idComp WL4))

/-- The coherence column of the letter `a` (letters `L5 ⊙ L6 ⊙ L7`): the pentagonator, with `L7` split off the nest
word. -/
def A₃cell : Cell (Word.comp (Word.whiskerR Wl₃ oT) Wnest) (Word.comp (Word.id oZZT) (Word.comp WL5 (Word.comp WL6 WL7))) :=
  .trans (.compL (Word.whiskerR Wl₃ oT) (.compL WaR (.symm (.whiskerLComp oA WaW Wn))))
  (.trans (.compL (Word.whiskerR Wl₃ oT) (.symm (.compAssoc WaR (Word.whiskerL oA WaW) WL7)))
  (.trans (.symm (.compAssoc (Word.whiskerR Wl₃ oT) (Word.comp WaR (Word.whiskerL oA WaW)) WL7))
  (.trans (.compR (.pentagon oA oD oZ oT) WL7)
  (.trans (.compAssoc WL5 WL6 WL7)
  (.symm (.idComp (Word.comp WL5 (Word.comp WL6 WL7))))))))

/-- The re-association of the generated word's letters into the grouping of the three columns. -/
def κgcell : Cell (Word.comp (Word.comp WL1 (Word.comp WL2 WL3)) (Word.comp WL4 (Word.comp WL5 (Word.comp WL6 WL7)))) Wwg :=
  .trans (.symm (.compAssoc (Word.comp WL1 (Word.comp WL2 WL3)) WL4 (Word.comp WL5 (Word.comp WL6 WL7))))
    (.compR (.compR (.symm (.compAssoc WL1 WL2 WL3)) WL4) (Word.comp WL5 (Word.comp WL6 WL7)))

/-- The bookkeeping cell of block 25 as a formal cell: split the word, paste the three columns, regroup the letters. -/
def bigCell : Cell (Word.comp (Word.whiskerR (Word.comp Wl₁ (Word.comp Wl₂ Wl₃)) oT) Wnest) (Word.comp Wnest Wwg) :=
  .trans (.compR (.symm (TRCcell d)) Wnest)
    (.trans (Cell.sPaste (A₁cell d) (Cell.sPaste (A₂cell d) (A₃cell d))) (.compL Wnest (κgcell d)))

/-- The three coherence columns, as 2-cells (with their types read on the generated letters). -/
def A₁25 : (assocInv A d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ 𝟙 (((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⊗ (d.dual ⊗ A)) ≅
    (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫
        (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))) ≫
      ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ A))) ≫
        (assocInv A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)) ≫ assocInv (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A))) :=
  (A₁cell d).eval
def A₂25 : (braid (A ⊗ d.dual) (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ 𝟙 (((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⊗ (d.dual ⊗ A)) ≅
    𝟙 (((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⊗ (d.dual ⊗ A)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) :=
  (A₂cell d).eval
def A₃25 : (assoc A d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫
      (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫
        (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))) ≅
    𝟙 (((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⊗ (d.dual ⊗ A)) ≫
      (assoc (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A) ≫ (assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)) ≫
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))) :=
  (A₃cell d).eval
/-- The regrouping of the generated letters, as a 2-cell. -/
def κg25' : ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ A))) ≫
      (assocInv A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)) ≫ assocInv (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A))) ≫
      ((braid (A ⊗ d.dual) (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫
        (assoc (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A) ≫ (assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)) ≫
          (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))))) ≅ w25₇ d :=
  (κgcell d).eval

/-- **`g1eAD25x8Aux1` decomposed** (coherence, `rebr_eq_cell` with `bigCell`): split `w ⊗ U_T` into its letters, paste
the three coherence columns, regroup the generated letters. -/
theorem Aux1_eq (M N P : A ⟶ A) :
    g1eAD25x8Aux1 d M N P =
      whiskerRightIso (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))
            (tensorRightComp (braid (A ⊗ d.dual) (A ⊗ d.dual)) (assoc A d.dual (A ⊗ d.dual)) (d.dual ⊗ A)) ≪≫
          tensorRightComp (assocInv A d.dual (A ⊗ d.dual))
            (braid (A ⊗ d.dual) (A ⊗ d.dual) ≫ assoc A d.dual (A ⊗ d.dual)) (d.dual ⊗ A)).symm
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫
          (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))) ≪≫
        squarePaste (A₁25 d) (squarePaste (A₂25 d) (A₃25 d)) ≪≫
        whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫
          (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))) (κg25' d) := by
  unfold g1eAD25x8Aux1
  exact rebr_eq_cell (bigCell d) _

end Mid

/-! ### The assembly: `τ25c = τ25` -/

/-- The reversed pentagon of the block is the formal cell `pentRevCell`. -/
theorem pentRev25_eq (d : TwoDualizableData A) :
    pentRev A d.dual (A ⊗ d.dual) (d.dual ⊗ A) =
      (pentRevCell (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))
        (Obj.tensor (Obj.atom d.dual) (Obj.atom A))).eval := rfl

/-- The fusion of `L7` into the nest word (the inner coherence of `τ25ρ`). -/
abbrev ν25 (d : TwoDualizableData A) :
    (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A))) ≫
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))) ≅
      assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫
        (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))) :=
  α_ _ _ _ ≪≫ whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))
    (tensorLeftComp A (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))

/-- The third column with `L7` split off: the pentagonator. -/
abbrev A₃25' (d : TwoDualizableData A) :=
  (α_ (assoc A d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))
      (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)))
      (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))).symm ≪≫
    whiskerRightIso (pentagonator A d.dual (A ⊗ d.dual) (d.dual ⊗ A)) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))) ≪≫
    α_ _ _ _ ≪≫ (λ_ _).symm

theorem A₃25_eq (d : TwoDualizableData A) :
    A₃25 d = whiskerLeftIso (assoc A d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) (ν25 d).symm ≪≫ A₃25' d := by
  rw [show (ν25 d).symm = whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))
      (tensorLeftComp A (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))).symm ≪≫
      (α_ _ _ _).symm from Iso.ext rfl, whiskerLeftIso_trans', Iso.trans_assoc]
  rfl

/-- The first column of the τ-chain without `ref25`. -/
def ρ₁25 (d : TwoDualizableData A) :
    (runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ ((𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual) ≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫
          (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))))) ≫
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ A))) ≅
      𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫
        (((runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual)) ≫
          assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A))) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))
      (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual)
        (α_ _ _ _ ≪≫ whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))
          (tensorLeftComp A (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))
            (𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ A)) ≪≫ tlWhisk A (cohW25 d)))) ≪≫
    (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ (λ_ _).symm

theorem τ25L1_eq_ρ (d : TwoDualizableData A) :
    τ25L1 d = whiskerRightIso (ref25 d) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ A))) ≪≫ ρ₁25 d := rfl

/-- The last column of the τ-chain without `ref25`. -/
def ρ₅25 (d : TwoDualizableData A) :
    ((runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual)) ≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))) ≅
      𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫
        (runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ ((𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual) ≫
          (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫
            (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))))) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual))
      (α_ _ _ _ ≪≫ whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))
        (tensorLeftComp A (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))) ≪≫
    α_ _ _ _ ≪≫ (λ_ _).symm

theorem τ25ρ_eq_ρ (d : TwoDualizableData A) :
    τ25ρ d = ρ₅25 d ≪≫ whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (ref25 d).symm := by
  unfold τ25ρ ρ₅25
  simp only [Iso.trans_assoc]
  rw [leftUnitor_inv_iso_natural]

/-- **The un-nested carry decomposed into its three columns.** -/
theorem Θ25_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    compNat (runitInvNaturality (w25₃ d))
        (compNat (blockInterchange (w25₃ d) d.evDual).symm (g1eAD25x8Aux1 d M N P)) =
      whiskerLeftIso (w25₃ d) (α_ _ _ _).symm ≪≫
        (squarePaste (compNat (srcBottomPastR d.evDual (assocInv A d.dual (A ⊗ d.dual))) (A₁25 d))
          (squarePaste (compNat (srcBottomPastR d.evDual (braid (A ⊗ d.dual) (A ⊗ d.dual))) (A₂25 d))
            (compNat (srcBottomPastR d.evDual (assoc A d.dual (A ⊗ d.dual))) (A₃25 d))) ≪≫
          whiskerLeftIso ((runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual)) ≫
            (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫
              (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))))
            (κg25' d)) ≪≫
        whiskerRightIso (α_ _ _ _) (w25₇ d) := by
  rw [compNat_assoc']
  change whiskerLeftIso _ _ ≪≫ compNat (srcBottomPastR d.evDual (w25₃ d)) _ ≪≫ whiskerRightIso _ _ = _
  rw [srcBottomPastR_comp, srcBottomPastR_comp, squarePaste_whiskerLeft_after]
  simp only [Iso.trans_assoc]
  rw [← whiskerLeftIso_trans', compNat_conj_middle, Aux1_eq, whiskerRightIso_self_symm_assoc, compNat_conj_last,
    compNat_squarePaste, compNat_squarePaste]
  simp only [Iso.trans_assoc]

/-- The absorption of `L1` into the nest word, as a 2-cell (`coh₁cell`). -/
abbrev coh₁25' (d : TwoDualizableData A) :=
  α_ (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))
      (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))
      (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ A))) ≪≫
    whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))
      (tensorLeftComp A (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))
          (𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ A)) ≪≫ tlWhisk A (cohW25 d))

/-- The first coherence column written out. -/
abbrev A₁25' (d : TwoDualizableData A) :=
  ρ_ (assocInv A d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≪≫
  (λ_ (assocInv A d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))).symm ≪≫
  whiskerRightIso (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) (assocInv A d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≪≫
  α_ (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))
    (assocInv A d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≪≫
  whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))
    (λ_ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (assocInv A d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)))).symm ≪≫
  whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))
    (whiskerRightIso (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)) ⊗ (d.dual ⊗ A))).symm ≪≫
        tlWhisk A (assocUnit d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≪≫
        (tensorLeftComp A (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))).symm)
      (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (assocInv A d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)))) ≪≫
  whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))
    (α_ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) (𝟙 A ⊗ₘ assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))
      (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (assocInv A d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)))) ≪≫
  whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))
    (whiskerLeftIso (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) (pentRev A d.dual (A ⊗ d.dual) (d.dual ⊗ A))) ≪≫
  (α_ (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A))
    (assocInv A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)) ≫ assocInv (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A))).symm ≪≫
  whiskerRightIso (coh₁25' d).symm
    (assocInv A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)) ≫ assocInv (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A)) ≪≫
  α_ (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫
      (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))))
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ A)))
    (assocInv A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)) ≫ assocInv (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A))

theorem A₁25_eq (d : TwoDualizableData A) : A₁25 d = A₁25' d := rfl

theorem A₂25_eq (d : TwoDualizableData A) :
    A₂25 d = ρ_ (braid (A ⊗ d.dual) (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≪≫
      (λ_ (braid (A ⊗ d.dual) (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))).symm := rfl

theorem κg25'_eq (d : TwoDualizableData A) :
    κg25' d = (α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerRightIso (α_ _ _ _).symm _) _ := rfl

/-- **Column 1** (`L1 ⊙ L2 ⊙ L3` over `a•`): the τ-chain's first two columns are the carry of `a•` pasted with the
coherence column `A₁25`. -/
theorem col₁25_eq (d : TwoDualizableData A) :
    compNat (ρ₁25 d) (τ25₂ d) =
      whiskerRightIso (α_ _ _ _).symm _ ≪≫
        squarePaste (srcBottomPastR d.evDual (assocInv A d.dual (A ⊗ d.dual))).symm (A₁25 d).symm ≪≫
        whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (ρ_ _) ≪≫
        whiskerRightIso (λ_ (assocInv A d.dual (A ⊗ d.dual))).symm _ := by
  rw [A₁25_eq]
  ext
  simp only [compNat, squarePaste, ρ₁25, τ25₂, θ25₁, θ25₂, η25₂, cohW25, absL25, coh₁25', A₁25', tensorIdIso,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.trans_symm, Iso.symm_symm_eq,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- **Column 2** (`L4` over the braid): the carry alone. -/
theorem col₂25_eq (d : TwoDualizableData A) :
    (srcBottomPastR d.evDual (braid (A ⊗ d.dual) (A ⊗ d.dual))).symm =
      whiskerRightIso (ρ_ _).symm _ ≪≫
        squarePaste (srcBottomPastR d.evDual (braid (A ⊗ d.dual) (A ⊗ d.dual))).symm (A₂25 d).symm ≪≫
        whiskerLeftIso (braid (A ⊗ d.dual) (A ⊗ d.dual)) (ρ_ _) := by
  rw [A₂25_eq]
  ext
  simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, Iso.trans_symm, Iso.symm_symm_eq,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp]
  bicategory

/-- **Column 3** (`L5 ⊙ L6 ⊙ L7` over `a`): the τ-chain's last two columns are the carry of `a` pasted with the
coherence column `A₃25`. -/
theorem col₃25_eq (d : TwoDualizableData A) :
    compNat (τ25₆ d) (ρ₅25 d) =
      whiskerRightIso (ρ_ _).symm _ ≪≫
        whiskerLeftIso (_ ≫ 𝟙 _) (α_ (assoc (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A))
          (assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))) ≪≫
        squarePaste (srcBottomPastR d.evDual (assoc A d.dual (A ⊗ d.dual))).symm (A₃25 d).symm ≪≫
        whiskerLeftIso (assoc A d.dual (A ⊗ d.dual)) (α_ _ _ _) ≪≫
        whiskerRightIso (ρ_ (assoc A d.dual (A ⊗ d.dual))).symm _ := by
  rw [A₃25_eq, Iso.trans_symm, whiskerLeftIso_symm'', Iso.symm_symm_eq, squarePaste_whiskerLeft_after]
  ext
  simp only [compNat, squarePaste, τ25₆, ρ₅25, ν25, A₃25', Iso.trans_hom, Iso.symm_hom,
    Iso.trans_symm, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- **The pasted slot event with both ends in REF form**: `ref25` pulled out to the edges. -/
theorem τ25c_eq_chain (d : TwoDualizableData A) :
    τ25c d =
      whiskerRightIso (ref25 d) (w25₇ d) ≪≫
        whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ ((𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual) ≫
            (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫
              (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))))))
          (⊗𝟙 : _ ≅ w25₇ d).symm ≪≫
        compNat (compNat (compNat (compNat (ρ₁25 d) (τ25₂ d))
          (srcBottomPastR d.evDual (braid (A ⊗ d.dual) (A ⊗ d.dual))).symm) (τ25₆ d)) (ρ₅25 d) ≪≫
        whiskerRightIso (⊗𝟙 : _ ≅ w25₃ d)
          (runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ ((𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual) ≫
            (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫
              (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))))) ≪≫
        whiskerLeftIso (w25₃ d) (ref25 d).symm := by
  unfold τ25c
  rw [τ25L1c_eq, τ25ρc_eq, τ25L1_eq_ρ, τ25ρ_eq_ρ]
  simp only [compNat_conj_first, compNat_conj_last, Iso.trans_assoc]
  rw [whiskerLeftIso_whiskerRightIso_exchange_assoc, whiskerLeftIso_whiskerRightIso_exchange]

/-- **The REF identification of the W₃-side slot event**: the pasted event is the generated one. -/
theorem τ25c_eq' (d : TwoDualizableData A) (M N P : A ⟶ A) : τ25c d = τ25 d M N P := by
  rw [τ25c_eq_chain]
  unfold τ25
  rw [Θ25_eq, compNat_assoc (compNat (compNat (ρ₁25 d) (τ25₂ d))
      (srcBottomPastR d.evDual (braid (A ⊗ d.dual) (A ⊗ d.dual))).symm) (τ25₆ d) (ρ₅25 d),
    col₁25_eq, col₂25_eq, col₃25_eq]
  ext
  simp only [compNat, squarePaste, κg25'_eq, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.left_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom,
    Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  bicategory

end

end Cattrace.TwoDualizableData
