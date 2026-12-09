import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.Hex25Ref

/-! The REF identities of block (25, 1), grown side (G3 worker a0426). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ### The primed pre-crossing end: `τ25L1c' = τ25L1'` -/

/-- `ref25` as an opaque atom. -/
def ref25' (d : TwoDualizableData A) := ref25 d

theorem ref25'_def (d : TwoDualizableData A) : ref25' d = ref25 d := rfl

/-- The un-nesting of the nested insertion at level `W = A* ⊗ Z` of `srcNestRightIns` is `refW25` (the bridge `SR`). -/
theorem srcNestRightIns25_symm_eq (d : TwoDualizableData A) :
    (srcNestRightIns d.dual A d.dual d.evDual).symm = refW25 d ≪≫ (α_ _ _ _).symm := by
  rw [srcNestRightIns_symm_eq]
  unfold refW25
  simp only [topInsertUnnest_eq, Iso.trans_assoc]

/-- `εL1'` is the generated refinement `ref25`, re-associated. -/
theorem εL1'_eq (d : TwoDualizableData A) :
    εL1' d = ref25' d ≪≫ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm := by
  unfold εL1' ref25'
  rw [srcNestRightIns25_symm_eq, ref25_eq, tlWhisk_trans]
  ext
  simp only [tlComp₁₂, topInsertUnnest_eq, tlWhisk_symm, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    comp_whiskerRight]
  bicategory

/-- The absorption `(U_A ⊗ Φ) ⊙ (U_A ⊗ Φ•) ≅ U` (`ηρ25` read backwards). -/
def absN25 (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ rhoNest d (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ rhoNestInv d (d.dual ⊗ A)) ≅
      𝟙 (A ⊗ ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (d.dual ⊗ A))) :=
  tensorLeftComp A _ _ ≪≫ tlWhisk A (rhoCounit d (d.dual ⊗ A)) ≪≫ tensorIdIso A _

theorem ηρ25_symm_eq (d : TwoDualizableData A) : (ηρ25 d).symm = absN25 d := by
  ext; simp [ηρ25, absN25]

/-- The absorption of the two un-nesting letters of `L1g` into the nest word at level `R`. -/
def cohR25 (d : TwoDualizableData A) : (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ rhoNestInv d (d.dual ⊗ A)) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≅ 𝟙 ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (absN25 d) _ ≪≫ λ_ _) ≪≫
    (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)).symm

/-- Level `R`: the nested insertion followed by the un-nesting letters of `L1g` is the top-level insertion on `R`. -/
def absR25 (d : TwoDualizableData A) : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ ((𝟙 A ⊗ₘ rhoNestInv d (d.dual ⊗ A)) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≅ (runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual)) :=
  whiskerRightIso (ref25' d ≪≫ (α_ _ _ _).symm) ((𝟙 A ⊗ₘ rhoNestInv d (d.dual ⊗ A)) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual)) (cohR25 d) ≪≫ ρ_ _

/-- The constructed level-`R` slot event inside `τ25L1c'`. -/
abbrev τL1R25 (d : TwoDualizableData A) :=
  (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ
    d.evDual)) ◁ᵢ ((𝟙 A ⊗ₘ d.rhoNestInv (d.dual ⊗ A)) ◁ᵢ ρ_ (assocInv A (d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A))).symm ≪≫
    d.εL1' ▷ᵢ ((𝟙 A ⊗ₘ d.rhoNestInv (d.dual ⊗ A)) ≫ assocInv A (d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A) ≫ 𝟙 ((A ⊗ d.dual ⊗
    A ⊗ d.dual) ⊗ d.dual ⊗ A)) ≪≫ (α_ (((runitInv (A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ₘ
    d.evDual)) ≫ assoc A (d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ d.rhoNest (d.dual ⊗ A))) (𝟙 A ⊗ₘ d.rhoNestInv
    (d.dual ⊗ A)) (assocInv A (d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A) ≫ 𝟙 ((A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ d.dual ⊗ A))).symm
    ≪≫ (α_ ((runitInv (A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual)) ≫ assoc A (d.dual ⊗ A ⊗
    d.dual) (d.dual ⊗ A)) (𝟙 A ⊗ₘ d.rhoNest (d.dual ⊗ A)) (𝟙 A ⊗ₘ d.rhoNestInv (d.dual ⊗ A)) ≪≫ ((runitInv (A ⊗
    d.dual ⊗ A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual)) ≫ assoc A (d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A))
    ◁ᵢ d.ηρ25.symm ≪≫ ρ_ ((runitInv (A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual)) ≫ assoc A
    (d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A))) ▷ᵢ (assocInv A (d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A) ≫ 𝟙 ((A ⊗ d.dual ⊗ A ⊗
    d.dual) ⊗ d.dual ⊗ A)) ≪≫ (α_ ((runitInv (A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual))
    ≫ assoc A (d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A)) (assocInv A (d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A)) (𝟙 ((A ⊗ d.dual ⊗
    A ⊗ d.dual) ⊗ d.dual ⊗ A))).symm ≪≫ (α_ (runitInv (A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ₘ
    d.evDual)) (assoc A (d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A)) (assocInv A (d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A)) ≪≫
    (runitInv (A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual)) ◁ᵢ (assocUnit A (d.dual ⊗ A ⊗
    d.dual) (d.dual ⊗ A)).symm ≪≫ ρ_ (runitInv (A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ₘ
    d.evDual))) ▷ᵢ 𝟙 ((A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ d.dual ⊗ A) ≪≫ idNat (runitInv (A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (𝟙 (A ⊗
    d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual))

theorem τL1R25_eq (d : TwoDualizableData A) : τL1R25 d = absR25 d ≪≫ (λ_ _).symm := by
  unfold τL1R25
  rw [εL1'_eq, ηρ25_symm_eq]
  ext
  simp only [absR25, cohR25, idNat, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- The constructed level-`W'` slot event inside `τ25L1c'`. -/
abbrev τL1W'25 (d : TwoDualizableData A) :=
  whiskerNatLeft (𝟙 d.dual) (τL1R25 d) ≪≫
    (𝟙 d.dual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual)) ◁ᵢ (α_ (runitInv (d.dual ⊗ A ⊗
    d.dual ⊗ A ⊗ d.dual)) (𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual) (assoc d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual)
    (d.dual ⊗ A)) ≪≫ (topInsertUnnest' d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual) d.evDual).symm).symm

/-- Level `W' = A* ⊗ R`: the lifted level-`R` absorption, then the un-nesting of the insertion on `R` into `W'`. -/
def absW'25 (d : TwoDualizableData A) :
    (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ rhoNestInv d (d.dual ⊗ A)) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))) ≅ (runitInv (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ d.evDual)) ≫ assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A) :=
  tensorLeftComp d.dual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ((𝟙 A ⊗ₘ rhoNestInv d (d.dual ⊗ A)) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≪≫ tlWhisk d.dual (absR25 d) ≪≫
    topInsertUnnest' d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.evDual ≪≫ (α_ _ _ _).symm

theorem τL1W'25_eq (d : TwoDualizableData A) :
    τL1W'25 d = (absW'25 d ≪≫ (λ_ _).symm) ≪≫
      whiskerRightIso (tensorIdIso d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))).symm ((runitInv (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ d.evDual)) ≫ assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) := by
  unfold τL1W'25
  rw [τL1R25_eq, ← tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_lunitInv_eq']
  simp only [Iso.trans_assoc]
  rw [← whiskerLeftIso_whiskerRightIso_exchange]
  ext
  simp only [absW'25, tlComp₁₂, tlWhisk_symm, Iso.trans_hom, Iso.symm_hom, Iso.trans_symm,
    Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, whiskerLeft_comp]
  bicategory

/-- The level-`W'` part of `ref25g`: `ref25` under `U_{A*} ⊗ −`, then the un-nesting of the insertion on `R`. -/
def refW'25 (d : TwoDualizableData A) :
    𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≅ runitInv (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ d.evDual) ≫ (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))))))) :=
  tlWhisk d.dual (ref25' d) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫
    whiskerRightIso (topInsertUnnest d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))))) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) (α_ _ _ _)

theorem ref25g_eq (d : TwoDualizableData A) :
    ref25g d = tlWhisk A (refW'25 d) ≪≫ tlComp₁₂ A (α_ _ _ _).symm ≪≫
      whiskerRightIso (topInsertUnnest A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) d.evDual) (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))))))) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) (α_ _ _ _) := rfl

/-- The absorption of `U_{A*} ⊗ L1R` into the level-`W'` nest word. -/
def cohW'25 (d : TwoDualizableData A) :
    (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ rhoNestInv d (d.dual ⊗ A)) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))) ≅ assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))
      (tensorLeftComp d.dual (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))) ((𝟙 A ⊗ₘ rhoNestInv d (d.dual ⊗ A)) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≪≫ tlWhisk d.dual (cohR25 d) ≪≫ tensorIdIso d.dual _) ≪≫ ρ_ _

/-- **The level-`W'` REF decomposition of `absW'25`.** -/
theorem absW'25_eq (d : TwoDualizableData A) :
    absW'25 d =
      whiskerRightIso (refW'25 d ≪≫ (α_ _ _ _).symm) (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ rhoNestInv d (d.dual ⊗ A)) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ d.evDual)) (cohW'25 d) := by
  unfold absW'25 absR25
  simp only [tlWhisk_trans, tlWhisk_whiskerRightIso, tlWhisk_associator, tlWhisk_whiskerLeftIso, tlWhisk_rightUnitor,
    Iso.trans_assoc, Iso.self_symm_id_assoc]
  rw [rightUnitor_iso_natural_assoc]
  conv_lhs => rw [whiskerLeftIso_whiskerRightIso_exchange_assoc, whiskerLeftIso_whiskerRightIso_exchange_assoc,
    whiskerLeftIso_whiskerRightIso_exchange_assoc]
  ext
  simp only [refW'25, cohW'25, tlComp₁₂, topInsertUnnest_eq, tlWhisk_symm, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- The slot event of the grown pre-crossing end at `L1g` in REF form. -/
def τ25L1' (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ rhoNestInv d (d.dual ⊗ A)) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)))) ≅ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (((runitInv (A ⊗ d.dual ⊗ A ⊗ d.dual
    ⊗ A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual)) ≫ assoc A (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗
    d.dual) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A))) :=
  whiskerRightIso (ref25g d) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ rhoNestInv d (d.dual ⊗ A)) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))
      (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ⊗ₘ d.evDual)
        (α_ _ _ _ ≪≫ whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A))
          (tensorLeftComp A (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))))) (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ rhoNestInv d (d.dual ⊗ A)) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))) ≪≫ tlWhisk A (cohW'25 d)))) ≪≫
    (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ (λ_ _).symm

/-- **The REF identity of the grown pre-crossing end**: the constructed slot event at `L1g` is the REF one. -/
theorem τ25L1c'_eq (d : TwoDualizableData A) : τ25L1c' d = τ25L1' d := by
  have e₁ : τ25L1c' d = (whiskerNatLeft (𝟙 A) (τL1W'25 d) ≪≫ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ
    𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual)) ◁ᵢ (α_ (runitInv (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual ⊗ A ⊗
    d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual)) (assoc A (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A)) (𝟙 A ⊗ₘ assoc
    d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A)) ≪≫ unnestEdge A (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) d.evDual
    (assoc d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A))).symm) ≪≫
      whiskerRightIso (κwf25 d) ((((runitInv (A ⊗ d.dual ⊗ A ⊗ d.dual
    ⊗ A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual)) ≫ assoc A (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗
    d.dual) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A)))) := rfl
  rw [e₁, τL1W'25_eq, ← tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_trans, tlComp₂₂_lunitInv_eq', tlComp₂₂_whiskerRight_only]
  simp only [Iso.trans_assoc, κwf25, whiskerRightIso_trans', tlWhisk_symm]
  rw [whiskerRightIso_exchange_cancel_assoc, whiskerRightIso_exchange_cancel, absW'25_eq, tlComp₁₂_symm_symm,
    tlWhisk_trans, tlWhisk_trans, tlWhisk_whiskerRightIso,
    Iso.trans_symm (α_ _ _ _) (unnestEdge A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) d.evDual (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))), leftUnitor_inv_iso_natural]
  simp only [Iso.trans_assoc]
  rw [Iso.self_symm_id_assoc, unnestEdge_natural_symm_assoc, unnestEdge_tensorLeftComp_symm_assoc]
  unfold τ25L1'
  rw [ref25g_eq, unnestStep_eq_unnestEdge]
  ext
  simp only [unnestEdge, tlWhisk_symm, tlWhisk_trans, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, Iso.trans_symm, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end

end Cattrace.TwoDualizableData
