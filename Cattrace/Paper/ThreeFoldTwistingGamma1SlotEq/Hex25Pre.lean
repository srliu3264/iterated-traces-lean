import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.Hex25Rho
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Lift

/-! Block square (25, 1), the pasted hexagon (G3 worker a0426): the pre-crossing end (letter `L1`) of the two slot events,
the pasted events `τ25c`, `τ25c'` and the hexagon `hexR_c` at the level of `R`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The inner cell of `e8RegroupInv` without its final left unitor: the regroup, then the counit `Φ ⊙ Φ• ≅ U`. -/
abbrev regroupCounit25 (d : TwoDualizableData A) :
    e8InsOn d (d.dual ⊗ (d.dual ⊗ A)) ≫ rhoNestInv d (d.dual ⊗ A) ≅ e8Ins d ⊗ₘ 𝟙 (d.dual ⊗ A) :=
  whiskerRightIso (srcRegroup d.evDual d.dual (d.dual ⊗ A)) (rhoNestInv d (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (e8Ins d ⊗ₘ 𝟙 (d.dual ⊗ A)) (rhoCounit d (d.dual ⊗ A)) ≪≫ ρ_ _

/-- `regroupCounit25` as a square with the trivial letter. -/
abbrev μ₀25 (d : TwoDualizableData A) :
    e8InsOn d (d.dual ⊗ (d.dual ⊗ A)) ≫ rhoNestInv d (d.dual ⊗ A) ≅ 𝟙 _ ≫ (e8Ins d ⊗ₘ 𝟙 (d.dual ⊗ A)) :=
  regroupCounit25 d ≪≫ (λ_ _).symm

/-- The inner regroup as a square with the trivial letter. -/
abbrev ν₀25 (d : TwoDualizableData A) :
    (e8Ins d ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ rhoNest d (d.dual ⊗ A) ≅ 𝟙 _ ≫ e8InsOn d (d.dual ⊗ (d.dual ⊗ A)) :=
  (srcRegroup d.evDual d.dual (d.dual ⊗ A)).symm ≪≫ (λ_ _).symm

theorem e8RegroupInv_eq25 (d : TwoDualizableData A) : e8RegroupInv d (d.dual ⊗ A) = tlComp₂₂ A (μ₀25 d) := by
  simp only [e8RegroupInv, μ₀25, regroupCounit25, Iso.trans_assoc]

/-- The regroup followed by `e8RegroupInv`'s inner cell is the identity square, modulo the counit `Φ ⊙ Φ• ≅ U` (the
unit modification of the second prepended letter of the pre-crossing end). -/
theorem regroupCounit25_isModif (d : TwoDualizableData A) :
    IsModif (idNat (e8Ins d ⊗ₘ 𝟙 (d.dual ⊗ A))) (compNat (ν₀25 d) (μ₀25 d))
      (rhoCounit d (d.dual ⊗ A)).inv (λ_ (𝟙 _)).inv := by
  unfold IsModif
  simp only [compNat, idNat, μ₀25, ν₀25, regroupCounit25, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [← leftUnitor_comp_inv_assoc, ← leftUnitor_inv_naturality_assoc, inv_hom_whiskerRight_assoc,
    ← leftUnitor_inv_naturality_assoc, ← leftUnitor_inv_naturality_assoc, ← leftUnitor_inv_naturality_assoc,
    Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  bicategory

/-- The regroup square of the pre-crossing end (the source regrouped at the strand `A*`, under `U_A ⊗ −`). -/
abbrev νreg25 (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ (e8Ins d ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ rhoNest d (d.dual ⊗ A)) ≅
      𝟙 _ ≫ (𝟙 A ⊗ₘ e8InsOn d (d.dual ⊗ (d.dual ⊗ A))) :=
  (tlComp₁₂ A (srcRegroup d.evDual d.dual (d.dual ⊗ A))).symm ≪≫ (λ_ _).symm

/-- The unit `U ≅ (U_A ⊗ Φ) ⊙ (U_A ⊗ Φ•)` of the second prepended letter of the pre-crossing end. -/
abbrev ηρ25 (d : TwoDualizableData A) :
    𝟙 (A ⊗ ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (d.dual ⊗ A))) ≅
      (𝟙 A ⊗ₘ rhoNest d (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ rhoNestInv d (d.dual ⊗ A)) :=
  (tensorIdIso A _).symm ≪≫ tlWhisk A (rhoCounit d (d.dual ⊗ A)).symm ≪≫
    (tensorLeftComp A (rhoNest d (d.dual ⊗ A)) (rhoNestInv d (d.dual ⊗ A))).symm

/-- The trivial unit `U ≅ U ⊙ (U_A ⊗ U)` on the `g`-side of the second prepended letter (through the tensor). -/
abbrev ηg25 (d : TwoDualizableData A) :
    𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≅ 𝟙 _ ≫ (𝟙 A ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) :=
  (tensorIdIso A _).symm ≪≫ tlWhisk A (λ_ (𝟙 (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫
    (tensorLeftComp A (𝟙 _) (𝟙 _)).symm ≪≫ whiskerRightIso (tensorIdIso A _) (𝟙 A ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))

theorem regroupCounit25_lift_isModif (d : TwoDualizableData A) :
    IsModif (idNat (𝟙 A ⊗ₘ (e8Ins d ⊗ₘ 𝟙 (d.dual ⊗ A)))) (compNat (νreg25 d) (e8RegroupInv d (d.dual ⊗ A)))
      (ηρ25 d).hom (ηg25 d).hom := by
  have h₁ := IsModif.symm_iso (whiskerNatLeft_idNat_isModif A (e8Ins d ⊗ₘ 𝟙 (d.dual ⊗ A)))
  have h₂ := tlWhisk_isModif A (regroupCounit25_isModif d)
  have h₃ := IsModif.symm_iso (tensorLeftComp_whiskerNatLeft_isModif (ν₀25 d) (μ₀25 d) (𝟙 A))
  rw [← tlComp₂₂_eq_whiskerNatLeft A (ν₀25 d), ← tlComp₂₂_eq_whiskerNatLeft A (μ₀25 d)] at h₃
  have h₄ := IsModif.compNat_left (tlComp₂₂_lunitInv_isModif A (srcRegroup d.evDual d.dual (d.dual ⊗ A)).symm)
    (tlComp₂₂ A (μ₀25 d))
  rw [Iso.symm_symm_eq] at h₄
  have h := IsModif.trans' h₁ (IsModif.trans' h₂ (IsModif.trans' h₃ h₄))
  rw [e8RegroupInv_eq25]
  simp only [id_whiskerRight, Category.comp_id] at h
  convert h using 2 <;> simp only [ηρ25, ηg25, tensorIdIso, Iso.trans_hom, Iso.symm_hom] <;> rfl

/-- The un-nesting of the top `g`-edge of the pre-crossing end at level `A`: `U_A ⊗ (R• ⊙ (U ⊗ S))` on `A*` as the
top-level right insertion on `Z = A ⊗ A*` followed by `a_{A,A*,T}`, the trivial letter `U_A ⊗ U` after it. -/
abbrev εL1 (d : TwoDualizableData A) :
    𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)) ≅
      ((runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual)) ≫ assoc A d.dual (d.dual ⊗ A)) ≫
        𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) :=
  tlWhisk A (ρ_ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))).symm ≪≫
    (tensorLeftComp A (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)) (𝟙 _)).symm ≪≫
    whiskerRightIso (topInsertUnnest' A d.dual d.evDual ≪≫ (α_ _ _ _).symm) (𝟙 A ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≪≫
    whiskerLeftIso _ (tensorIdIso A _)

/-- The un-nesting of the top `fg`-edge: the right insertion nested in `A ⊗ (A* ⊗ (A ⊗ −))` as the top-level insertion
on `A ⊗ W` followed by `a_{A,W,T}` and `U_A ⊗ Φ`. -/
abbrev εL1' (d : TwoDualizableData A) :
    𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))) ≅
      ((runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual)) ≫
        assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ rhoNest d (d.dual ⊗ A)) :=
  tlWhisk A (srcNestRightIns d.dual A d.dual d.evDual).symm ≪≫
    (tensorLeftComp A (runitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual))
      (rhoNest d (d.dual ⊗ A))).symm ≪≫
    whiskerRightIso (topInsertUnnest' A (d.dual ⊗ (A ⊗ d.dual)) d.evDual ≪≫ (α_ _ _ _).symm)
      (𝟙 A ⊗ₘ rhoNest d (d.dual ⊗ A))

/-- **The pre-crossing end at level `A`**: the lift of the carry of the source past the right insertion on its strand
(`srcBottomPast S (R• ⊙ (U ⊗ S))` under `U_A ⊗ −`), un-nested on both `g`-edges, is the top-level carry of
`U_A ⊗ ins` past the right insertion on `Z`, the naturality of `a_{A,−,T}` at `ins`, and the regroup. -/
theorem L1A_isModif (d : TwoDualizableData A) :
    IsModif (tlComp₂₂ A (srcBottomPast d.evDual (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))).symm
      (compNat (compNat (srcBottomPastR d.evDual (ins25 d)) (assocNat (𝟙 A) (e8Ins d) (𝟙 (d.dual ⊗ A))))
        (νreg25 d)) (εL1' d).hom (εL1 d).hom := by
  rw [← tlComp₂₂_symm, srcBottomPast_rightIns_symm_eq,
    show ρ_ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)) = (ρ_ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))).symm.symm
      from (Iso.symm_symm_eq _).symm, tlComp₂₂_conj_letters]
  have h₀ := IsModif.of_conj (tlWhisk A (srcNestRightIns d.dual A d.dual d.evDual).symm)
    (tlWhisk A (ρ_ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))).symm)
    (tlComp₂₂ A (compNat (srcBottomPastR d.evDual (srcAt d.evDual d.dual)) (ν₀25 d)))
  have h₁ := IsModif.symm_iso (tensorLeftComp_whiskerNatLeft_isModif (srcBottomPastR d.evDual (srcAt d.evDual d.dual))
    (ν₀25 d) (𝟙 A))
  rw [← tlComp₂₂_eq_whiskerNatLeft A (compNat (srcBottomPastR d.evDual (srcAt d.evDual d.dual)) (ν₀25 d))] at h₁
  have h₂ := IsModif.compNat_left (IsModif.trans' (topInsertUnnest_isModif A (e8Ins d) d.evDual)
    (IsModif.compNat_reassoc_inv (runitInvNaturality (𝟙 A ⊗ₘ e8Ins d)) (blockInterchange (𝟙 A ⊗ₘ e8Ins d) d.evDual).symm
      (assocNat (𝟙 A) (e8Ins d) (𝟙 (d.dual ⊗ A))))) (whiskerNatLeft (𝟙 A) (ν₀25 d))
  have h₃ := IsModif.compNat_right (compNat (srcBottomPastR d.evDual (ins25 d)) (assocNat (𝟙 A) (e8Ins d) (𝟙 (d.dual ⊗ A))))
    (tlComp₂₂_lunitInv_isModif A (srcRegroup d.evDual d.dual (d.dual ⊗ A)).symm)
  rw [Iso.symm_symm_eq, tlComp₂₂_eq_whiskerNatLeft] at h₃
  have h := IsModif.trans' h₀ (IsModif.trans' h₁ (IsModif.trans' h₂ h₃))
  convert h using 2 <;> simp only [εL1, εL1', Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerLeft_id, Category.comp_id]

/-- The letter `U_A ⊗ (U_{A*} ⊗ U_Z)` as `U_R`. -/
abbrev κw25 (d : TwoDualizableData A) : 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≅ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) :=
  tlWhisk A (tensorIdIso d.dual (A ⊗ d.dual)) ≪≫ tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))

/-- The letter `U_A ⊗ (U_{A*} ⊗ U_{A⊗W})` as `U_{R^g}`. -/
abbrev κwf25 (d : TwoDualizableData A) :
    𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≅ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) :=
  tlWhisk A (tensorIdIso d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≪≫ tensorIdIso A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))

/-- The constructed slot event of the pre-crossing end at the grown letter `L1^g` (un-nesting form). -/
abbrev τ25L1c' (d : TwoDualizableData A) :=
    (whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual) ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ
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
    d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual))) ≪≫ (𝟙 d.dual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual)) ◁ᵢ (α_ (runitInv (d.dual ⊗ A ⊗
    d.dual ⊗ A ⊗ d.dual)) (𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual) (assoc d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual)
    (d.dual ⊗ A)) ≪≫ (topInsertUnnest' d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual) d.evDual).symm).symm) ≪≫ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ
    𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual)) ◁ᵢ (α_ (runitInv (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual ⊗ A ⊗
    d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual)) (assoc A (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A)) (𝟙 A ⊗ₘ assoc
    d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A)) ≪≫ unnestEdge A (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) d.evDual
    (assoc d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A))).symm) ≪≫ d.κwf25 ▷ᵢ (((runitInv (A ⊗ d.dual ⊗ A ⊗ d.dual
    ⊗ A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual)) ≫ assoc A (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗
    d.dual) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A)))

/-- The constructed slot event of the pre-crossing end at the letter `L1` (un-nesting form). -/
abbrev τ25L1c (d : TwoDualizableData A) :=
    (whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual) ((𝟙 A ⊗ₘ runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)) ◁ᵢ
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
    ⊗ₘ d.evDual))) ▷ᵢ 𝟙 ((A ⊗ d.dual) ⊗ d.dual ⊗ A) ≪≫ idNat (runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual)))
    ≪≫ (𝟙 d.dual ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ᵢ (α_ (runitInv (d.dual ⊗ A ⊗ d.dual)) (𝟙 (d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual)
    (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≪≫ (topInsertUnnest' d.dual (A ⊗ d.dual) d.evDual).symm).symm) ≪≫ (𝟙 A
    ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ᵢ (α_ (runitInv (A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ₘ
    d.evDual)) (assoc A (d.dual ⊗ A ⊗ d.dual) (d.dual ⊗ A)) (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≪≫
    unnestEdge A (d.dual ⊗ A ⊗ d.dual) d.evDual (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A))).symm) ≪≫ d.κw25 ▷ᵢ
    (((runitInv (A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual) ⊗ₘ d.evDual)) ≫ assoc A (d.dual ⊗ A ⊗
    d.dual) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)))

/-- The lifted identity square with the identity letters fixed is the identity square. -/
theorem σL1_eq (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ◁ᵢ d.κwf25.symm ≪≫
    tlComp₂₂ A (tlComp₂₂ d.dual (idNat d.ins25)) ≪≫ d.κw25 ▷ᵢ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ d.ins25) = idNat (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ins25 d)) := by
  rw [tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_eq_whiskerNatLeft]
  exact IsModif.conj_eq' (IsModif.trans' (tlWhisk_isModif A (whiskerNatLeft_idNat_isModif d.dual (ins25 d)))
    (whiskerNatLeft_idNat_isModif A (𝟙 d.dual ⊗ₘ ins25 d)))

/-- The pasted source squares of the two prepended letters, with the trivial letters fixed, are brick 4's `srcAcrossL1`. -/
theorem σ'L1_eq (d : TwoDualizableData A) :
    tlComp₂₂ A (tlComp₂₂ d.dual ((𝟙 A ⊗ₘ lunitInv (d.dual ⊗ d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫
    assoc d.dual A (d.dual ⊗ d.dual ⊗ A)) ◁ᵢ ((𝟙 A ⊗ₘ d.rhoNestInv (d.dual ⊗ A)) ◁ᵢ ρ_ (assocInv A (d.dual ⊗ A ⊗
    d.dual) (d.dual ⊗ A))).symm ≪≫ compNat (d.e8RegroupInv (d.dual ⊗ A)) (compNat (assocInvNat (𝟙 A) d.e8Ins (𝟙
    (d.dual ⊗ A))) (idNat (d.ins25 ⊗ₘ 𝟙 (d.dual ⊗ A)))) ≪≫ (tensorIdIso A (d.dual ⊗ d.dual ⊗ A) ▷ᵢ (assocInv A
    d.dual (d.dual ⊗ A) ≫ 𝟙 ((A ⊗ d.dual) ⊗ d.dual ⊗ A)) ≪≫ λ_ (assocInv A d.dual (d.dual ⊗ A) ≫ 𝟙 ((A ⊗ d.dual) ⊗
    d.dual ⊗ A)) ≪≫ ρ_ (assocInv A d.dual (d.dual ⊗ A))) ▷ᵢ (d.ins25 ⊗ₘ 𝟙 (d.dual ⊗ A)))) = srcAcrossL1 d (d.dual ⊗ A) := by
  rw [srcAcrossL1]
  congr 1
  congr 1
  rw [srcL1Inner]
  ext
  simp only [compNat, idNat, tensorIdIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- **The pre-crossing end (letter `L1`)** with the constructed slot events: the nested carry of the source past the
nested right insertion (`J₁`), brick 4's `srcAcrossL1`, and the swap `I25₀` of the `L2′` group. -/
theorem hex25L1c (d : TwoDualizableData A) :
    whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A
          (srcBottomPast d.evDual (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ rhoNestInv d (d.dual ⊗ A)) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)))) ≪≫
        squarePaste (idNat (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ins25 d))) (τ25L1c' d) =
      squarePaste (τ25L1c d) (srcAcrossL1 d (d.dual ⊗ A)) ≪≫
        whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (I25₀ d).symm := by
  have hA₀ := hex_idNat (srcBottomPastR d.evDual (ins25 d))
  have e₁ := swapTransport_compNat_unit (assocUnit A d.dual (d.dual ⊗ A)) (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))
    (assocNat (𝟙 A) (e8Ins d) (𝟙 (d.dual ⊗ A))) (assocInvNat (𝟙 A) (e8Ins d) (𝟙 (d.dual ⊗ A)))
    (assocUnit_isModif (𝟙 A) (e8Ins d) (𝟙 (d.dual ⊗ A))) (srcBottomPastR d.evDual (ins25 d))
  rw [← e₁] at hA₀
  have hA₁ := hex_shift_b _ _ _ _ hA₀
  rw [e₁] at hA₁
  have e₂ := swapTransport_compNat_unit (ηg25 d) (ηρ25 d) (νreg25 d) (e8RegroupInv d (d.dual ⊗ A))
    (regroupCounit25_lift_isModif d)
    (compNat (srcBottomPastR d.evDual (ins25 d)) (assocNat (𝟙 A) (e8Ins d) (𝟙 (d.dual ⊗ A))))
  rw [← e₂] at hA₁
  have hA₂ := hex_shift_b _ _ _ _ hA₁
  have hA₃ := hex_conj_events' (εL1 d) (Iso.refl _) (εL1' d) (Iso.refl _) hA₂
  rw [← IsModif.conj_eq (L1A_isModif d)] at hA₃
  simp only [whiskerLeftIso_refl', whiskerRightIso_refl', Iso.refl_symm, Iso.trans_refl, Iso.refl_trans] at hA₃
  have hA₄ := hex_conj_letters (Iso.refl (𝟙 (A ⊗ d.dual))) (Iso.refl (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))
    (whiskerRightIso (tensorIdIso A (d.dual ⊗ (d.dual ⊗ A))) _ ≪≫ λ_ _ ≪≫ ρ_ (assocInv A d.dual (d.dual ⊗ A)))
    (whiskerLeftIso (𝟙 A ⊗ₘ rhoNestInv d (d.dual ⊗ A)) (ρ_ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)))) hA₃
  simp only [whiskerLeftIso_refl', whiskerRightIso_refl', Iso.refl_symm, Iso.trans_refl, Iso.refl_trans] at hA₄
  have hB₀ := tlComp₂₂_squarePaste_comm d.dual hA₄
  have hB₁ := hex_conj_events' (Iso.refl _) (α_ _ _ _ ≪≫ (topInsertUnnest' d.dual (A ⊗ d.dual) d.evDual).symm)
    (Iso.refl _) (α_ _ _ _ ≪≫ (topInsertUnnest' d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.evDual).symm) hB₀
  rw [topInsertUnnest_conj] at hB₁
  simp only [whiskerLeftIso_refl', whiskerRightIso_refl', Iso.refl_symm, Iso.trans_refl, Iso.refl_trans] at hB₁
  have hC₀ := tlComp₂₂_squarePaste_comm A hB₁
  have hC₁ := hex_conj_events' (Iso.refl _)
    (α_ _ _ _ ≪≫ unnestEdge A (d.dual ⊗ (A ⊗ d.dual)) d.evDual (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A))) (Iso.refl _)
    (α_ _ _ _ ≪≫ unnestEdge A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) d.evDual
      (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) hC₀
  rw [tlComp₂₂_srcBottomPastR_conj] at hC₁
  simp only [whiskerLeftIso_refl', whiskerRightIso_refl', Iso.refl_symm, Iso.trans_refl, Iso.refl_trans] at hC₁
  have hC₂ := hex_conj_letters (κw25 d) (κwf25 d) (Iso.refl _) (Iso.refl _) hC₁
  simp only [whiskerLeftIso_refl', whiskerRightIso_refl', Iso.refl_symm, Iso.trans_refl, Iso.refl_trans,
    tlComp₂₂_symm, Iso.symm_symm_eq] at hC₂
  rw [σL1_eq, σ'L1_eq] at hC₂
  exact hC₂



/-- The pasted W₃-side slot event of the block: the five groups' slot events pasted along the letters, the letters
re-associated to `w25₃` and the generated word `w25₇`. -/
abbrev τ25c (d : TwoDualizableData A) :=
  whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))))
      (⊗𝟙 : _ ≅ w25₇ d).symm ≪≫
    compNat (compNat (compNat (compNat (τ25L1c d) (τ25₂ d))
      (srcBottomPastR d.evDual (braid (A ⊗ d.dual) (A ⊗ d.dual))).symm) (τ25₆ d)) (τ25ρc d) ≪≫
    whiskerRightIso (⊗𝟙 : _ ≅ w25₃ d) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))))

/-- The pasted W₇-side (grown) slot event of the block. -/
abbrev τ25c' (d : TwoDualizableData A) :=
  whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))))))
      (⊗𝟙 : _ ≅ w25₇g d).symm ≪≫
    compNat (compNat (compNat (compNat (τ25L1c' d) (τ25₂' d))
      (srcBottomPastR d.evDual (braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm) (τ25₆' d)) (τ25ρc' d) ≪≫
    whiskerRightIso (⊗𝟙 : _ ≅ w25₃g d)
      (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))))))

set_option format.width 100000 in
/-- **The hexagon of block (25, 1) at the level of `R`** with the pasted slot events. -/
theorem hexR_c (d : TwoDualizableData A) (M N P : A ⟶ A) :
    whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A
          (srcBottomPast d.evDual (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))))) (w25₇g d) ≪≫
        squarePaste (g1eASrcAcross1 d M N P).symm (τ25c' d) =
      squarePaste (τ25c d) (g1eASrcAcross4 d M N P).symm ≪≫
        whiskerLeftIso (w25₃ d) (J25₂ d) := by
  have h₁ := hex25L1c d
  rw [← Iso.symm_symm_eq (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A
    (srcBottomPast d.evDual (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))] at h₁
  have h₅ := hex25ρc d
  rw [← Iso.symm_symm_eq (J25₂ d)] at h₅
  have h₁₂ := squarePaste_hcomp_conj _ _ _ _ _ _ _ _ _ _ _ h₁ (hex25L2 d)
  have h₁₄ := squarePaste_hcomp_conj _ _ _ _ _ _ _ _ _ _ _ h₁₂ (hex25L4 d)
  have h₁₆ := squarePaste_hcomp_conj _ _ _ _ _ _ _ _ _ _ _ h₁₄ (hex25L6 d)
  have h₁₇ := squarePaste_hcomp_conj _ _ _ _ _ _ _ _ _ _ _ h₁₆ h₅
  have hL := hex_conj_letters (⊗𝟙 : _ ≅ w25₃ d) (⊗𝟙 : _ ≅ w25₃g d) (⊗𝟙 : _ ≅ w25₇ d) (⊗𝟙 : _ ≅ w25₇g d) h₁₇
  clear h₁ h₅ h₁₂ h₁₄ h₁₆ h₁₇
  rw [g1eASrcAcross1_symm_eq', g1eASrcAcross4_symm_eq, srcAcrossTree4]
  convert hL using 3
  · exact (Iso.symm_symm_eq _).symm
  · ext
    simp only [compNat, idNat, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
      whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc,
      whiskerLeft_comp, comp_whiskerRight]
    bicategory
  · rfl
  · rfl
  · ext
    simp only [compNat, pentTgtNat, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
      Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc,
      whiskerLeft_comp, comp_whiskerRight]
    bicategory
  · exact (Iso.symm_symm_eq _).symm

end

end Cattrace.TwoDualizableData
