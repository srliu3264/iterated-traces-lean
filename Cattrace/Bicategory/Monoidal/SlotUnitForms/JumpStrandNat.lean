import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpNaturality
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpen
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Fuse

/-!
# The jump under a strand is natural in the stacked strand (R1)

`jumpUnderStrand w T S` (`Jump.lean`) is the slot's jump of the pair's source `S`, inserted at depth 2 below the
stacking `T`, under the strand `w`. This file proves that it is natural in `T`: a letter `a : T ⟶ T'` on the stacked
strand passes `U_w ⊗ ins_T S` before the jump (`srcBottomPast` under `w`) and `ins_{w ⊗ T} S ⊙ ⟦Z ▷ w⟧ ⊗ T` after it
(`srcBottomPast S (U_w ⊗ a)`, then the naturality of the crossing `crossUnder_natural`), the two jumps forming a
modification between these squares (`jumpUnderStrand_isModif`, the statement R1 of JumpBundle v2's reduction of
L1'' / L1''(T)).

Route: `jumpUnderStrand_eq_core` (JumpNaturality) writes the jump as the three letters of `U_w ⊗ ins_T S`
(`tensorLeftComp₃`) followed by `jumpUnderStrandCore`; the core is natural factor by factor
(`middleTwoUnitorRev'_isModif`, `assocNat_mid_rest_isModif`, the whiskered jump `trComp₂₃_isModif`,
`lunitInvTensor_isModif`, `assocInvNat_rest_isModif`, `tensorIdRight_isModif`), the `IsModif` calculus of
`ComponentModification`/`Hex25Unit` pasting the factors; `slotKappa_kappaInv_isModif` (Fuse) inserts the unit of
`a_{z₁,z₂,w ⊗ T}` that `crossUnder_natural` carries.

Consumers: JumpBundle v2 (L1'', L1''(T) via `xiR_transport`), G4's generic shapes `hsNat_jump_swap_3/_4` (through G2).
Author: G3. Source: the paper's Jumps 6 and 14 (γ₁ on the stacked word), naturality of the slot's jump in the stacking.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

noncomputable section

section JumpStrandNat

variable {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

/-- The crossing `⟦Z ▷ w⟧ ⊗ T` is natural in the stacked strand `T`: a letter `a : T ⟶ T'` passes `a•`, `a•`,
`b_{Z,w} ⊗ U_T`, `a` and `U_w ⊗ a_{z₁,z₂,T}` (`slotKappaInv`, `slotKappaInv`, `blockInterchange`, `slotKappa`,
`U_w ⊗ slotKappa`). -/
def crossUnder_natural (w : B) {T T' : B} (a : T ⟶ T') :
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w ⊗ₘ a))) ≫ crossUnder z₁ z₂ w T' ≅
      crossUnder z₁ z₂ w T ≫ (𝟙 w ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ a))) :=
  compNat (slotKappaInv z₁ z₂ (𝟙 w ⊗ₘ a)) (compNat (slotKappaInv (z₁ ⊗ z₂) w a)
    (compNat (blockInterchange (braid (z₁ ⊗ z₂) w) a) (compNat (slotKappa w (z₁ ⊗ z₂) a)
      (tlComp₂₂ w (slotKappa z₁ z₂ a)))))

omit [SyllepticMonoidalBicategory B] in
/-- A 2-cell is a modification between the identity squares `𝟙 ≫ f ≅ f ≫ 𝟙` (unitor naturality). -/
theorem IsModif.idNat_symm_cell {P Q : B} {f g : P ⟶ Q} (θ : f ⟶ g) :
    IsModif (idNat f).symm (idNat g).symm θ θ := by
  unfold IsModif
  simp only [Iso.symm_hom, idNat_inv]
  bicategory

/-- `blockInterchange g f` is `whiskerNatRight` of the identity square of `g`. -/
theorem blockInterchange_eq_whiskerNatRight {X X' Y Y' : B} (g : X ⟶ X') (f : Y ⟶ Y') :
    blockInterchange g f = whiskerNatRight (idNat g).symm f := by
  rw [blockInterchange_eq_postNat_idNat, whiskerNatRight_eq_postNat]; rfl

/-- `blockInterchange f a` is natural in the first letter: a 2-cell `θ : f ⟶ g` whiskered by `U_T` passes. -/
theorem blockInterchange_isModif {X X' : B} {f g : X ⟶ X'} (θ : f ⟶ g) {T T' : B} (a : T ⟶ T') :
    IsModif (blockInterchange f a) (blockInterchange g a)
      ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 T'))) ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 T))) := by
  rw [blockInterchange_eq_whiskerNatRight, blockInterchange_eq_whiskerNatRight]
  exact whiskerNatRight_isModif (IsModif.idNat_symm_cell θ) a

/-- `trComp₂₃ h W` (a 2→3 cell whiskered by `U_W`) is natural in `W`: the `blockInterchange` squares of the letters. -/
theorem trComp₂₃_isModif {Y Z Z₁' Z₂' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z₁'} {b' : Z₁' ⟶ Z₂'} {c' : Z₂' ⟶ V}
    (h : a ≫ b ≅ a' ≫ b' ≫ c') {W W' : B} (k : W ⟶ W') :
    IsModif (compNat (blockInterchange a k) (blockInterchange b k))
      (compNat (blockInterchange a' k) (compNat (blockInterchange b' k) (blockInterchange c' k)))
      (trComp₂₃ h W').hom (trComp₂₃ h W).hom := by
  have h₁ := tensorRightComp_isModif a b k
  have h₂ := blockInterchange_isModif h.hom k
  have h₃ : IsModif (compNat (blockInterchange a' k) (compNat (blockInterchange b' k) (blockInterchange c' k)))
      (blockInterchange (a' ≫ b' ≫ c') k) (tensorRightComp₃ a' b' c' W').hom (tensorRightComp₃ a' b' c' W).hom := by
    have h₄ := IsModif.compNat_right (blockInterchange a' k) (tensorRightComp_isModif b' c' k)
    have h₅ := tensorRightComp_isModif a' (b' ≫ c') k
    refine IsModif.congr_cell (IsModif.trans' h₄ h₅) ?_ ?_ <;>
      simp only [tensorRightComp₃, Iso.trans_hom, whiskerLeftIso_hom]
  refine IsModif.congr_cell (IsModif.trans' h₁ (IsModif.trans' h₂ (IsModif.symm_iso h₃))) ?_ ?_ <;>
    simp only [trComp₂₃, trWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]

/-- **The core of the jump is natural in the stacked strand**: along `a : T ⟶ T'`, `jumpUnderStrandCore w T' S` and
`jumpUnderStrandCore w T S` are a modification from the squares of the two letters `U_w ⊗ L•_T`, `U_w ⊗ (S ⊗ U_T)` to
the squares of the five letters of the core's target. Factor by factor: `middleTwoUnitorRev'_isModif`,
`assocNat_mid_rest_isModif`, `trComp₂₃_isModif` (the whiskered jump), `lunitInvTensor_isModif`,
`assocInvNat_rest_isModif`, `tensorIdRight_isModif`, with `IsModif.associator` between. -/
theorem jumpCore_isModif (w : B) {T T' : B} (a : T ⟶ T') :
    IsModif (compNat (whiskerNatLeft (𝟙 w) (lunitInvNaturality a)) (whiskerNatLeft (𝟙 w) (blockInterchange S a)))
      (compNat (compNat (lunitInvNaturality (𝟙 w ⊗ₘ a)) (blockInterchange S (𝟙 w ⊗ₘ a)))
        (compNat (slotKappaInv (z₁ ⊗ z₂) w a)
          (compNat (blockInterchange (braid (z₁ ⊗ z₂) w) a) (slotKappa w (z₁ ⊗ z₂) a))))
      (jumpUnderStrandCore w T' S).hom (jumpUnderStrandCore w T S).hom := by
  -- c1: the middle unitor, whiskered right by the second letter
  have c1 := IsModif.whiskerRight (middleTwoUnitorRev'_isModif w a) (whiskerNatLeft (𝟙 w) (blockInterchange S a))
  have r1 := IsModif.associator (blockInterchange (runitInv w) a) (slotKappa w (unitObj B) a)
    (whiskerNatLeft (𝟙 w) (blockInterchange S a))
  -- c2: the associator letter under `runitInv w ⊗ U_T`
  have c2 := IsModif.whiskerLeft (blockInterchange (runitInv w) a)
    (IsModif.symm (θ := assocNat (𝟙 w) S (𝟙 T')) (θ' := assocNat (𝟙 w) S (𝟙 T)) (assocNat_mid_rest_isModif w S a))
  have r2 := IsModif.associator_inv (blockInterchange (runitInv w) a) (blockInterchange (𝟙 w ⊗ₘ S) a)
    (slotKappa w (z₁ ⊗ z₂) a)
  -- c3: the whiskered jump, right-whiskered by `assoc w Z T`
  have c3 := IsModif.whiskerRight (trComp₂₃_isModif (jumpUnderCell w S) a) (slotKappa w (z₁ ⊗ z₂) a)
  have r3 := IsModif.associator (blockInterchange (lunitInv w) a)
    (compNat (blockInterchange (S ⊗ₘ 𝟙 w) a) (blockInterchange (braid (z₁ ⊗ z₂) w) a)) (slotKappa w (z₁ ⊗ z₂) a)
  -- c4: Stay's lambda
  have c4 := IsModif.whiskerRight (lunitInvTensor_isModif w a)
    (compNat (compNat (blockInterchange (S ⊗ₘ 𝟙 w) a) (blockInterchange (braid (z₁ ⊗ z₂) w) a))
      (slotKappa w (z₁ ⊗ z₂) a))
  have r4 := IsModif.associator (lunitInvNaturality (𝟙 w ⊗ₘ a)) (slotKappaInv (unitObj B) w a)
    (compNat (compNat (blockInterchange (S ⊗ₘ 𝟙 w) a) (blockInterchange (braid (z₁ ⊗ z₂) w) a))
      (slotKappa w (z₁ ⊗ z₂) a))
  -- c5: `a•` of `S` and the unit constraint, under `lunitInv (w ⊗ T)`
  have c5a := IsModif.symm (θ := assocInvNat S (𝟙 w) (𝟙 T')) (θ' := assocInvNat S (𝟙 w) (𝟙 T))
    (assocInvNat_rest_isModif S w a)
  have c5b := IsModif.whiskerRight (tensorIdRight_isModif S w a) (slotKappaInv (z₁ ⊗ z₂) w a)
  have r5 := IsModif.whiskerLeft (lunitInvNaturality (𝟙 w ⊗ₘ a)) (IsModif.whiskerLeft (slotKappaInv (unitObj B) w a)
    (IsModif.associator (blockInterchange (S ⊗ₘ 𝟙 w) a) (blockInterchange (braid (z₁ ⊗ z₂) w) a)
      (slotKappa w (z₁ ⊗ z₂) a)))
  have r6 := IsModif.whiskerLeft (lunitInvNaturality (𝟙 w ⊗ₘ a)) (IsModif.associator_inv (slotKappaInv (unitObj B) w a)
    (blockInterchange (S ⊗ₘ 𝟙 w) a) (compNat (blockInterchange (braid (z₁ ⊗ z₂) w) a) (slotKappa w (z₁ ⊗ z₂) a)))
  have c5 := IsModif.whiskerLeft (lunitInvNaturality (𝟙 w ⊗ₘ a)) (IsModif.whiskerRight (IsModif.trans' c5a c5b)
    (compNat (blockInterchange (braid (z₁ ⊗ z₂) w) a) (slotKappa w (z₁ ⊗ z₂) a)))
  have r7 := IsModif.whiskerLeft (lunitInvNaturality (𝟙 w ⊗ₘ a)) (IsModif.associator (blockInterchange S (𝟙 w ⊗ₘ a))
    (slotKappaInv (z₁ ⊗ z₂) w a) (compNat (blockInterchange (braid (z₁ ⊗ z₂) w) a) (slotKappa w (z₁ ⊗ z₂) a)))
  have r8 := IsModif.associator_inv (lunitInvNaturality (𝟙 w ⊗ₘ a)) (blockInterchange S (𝟙 w ⊗ₘ a))
    (compNat (slotKappaInv (z₁ ⊗ z₂) w a)
      (compNat (blockInterchange (braid (z₁ ⊗ z₂) w) a) (slotKappa w (z₁ ⊗ z₂) a)))
  have total := IsModif.trans' c1 (IsModif.trans' r1 (IsModif.trans' c2 (IsModif.trans' r2 (IsModif.trans' c3
    (IsModif.trans' r3 (IsModif.trans' c4 (IsModif.trans' r4 (IsModif.trans' r5 (IsModif.trans' r6
      (IsModif.trans' c5 (IsModif.trans' r7 r8)))))))))))
  refine IsModif.congr_cell total ?_ ?_ <;>
  · rw [trComp₂₃_jumpUnderCell]
    simp only [jumpUnderStrandCore, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight,
      Category.comp_id, Category.id_comp, Category.assoc]
    bicategory
/-- **(R1) The jump under `w` is natural in the stacked strand.** A letter `a : T ⟶ T'` on the strand passes
`U_w ⊗ ins_T S` before the jump (`srcBottomPast` under `w`) and `ins_{w⊗T} S ⊙ ⟦Z ▷ w⟧ ⊗ T` after it
(`srcBottomPast S (U_w ⊗ a)`, then `crossUnder_natural`): the two jumps are a modification between these squares.
Route: `jumpUnderStrand_eq` writes the jump as `tensorLeftComp₃⁻¹`, `middleTwoUnitorRev' w T ▷ _`, `(ρ⁻¹_w ⊗ U_T) ◁ _`,
the `trComp₂₃ (jumpUnderCell w S) T`-pieces and pentagons; each is natural in `T` (`whiskerNatRight`,
`blockInterchange`, `assocNat` naturality, `whisker_exchange` for the pieces that do not touch `T`); alternatively
G2's `jumpOf_isModif` once landed. -/
theorem jumpUnderStrand_isModif (w : B) {T T' : B} (a : T ⟶ T') :
    IsModif (tlComp₂₂ w (srcBottomPast S a))
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S (𝟙 w ⊗ₘ a)) (crossUnder z₁ z₂ w T') ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (srcIns (w ⊗ T) S) (crossUnder_natural w a) ≪≫ (α_ _ _ _).symm)
      (jumpUnderStrand w T' S).hom (jumpUnderStrand w T S).hom := by
  show IsModif _ (compNat (srcBottomPast S (𝟙 w ⊗ₘ a)) (crossUnder_natural w a)) _ _
  rw [srcBottomPast_eq_compNat S (𝟙 w ⊗ₘ a), tlComp₂₂_eq_whiskerNatLeft, srcBottomPast_eq_compNat S a]
  unfold crossUnder_natural
  rw [tlComp₂₂_eq_whiskerNatLeft]
  -- the three letters of `U_w ⊗ ins_T S`
  have s1 := IsModif.symm (θ := tensorLeftComp₃ w (lunitInv T') (S ⊗ₘ 𝟙 T') (assoc z₁ z₂ T'))
    (θ' := tensorLeftComp₃ w (lunitInv T) (S ⊗ₘ 𝟙 T) (assoc z₁ z₂ T))
    (tensorLeftComp₃_isModif w (lunitInvNaturality a) (blockInterchange S a) (slotKappa z₁ z₂ a))
  have s2 := IsModif.associator_inv (whiskerNatLeft (𝟙 w) (lunitInvNaturality a))
    (whiskerNatLeft (𝟙 w) (blockInterchange S a)) (whiskerNatLeft (𝟙 w) (slotKappa z₁ z₂ a))
  -- the core, whiskered by the idle last letter
  have s3 := IsModif.whiskerRight (jumpCore_isModif S w a) (whiskerNatLeft (𝟙 w) (slotKappa z₁ z₂ a))
  -- reassociate the five letters of the core's target with the idle letter
  have s4 := IsModif.associator (compNat (lunitInvNaturality (𝟙 w ⊗ₘ a)) (blockInterchange S (𝟙 w ⊗ₘ a)))
    (compNat (slotKappaInv (z₁ ⊗ z₂) w a)
      (compNat (blockInterchange (braid (z₁ ⊗ z₂) w) a) (slotKappa w (z₁ ⊗ z₂) a)))
    (whiskerNatLeft (𝟙 w) (slotKappa z₁ z₂ a))
  have s5 := IsModif.whiskerLeft (compNat (lunitInvNaturality (𝟙 w ⊗ₘ a)) (blockInterchange S (𝟙 w ⊗ₘ a)))
    (IsModif.associator (slotKappaInv (z₁ ⊗ z₂) w a)
      (compNat (blockInterchange (braid (z₁ ⊗ z₂) w) a) (slotKappa w (z₁ ⊗ z₂) a))
      (whiskerNatLeft (𝟙 w) (slotKappa z₁ z₂ a)))
  have s6 := IsModif.whiskerLeft (compNat (lunitInvNaturality (𝟙 w ⊗ₘ a)) (blockInterchange S (𝟙 w ⊗ₘ a)))
    (IsModif.whiskerLeft (slotKappaInv (z₁ ⊗ z₂) w a)
      (IsModif.associator (blockInterchange (braid (z₁ ⊗ z₂) w) a) (slotKappa w (z₁ ⊗ z₂) a)
        (whiskerNatLeft (𝟙 w) (slotKappa z₁ z₂ a))))
  -- insert the unit of `a_{z₁,z₂,w⊗T}`
  have s7 := IsModif.whiskerLeft (compNat (lunitInvNaturality (𝟙 w ⊗ₘ a)) (blockInterchange S (𝟙 w ⊗ₘ a)))
    (IsModif.symm (θ := λ_ _) (θ' := λ_ _) (IsModif.leftUnitor (compNat (slotKappaInv (z₁ ⊗ z₂) w a)
      (compNat (blockInterchange (braid (z₁ ⊗ z₂) w) a)
        (compNat (slotKappa w (z₁ ⊗ z₂) a) (whiskerNatLeft (𝟙 w) (slotKappa z₁ z₂ a)))))))
  have s8 := IsModif.whiskerLeft (compNat (lunitInvNaturality (𝟙 w ⊗ₘ a)) (blockInterchange S (𝟙 w ⊗ₘ a)))
    (IsModif.whiskerRight (IsModif.symm (θ := (assocUnit z₁ z₂ (w ⊗ T')).symm)
      (θ' := (assocUnit z₁ z₂ (w ⊗ T)).symm) (slotKappa_kappaInv_isModif z₁ z₂ (𝟙 w ⊗ₘ a)))
      (compNat (slotKappaInv (z₁ ⊗ z₂) w a) (compNat (blockInterchange (braid (z₁ ⊗ z₂) w) a)
        (compNat (slotKappa w (z₁ ⊗ z₂) a) (whiskerNatLeft (𝟙 w) (slotKappa z₁ z₂ a))))))
  -- reassociate to the two squares of the statement
  have s9 := IsModif.whiskerLeft (compNat (lunitInvNaturality (𝟙 w ⊗ₘ a)) (blockInterchange S (𝟙 w ⊗ₘ a)))
    (IsModif.associator (slotKappa z₁ z₂ (𝟙 w ⊗ₘ a)) (slotKappaInv z₁ z₂ (𝟙 w ⊗ₘ a))
      (compNat (slotKappaInv (z₁ ⊗ z₂) w a) (compNat (blockInterchange (braid (z₁ ⊗ z₂) w) a)
        (compNat (slotKappa w (z₁ ⊗ z₂) a) (whiskerNatLeft (𝟙 w) (slotKappa z₁ z₂ a))))))
  have s10 := IsModif.associator_inv (compNat (lunitInvNaturality (𝟙 w ⊗ₘ a)) (blockInterchange S (𝟙 w ⊗ₘ a)))
    (slotKappa z₁ z₂ (𝟙 w ⊗ₘ a))
    (compNat (slotKappaInv z₁ z₂ (𝟙 w ⊗ₘ a)) (compNat (slotKappaInv (z₁ ⊗ z₂) w a)
      (compNat (blockInterchange (braid (z₁ ⊗ z₂) w) a)
        (compNat (slotKappa w (z₁ ⊗ z₂) a) (whiskerNatLeft (𝟙 w) (slotKappa z₁ z₂ a))))))
  have s11 := IsModif.whiskerRight (IsModif.associator (lunitInvNaturality (𝟙 w ⊗ₘ a))
    (blockInterchange S (𝟙 w ⊗ₘ a)) (slotKappa z₁ z₂ (𝟙 w ⊗ₘ a)))
    (compNat (slotKappaInv z₁ z₂ (𝟙 w ⊗ₘ a)) (compNat (slotKappaInv (z₁ ⊗ z₂) w a)
      (compNat (blockInterchange (braid (z₁ ⊗ z₂) w) a)
        (compNat (slotKappa w (z₁ ⊗ z₂) a) (whiskerNatLeft (𝟙 w) (slotKappa z₁ z₂ a))))))
  have total := IsModif.trans' s1 (IsModif.trans' s2 (IsModif.trans' s3 (IsModif.trans' s4 (IsModif.trans' s5
    (IsModif.trans' s6 (IsModif.trans' s7 (IsModif.trans' s8 (IsModif.trans' s9 (IsModif.trans' s10 s11)))))))))
  refine IsModif.congr_cell total ?_ ?_ <;>
  · rw [jumpUnderStrand_eq_core]
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      whiskerLeft_comp, id_whiskerRight, Category.comp_id, Category.id_comp,
      Category.assoc]
    bicategory

end JumpStrandNat

end

end BraidedMonoidalBicategory
end Cattrace
