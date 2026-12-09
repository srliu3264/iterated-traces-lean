import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiCore
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiStackBookkeeping
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNat

/-!
# The suffix of the crossing side of L1''₁(T) (XT-1) — a G2 part of the stacked Ξ-stretch core

The first of the two G2 parts of the proof of `jumpsUnderSource_eq_srcAcrossT₁` (G3's statement, `SlotUnitForms/JumpXiCore`;
the complete proof file is `lean/.sandbox/G2/G3handoff/xicoreT/JumpXiCoreT_G2.lean`, split for the 60 s limit). Contents:
the one-strand regroup is natural in the rest (`insOneRegroupCore_isModif_rest`, `insOneRegroup_isModif_rest`); the regroup
blocks of the event (`regroupT`, `regroupAiT`) and the naturality square of the bundle crossing (`natSqT`); κB in the brick's
form (`insOneOmega_eq`); the generic helpers `tlComp₂₂_assoc'` (the sylleptic restatement of G3's `tlComp₂₂_assoc`),
`whiskerNatLeft_compNat_hom`, `kappaC_hom`; and **XT-1 `crossSuffixT_eq`** (frozen statement of
`xicoreT/JumpXiCoreT_stmt.lean` v2, md5 0462c0b67e6eb8f67341e54abe28219c, verbatim). The section-local notations are those of
the frozen file (`aZ ↦ aZ₀`, `xa ↦ xa₀` renamed in G2's code only). Author: G2 (2026-10-26).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

noncomputable section

section OneStrand

variable {v : B} (E : unitObj B ⟶ v)

/-! ### The one-strand regroup is natural in the rest (the one-strand twin of `srcRegroup_isModif_rest`) -/

/-- **The core of the one-strand regroup is natural in the rest**: along `t : T ⟶ T'`, `insOneRegroupCore E r T'` and
`insOneRegroupCore E r T` are a modification from the carry of the insertion past `U_r ⊗ t` pasted with `κ•_{v,r}`
to the block interchange of `ins_r E ⊗ U` with `t` (factor by factor: `tensorRightComp_inv_isModif`,
`lunitInvTensor_isModif`, `assocInvNat_rest_isModif`, `tensorIdRight_isModif`). -/
theorem insOneRegroupCore_isModif_rest (r : B) {T T' : B} (t : T ⟶ T') :
    IsModif (compNat (insOneBottomPast E (𝟙 r ⊗ₘ t)) (slotKappaInv v r t)) (blockInterchange (insOne E r) t)
      (insOneRegroupCore E r T').hom (insOneRegroupCore E r T).hom := by
  unfold insOneRegroupCore insOneBottomPast
  simp only [Iso.symm_hom]
  refine IsModif.symm ?_
  refine IsModif.bicategoricalIsoComp (tensorRightComp_inv_isModif (lunitInv r) (E ⊗ₘ 𝟙 r) t) ?_
    (IsModif.bicategoricalIsoComp ((lunitInvTensor_isModif r t).whiskerRight (blockInterchange (E ⊗ₘ 𝟙 r) t)) ?_
    (IsModif.bicategoricalIsoComp
      (((assocInvNat_rest_isModif E r t).symm).whiskerLeft (lunitInvNaturality (𝟙 r ⊗ₘ t))) ?_
    (IsModif.bicategoricalIsoComp
      (((tensorIdRight_isModif E r t).whiskerRight (slotKappaInv v r t)).whiskerLeft (lunitInvNaturality (𝟙 r ⊗ₘ t))) ?_
      (IsModif.id _))))
  all_goals
    unfold IsModif
    simp only [compNat_hom]
    bicategory

/-- **The one-strand regroup is natural in the rest**: along `t : T ⟶ T'`, `insOneRegroup E r T'` and `insOneRegroup E r T`
are a modification from the carry of the insertion past `U_r ⊗ t` to the block interchange of `ins_r E ⊗ U` with `t` pasted
with `κ_{v,r}` (the counit of `a_{v,r,·}` and `insOneRegroupCore_isModif_rest`). -/
theorem insOneRegroup_isModif_rest (r : B) {T T' : B} (t : T ⟶ T') :
    IsModif (insOneBottomPast E (𝟙 r ⊗ₘ t)) (compNat (blockInterchange (insOne E r) t) (slotKappa v r t))
      (insOneRegroup E r T').hom (insOneRegroup E r T).hom := by
  have hc : IsModif (idNat (𝟙 v ⊗ₘ (𝟙 r ⊗ₘ t))) (compNat (slotKappaInv v r t) (slotKappa v r t))
      (assocCounit v r T').inv (assocCounit v r T).inv := by
    have h := IsModif.symm (θ := assocCounit v r T') (θ' := assocCounit v r T) (assocCounit_isModif (𝟙 v) (𝟙 r) t)
    rwa [← slotKappaInv_kappa] at h
  have s1 := IsModif.rightUnitor_inv (insOneBottomPast E (𝟙 r ⊗ₘ t))
  have s2 := IsModif.whiskerLeft (insOneBottomPast E (𝟙 r ⊗ₘ t)) hc
  have s3 := IsModif.associator_inv (insOneBottomPast E (𝟙 r ⊗ₘ t)) (slotKappaInv v r t) (slotKappa v r t)
  have s4 := IsModif.whiskerRight (insOneRegroupCore_isModif_rest E r t) (slotKappa v r t)
  refine IsModif.congr_cell (IsModif.trans' s1 (IsModif.trans' s2 (IsModif.trans' s3 s4))) ?_ ?_ <;>
    simp only [insOneRegroup, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]

end OneStrand

section XiCoreTAssembly

variable {v : B} (E : unitObj B ⟶ v) (w₁ w₄ : B) (Tw : Obj B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

local notation "T" => Tw.eval
local notation "zZ" => (z₁ ⊗ z₂)
local notation "GT" => (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ Tw.eval))
local notation "GT'" => (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ Tw.eval))))
local notation "G₁" => (𝟙 w₁ ⊗ₘ insOne E w₄)
local notation "sIWT" => (srcIns (w₁ ⊗ (w₄ ⊗ Tw.eval)) S)
local notation "sIW'" => (srcIns (w₁ ⊗ (v ⊗ (w₄ ⊗ Tw.eval))) S)
local notation "cB₃T" => (crossBlock₃T z₁ z₂ w₁ v w₄ Tw.eval)
local notation "jusW" => (jumpUnderStrand (w₁ ⊗ w₄) Tw.eval S)
local notation "sABOT" => (srcAcrossBlockOneT E w₁ w₄ Tw.eval)

local notation "Z'" => (z₁ ⊗ (z₂ ⊗ Tw.eval))
local notation "aT" => (assoc w₁ w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval)))
local notation "aT'" => (assoc w₁ (v ⊗ w₄) (z₁ ⊗ (z₂ ⊗ Tw.eval)))
local notation "aiT" => (assocInv w₁ w₄ Tw.eval)
local notation "aiT'" => (assocInv w₁ (v ⊗ w₄) Tw.eval)
local notation "aiV" => (assocInv v w₄ Tw.eval)
local notation "aV'" => (assoc v w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval)))
local notation "g₄" => (insOne E w₄)
local notation "GZ'" => ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 (z₁ ⊗ (z₂ ⊗ Tw.eval)))
local notation "GTT" => ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 Tw.eval)
local notation "sIWb" => (srcIns ((w₁ ⊗ w₄) ⊗ Tw.eval) S)
local notation "sIWb'" => (srcIns ((w₁ ⊗ (v ⊗ w₄)) ⊗ Tw.eval) S)
local notation "sIWm" => (srcIns (w₁ ⊗ ((v ⊗ w₄) ⊗ Tw.eval)) S)
local notation "cUb" => (crossUnder z₁ z₂ (w₁ ⊗ w₄) Tw.eval)
local notation "cUb'" => (crossUnder z₁ z₂ (w₁ ⊗ (v ⊗ w₄)) Tw.eval)
local notation "cB₂T'" => (crossBlock₂T z₁ z₂ w₁ (v ⊗ w₄) Tw.eval)

/-- The event regrouped through `a_{w₁,w₄,Z'}` (the regroup block of L1''₁ at the rest `Z' = z₁ ⊗ (z₂ ⊗ T)`). -/
def regroupT : aT ≫ GT' ⟶ ((GZ' ≫ aT') ≫ (𝟙 w₁ ⊗ₘ aV')) :=
  aT ◁ (tlComp₂₁ w₁ (insOneRegroup E w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval))).symm).inv ≫
    (α_ aT (𝟙 w₁ ⊗ₘ (insOne E w₄ ⊗ₘ 𝟙 (z₁ ⊗ (z₂ ⊗ Tw.eval)))) (𝟙 w₁ ⊗ₘ aV')).inv ≫
    (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 (z₁ ⊗ (z₂ ⊗ Tw.eval)))).inv ▷ (𝟙 w₁ ⊗ₘ aV')

/-- The naturality square of the bundle jump's crossing side, from `jumpUnderStrand_strand_isModif`. -/
abbrev natSqT := compNat (srcBottomPast S GTT)
  (compNat (slotKappaInv z₁ z₂ GTT)
    (compNat (assocInvNat (𝟙 (z₁ ⊗ z₂)) (𝟙 w₁ ⊗ₘ insOne E w₄) (𝟙 Tw.eval))
      (compNat (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) (𝟙 w₁ ⊗ₘ insOne E w₄)) (𝟙 Tw.eval))
        (compNat (assocNat (𝟙 w₁ ⊗ₘ insOne E w₄) (𝟙 (z₁ ⊗ z₂)) (𝟙 Tw.eval))
          (whiskerNatLeft (𝟙 w₁ ⊗ₘ insOne E w₄) (slotKappa z₁ z₂ (𝟙 Tw.eval)))))))

/-- The event regrouped through `a•_{w₁,w₄,T}` (the inner cell of `srcAcrossBlockOneT_h₁`). -/
def regroupAiT : GT ≫ ((𝟙 w₁ ⊗ₘ aiV) ≫ aiT') ≅ aiT ≫ GTT :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₁ w₁ (insOneRegroupCore E w₄ Tw.eval)) aiT' ≪≫
    assocInvNat (𝟙 w₁) (insOne E w₄) (𝟙 Tw.eval)


/-- **κB in the brick's form**: the last letter of `srcAcrossBlockOneT_h₇` (the event regrouped at `Z ⊗ T` and carried
past `U_{w₄} ⊗ a`) is the event in strand form passing `U_{v⊗w₄} ⊗ a` (`blockInterchange`) and the rebracketing
`κ_{v,w₄}`, then the regroup at `Z'` (`insOneRegroup_isModif_rest` along `a`). -/
theorem insOneOmega_eq :
    (α_ (insOne E w₄ ⊗ₘ 𝟙 ((z₁ ⊗ z₂) ⊗ Tw.eval)) (assoc v w₄ ((z₁ ⊗ z₂) ⊗ Tw.eval))
          (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ Tw.eval))).symm ≪≫
        whiskerRightIso (insOneRegroup E w₄ ((z₁ ⊗ z₂) ⊗ Tw.eval)).symm (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ Tw.eval)) ≪≫
        (insOneBottomPast E (𝟙 w₄ ⊗ₘ assoc z₁ z₂ Tw.eval)).symm =
      (α_ _ _ _).symm ≪≫
        (compNat (blockInterchange (insOne E w₄) (assoc z₁ z₂ Tw.eval)) (slotKappa v w₄ (assoc z₁ z₂ Tw.eval))).symm ≪≫
        whiskerLeftIso (𝟙 w₄ ⊗ₘ assoc z₁ z₂ Tw.eval) (insOneRegroup E w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval))).symm := by
  have h := IsModif.symm_iso_eq (insOneRegroup_isModif_rest E w₄ (assoc z₁ z₂ Tw.eval))
  have h' : (insOneBottomPast E (𝟙 w₄ ⊗ₘ assoc z₁ z₂ Tw.eval)).symm =
      (whiskerRightIso (insOneRegroup E w₄ ((z₁ ⊗ z₂) ⊗ Tw.eval)) (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ Tw.eval)) ≪≫
        (compNat (blockInterchange (insOne E w₄) (assoc z₁ z₂ Tw.eval)) (slotKappa v w₄ (assoc z₁ z₂ Tw.eval))).symm) ≪≫
        (whiskerLeftIso (𝟙 w₄ ⊗ₘ assoc z₁ z₂ Tw.eval) (insOneRegroup E w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval)))).symm := by
    rw [h, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  rw [h']
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc,
    inv_hom_whiskerRight_assoc]



/-- `U_W ⊗ −` on the associator of three events (G3's `tlComp₂₂_assoc` of TlCompPaste, restated under the sylleptic
instance). -/
theorem tlComp₂₂_assoc' (W : B) {P Q R S : B} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S) :
    tlComp₂₂ W (α_ a b c) =
      whiskerRightIso (tensorLeftComp W a b).symm (𝟙 W ⊗ₘ c) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 W ⊗ₘ a) (tensorLeftComp W b c) := by
  ext
  simp only [tlComp₂₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
  rw [map₂_id_prod_associator_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]


/-- The square `U_X ⊗ (m₁ ⊙ m₂)` of a pasting is the pasting of the squares `U_X ⊗ m₁`, `U_X ⊗ m₂` framed by the
tensorators (`tensorLeftComp_isModif`, in hom form). -/
theorem whiskerNatLeft_compNat_hom (X : B) {P Q R S U₁ U₂ : B} {x : P ⟶ Q} {s₁' : Q ⟶ R} {s₂' : R ⟶ S}
    {s₁ : P ⟶ U₁} {c : U₁ ⟶ R} {s₂ : U₁ ⟶ U₂} {b : U₂ ⟶ S} (m₁ : x ≫ s₁' ≅ s₁ ≫ c) (m₂ : c ≫ s₂' ≅ s₂ ≫ b) :
    (whiskerNatLeft (𝟙 X) (compNat m₁ m₂)).hom =
      (whiskerLeftIso (𝟙 X ⊗ₘ x) (tensorLeftComp X s₁' s₂')).inv ≫
        (compNat (whiskerNatLeft (𝟙 X) m₁) (whiskerNatLeft (𝟙 X) m₂)).hom ≫
        (tensorLeftComp X s₁ s₂).hom ▷ (𝟙 X ⊗ₘ b) := by
  have h := tensorLeftComp_isModif X m₁ m₂
  unfold IsModif at h
  rw [Iso.eq_inv_comp, whiskerLeftIso_hom]
  exact h


/-- κC in hom form, the identity split cancelled: the event `G₁` passing `U_W ⊗ a` backwards after the split identity is the
block interchange followed by the unit constraint `tensorIdRight`. -/
theorem kappaC_hom :
    (𝟙 (w₁ ⊗ w₄) ⊗ₘ assoc z₁ z₂ Tw.eval) ◁ (idSplit (𝟙 w₁ ⊗ₘ insOne E w₄) z₁ z₂ Tw.eval).hom ≫
        (whiskerNatLeft (𝟙 w₁ ⊗ₘ insOne E w₄) (slotKappa z₁ z₂ (𝟙 Tw.eval))).inv =
      (blockInterchange (𝟙 w₁ ⊗ₘ insOne E w₄) (assoc z₁ z₂ Tw.eval)).hom ≫
        (tensorIdRight (𝟙 w₁ ⊗ₘ insOne E w₄) (z₁ ⊗ z₂) Tw.eval).inv ▷ (𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ assoc z₁ z₂ Tw.eval) := by
  rw [whiskerNatLeft_slotKappa_id_eq]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc,
    whiskerLeft_hom_inv_assoc]

local notation "aZ₀" => (assoc z₁ z₂ Tw.eval)
local notation "aTZ" => (assoc w₁ w₄ ((z₁ ⊗ z₂) ⊗ Tw.eval))
local notation "aTZ'" => (assoc w₁ (v ⊗ w₄) ((z₁ ⊗ z₂) ⊗ Tw.eval))
local notation "aVZ" => (assoc v w₄ ((z₁ ⊗ z₂) ⊗ Tw.eval))
local notation "gZ" => (insOne E w₄ ⊗ₘ 𝟙 ((z₁ ⊗ z₂) ⊗ Tw.eval))
local notation "gZ'" => (insOne E w₄ ⊗ₘ 𝟙 (z₁ ⊗ (z₂ ⊗ Tw.eval)))
local notation "L₄" => (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ Tw.eval))
local notation "xa₀" => (𝟙 w₄ ⊗ₘ assoc z₁ z₂ Tw.eval)
local notation "GZT" => ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 ((z₁ ⊗ z₂) ⊗ Tw.eval))
local notation "GTT'" => ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ (𝟙 (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval))
local notation "Wa" => (𝟙 (w₁ ⊗ w₄) ⊗ₘ assoc z₁ z₂ Tw.eval)
local notation "sKW" => (slotKappa w₁ w₄ (assoc z₁ z₂ Tw.eval))
local notation "sKW'" => (slotKappa w₁ (v ⊗ w₄) (assoc z₁ z₂ Tw.eval))
local notation "sKV" => (slotKappa v w₄ (assoc z₁ z₂ Tw.eval))
local notation "A₁" => (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 ((z₁ ⊗ z₂) ⊗ Tw.eval)))
local notation "A₁'" => (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 (z₁ ⊗ (z₂ ⊗ Tw.eval))))
local notation "iR'" => (insOneRegroup E w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval)))
local notation "bI₄" => (blockInterchange (insOne E w₄) (assoc z₁ z₂ Tw.eval))
local notation "bIG" => (blockInterchange (𝟙 w₁ ⊗ₘ insOne E w₄) (assoc z₁ z₂ Tw.eval))
local notation "tIR" => (tensorIdRight (𝟙 w₁ ⊗ₘ insOne E w₄) (z₁ ⊗ z₂) Tw.eval)
local notation "N₁" => (whiskerNatLeft (𝟙 w₁) (blockInterchange (insOne E w₄) (assoc z₁ z₂ Tw.eval)))
local notation "N₂" => (whiskerNatLeft (𝟙 w₁) (slotKappa v w₄ (assoc z₁ z₂ Tw.eval)))
local notation "tLC₁" => (tensorLeftComp w₁ (insOne E w₄ ⊗ₘ 𝟙 (z₁ ⊗ (z₂ ⊗ Tw.eval))) (assoc v w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval))))
local notation "tLC₂" => (tensorLeftComp w₁ (insOne E w₄ ⊗ₘ 𝟙 ((z₁ ⊗ z₂) ⊗ Tw.eval)) (assoc v w₄ ((z₁ ⊗ z₂) ⊗ Tw.eval)))
local notation "tLC₃" => (tensorLeftComp w₁ (assoc v w₄ ((z₁ ⊗ z₂) ⊗ Tw.eval)) (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ Tw.eval)))


/-- **(XT-1) The suffix of the crossing side** (proof: G2): after the bare crossing, the rebracketing `κ_{w₁,w₄}` of `bundleRebr`
followed by the brick's last end letter `srcAcrossBlockOneT_h₇` (inverted) is the event regrouped through `a_{w₁,w₄,Z'}`
(`regroupT`), passed back through `U_W ⊗ a` (`natSqT`'s last square, in κC's form), `κ_{w₁,v⊗w₄}` and the suffix of
`block₂₃T`. Both sides go from `((U_W ⊗ a) ⊙ a_{w₁,w₄,Z'}) ⊙ GT'` to `(G₁ ⊗ (U_Z ⊗ U_T)) ⊙ F'`, `F'` the suffix of
`crossBlock₃T` after `a_{W',Z,T}`; no `S`-letter is involved.
**Route.** Unfold `srcAcrossBlockOneT_h₇`; rewrite its last letter by `insOneOmega_eq` (κB); distribute `tlComp₂₂ w₁`
over the three factors (`tlComp₂₂_trans'`, `tlComp₂₂_whiskerLeft`, `tlComp₂₂_assoc` of TlCompPaste for the associator
factor; `tlComp₂₂ w₁ (compNat m₁ m₂)` into `compNat (tlComp₂₂ w₁ m₁) (tlComp₂₂ w₁ m₂)` by `tensorLeftComp_isModif`
as a hom equation, `tlComp₂₂_eq_whiskerNatLeft`); exchange the regroup `tlComp₂₁ w₁ (insOneRegroup E w₄ Z').symm` past
`κ_{w₁,w₄}` (`whisker_exchange`: they act on different factors); exchange `tlComp₂₂ w₁ (slotKappa v w₄ a)` past
`assocNat (𝟙 w₁) (insOne E w₄) (𝟙 (Z ⊗ T))` (`whisker_exchange`); apply `kappaA_hom w₁ (insOne E w₄) (assoc z₁ z₂ T)` to
`κ_{w₁,w₄} ▷ _ ≫ (compNat (assocNat …) (whiskerNatLeft (𝟙 w₁) (blockInterchange (insOne E w₄) a).symm)).inv`; rewrite the
target's `whiskerNatLeft G₁ (slotKappa z₁ z₂ U_T)` by `whiskerNatLeft_slotKappa_id_eq` (κC); unfold `regroupT`,
`block₂₃T`, `compNat`, `slotKappa`; the rest is the tensorator bookkeeping of `tlComp₂₂`/`tensorLeftComp`
(`map₂_id_prod_comp`, `map₂_id_prod_whiskerLeft/Right`, `map₂_id_prod_associator_hom/inv`, cancellations) and
`bicategory`, as in `tlComp₁₂_nested` and `srcSide_lift'`. Tested: the two sides' non-structural letters agree in
order after κA, κB, κC (listed in the work file's letter scan of 2026-10-26 15:10Z). -/
theorem crossSuffixT_eq :
    (slotKappa w₁ w₄ (assoc z₁ z₂ Tw.eval)).hom ▷ GT' ≫ (srcAcrossBlockOneT_h₇ E w₁ w₄ Tw.eval).inv =
      𝟙 (((𝟙 (w₁ ⊗ w₄) ⊗ₘ assoc z₁ z₂ Tw.eval) ≫ aT) ≫ GT') ⊗≫
        (𝟙 (w₁ ⊗ w₄) ⊗ₘ assoc z₁ z₂ Tw.eval) ◁ regroupT E w₁ w₄ Tw ⊗≫
        (((𝟙 (w₁ ⊗ w₄) ⊗ₘ assoc z₁ z₂ Tw.eval) ◁ (idSplit G₁ z₁ z₂ Tw.eval).hom ≫
            (whiskerNatLeft (𝟙 w₁ ⊗ₘ insOne E w₄) (slotKappa z₁ z₂ (𝟙 Tw.eval))).inv) ▷
          (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
        ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ (𝟙 (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval)) ◁
          ((slotKappa w₁ (v ⊗ w₄) (assoc z₁ z₂ Tw.eval)).hom ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
        ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ (𝟙 (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval)) ◁
          (assoc w₁ (v ⊗ w₄) ((z₁ ⊗ z₂) ⊗ Tw.eval) ◁
            (tlComp₂₂ w₁ (slotKappa v w₄ (assoc z₁ z₂ Tw.eval)) ≪≫
              tensorLeftComp w₁ (assoc v w₄ ((z₁ ⊗ z₂) ⊗ Tw.eval)) (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ Tw.eval))).hom) ⊗≫
        𝟙 (((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ (𝟙 (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval)) ≫
          (assoc w₁ (v ⊗ w₄) ((z₁ ⊗ z₂) ⊗ Tw.eval) ≫
            (𝟙 w₁ ⊗ₘ (assoc v w₄ ((z₁ ⊗ z₂) ⊗ Tw.eval) ≫ (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ Tw.eval)))))) := by
  unfold srcAcrossBlockOneT_h₇
  rw [insOneOmega_eq, tlComp₂₂_trans', tlComp₂₂_whiskerLeft, tlComp₂₂_symm, tlComp₂₂_symm, tlComp₂₂_assoc',
    whiskerNatLeft_slotKappa_id_eq, tlComp₂₂_eq_whiskerNatLeft]
  simp only [regroupT, bicategoricalIsoComp,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
  rw [whiskerNatLeft_compNat_hom]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeftIso_inv]
  have hc : aTZ ◁ (tLC₂).hom ▷ (𝟙 w₁ ⊗ₘ L₄) ≫ aTZ ◁ (tLC₂).inv ▷ (𝟙 w₁ ⊗ₘ L₄) = 𝟙 _ := by
    rw [← whiskerLeft_comp, hom_inv_whiskerRight, whiskerLeft_id]
  calc _ = (sKW).hom ▷ GT' ⊗≫ aTZ ◁ ((𝟙 w₁ ⊗ₘ xa₀) ◁ ((tlWhisk w₁ (iR').symm).inv ≫ (tLC₁).inv)) ⊗≫
          aTZ ◁ (compNat N₁ N₂).hom ⊗≫ aTZ ◁ ((𝟙 w₁ ⊗ₘ gZ) ◁ (tLC₃).hom) ⊗≫
          (A₁).inv ▷ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄)) ⊗≫ (tIR).inv ▷ (aTZ' ≫ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄))) ⊗≫
          𝟙 (GTT' ≫ (aTZ' ≫ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄)))) := by
        rw [reassoc_of% hc]
        simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = ((sKW).hom ▷ GT' ≫ (aTZ ≫ (𝟙 w₁ ⊗ₘ xa₀)) ◁ ((tlWhisk w₁ (iR').symm).inv ≫ (tLC₁).inv)) ⊗≫
          aTZ ◁ (compNat N₁ N₂).hom ⊗≫ aTZ ◁ ((𝟙 w₁ ⊗ₘ gZ) ◁ (tLC₃).hom) ⊗≫
          (A₁).inv ▷ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄)) ⊗≫ (tIR).inv ▷ (aTZ' ≫ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄))) ⊗≫
          𝟙 (GTT' ≫ (aTZ' ≫ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄)))) := by
        bicategory
    _ = ((Wa ≫ aT) ◁ ((tlWhisk w₁ (iR').symm).inv ≫ (tLC₁).inv) ≫
            (sKW).hom ▷ ((𝟙 w₁ ⊗ₘ gZ') ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          aTZ ◁ (compNat N₁ N₂).hom ⊗≫ aTZ ◁ ((𝟙 w₁ ⊗ₘ gZ) ◁ (tLC₃).hom) ⊗≫
          (A₁).inv ▷ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄)) ⊗≫ (tIR).inv ▷ (aTZ' ≫ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄))) ⊗≫
          𝟙 (GTT' ≫ (aTZ' ≫ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄)))) := by
        rw [← whisker_exchange]
    _ = (Wa ≫ aT) ◁ ((tlWhisk w₁ (iR').symm).inv ≫ (tLC₁).inv) ⊗≫
          ((sKW).hom ▷ (𝟙 w₁ ⊗ₘ gZ') ≫ (α_ _ _ _).hom ≫ aTZ ◁ (N₁).hom) ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫
          ((aTZ ≫ (𝟙 w₁ ⊗ₘ gZ)) ◁ ((N₂).hom ≫ (tLC₃).hom) ≫ (A₁).inv ▷ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄))) ⊗≫
          (tIR).inv ▷ (aTZ' ≫ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄))) ⊗≫
          𝟙 (GTT' ≫ (aTZ' ≫ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄)))) := by
        simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
          whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = (Wa ≫ aT) ◁ ((tlWhisk w₁ (iR').symm).inv ≫ (tLC₁).inv) ⊗≫
          ((sKW).hom ▷ (𝟙 w₁ ⊗ₘ gZ') ≫ (α_ _ _ _).hom ≫ aTZ ◁ (N₁).hom) ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫
          ((A₁).inv ▷ ((𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ aZ₀)) ≫ (𝟙 w₁ ⊗ₘ aV')) ≫
            (GZT ≫ aTZ') ◁ ((N₂).hom ≫ (tLC₃).hom)) ⊗≫
          (tIR).inv ▷ (aTZ' ≫ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄))) ⊗≫
          𝟙 (GTT' ≫ (aTZ' ≫ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄)))) := by
        rw [whisker_exchange]
    _ = (Wa ≫ aT) ◁ ((tlWhisk w₁ (iR').symm).inv ≫ (tLC₁).inv) ⊗≫
          (((sKW).hom ▷ (𝟙 w₁ ⊗ₘ gZ') ≫
            (compNat A₁ (whiskerNatLeft (𝟙 w₁) (blockInterchange (insOne E w₄) aZ₀).symm)).inv) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          (GZT ≫ aTZ') ◁ ((N₂).hom ≫ (tLC₃).hom) ⊗≫
          (tIR).inv ▷ (aTZ' ≫ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄))) ⊗≫
          𝟙 (GTT' ≫ (aTZ' ≫ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄)))) := by
        simp only [compNat, whiskerNatLeft_id_symm, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
          whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc,
          whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = (Wa ≫ aT) ◁ ((tlWhisk w₁ (iR').symm).inv ≫ (tLC₁).inv) ⊗≫
          (((compNat (bIG).symm A₁').inv ≫ GZT ◁ (sKW').hom) ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          (GZT ≫ aTZ') ◁ ((N₂).hom ≫ (tLC₃).hom) ⊗≫
          (tIR).inv ▷ (aTZ' ≫ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄))) ⊗≫
          𝟙 (GTT' ≫ (aTZ' ≫ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄)))) := by
        rw [kappaA_hom]
    _ = (Wa ≫ aT) ◁ ((tlWhisk w₁ (iR').symm).inv ≫ (tLC₁).inv) ⊗≫
          (compNat (bIG).symm A₁').inv ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫
          (GZT ◁ ((sKW').hom ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫ aTZ' ◁ ((N₂).hom ≫ (tLC₃).hom)) ≫
            (tIR).inv ▷ (aTZ' ≫ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄)))) ⊗≫
          𝟙 (GTT' ≫ (aTZ' ≫ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄)))) := by
        simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = (Wa ≫ aT) ◁ ((tlWhisk w₁ (iR').symm).inv ≫ (tLC₁).inv) ⊗≫
          (compNat (bIG).symm A₁').inv ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫
          ((tIR).inv ▷ (((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ aZ₀) ≫ aT') ≫ (𝟙 w₁ ⊗ₘ aV')) ≫
            GTT' ◁ ((sKW').hom ▷ (𝟙 w₁ ⊗ₘ aV') ⊗≫ aTZ' ◁ ((N₂).hom ≫ (tLC₃).hom))) ⊗≫
          𝟙 (GTT' ≫ (aTZ' ≫ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄)))) := by
        rw [whisker_exchange]
    _ = _ := by
        have hd : ((Wa ◁ (idSplit G₁ z₁ z₂ T).hom) ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ≫
            ((Wa ◁ (idSplit G₁ z₁ z₂ T).inv) ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) = 𝟙 _ := by
          rw [← comp_whiskerRight, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight]
        rw [reassoc_of% hd]
        simp only [compNat, tlComp₂₁, tlComp₂₂_eq_whiskerNatLeft, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom,
          Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
          Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory


end XiCoreTAssembly

end

end BraidedMonoidalBicategory
end Cattrace
