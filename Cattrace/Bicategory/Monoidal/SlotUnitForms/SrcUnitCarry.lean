import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLoop
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkUnitCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseLift

/-!
# The carry of a source past the right unitor of its rest (U')

`srcBottomPast S (runit r)` — the carry of the source `S : I ⟶ z₁ ⊗ z₂` inserted at `r` past the right unitor `R_r` — is the
inverse regrouping at the unit rest `srcRegroup S r I`, the inverse naturality of `R` at the source insertion `srcAt S r`
and the `ρ`-cocycle `rhoComp` (UnitCarry). The `runit`-letter twin of a0426's (U) `srcBottomPast_runitInv` and the source
mirror of a450e's `sinkBottomPast_runit` (SinkUnitCarry); consumed by the unit layer of the slot opening (UnitLayer).

Letter by letter, as modification axioms (`IsModif`): the `a`-letter `slotKappa_runit_isModif` (Stay's U4,
`unit_XYZI_isModif`, transposed to the `ρ`-squares by `IsModif.rhoSquare_transpose`), the interchange letter
`blockInterchange_runit_isModif` (`rightTwoUnitor_isModif` transposed; iso form `blockInterchange_runit_eq_general`), and the
`L•`-letter `lunitInvNaturality_runit_isModif` from the iso statement `lunitInvNaturality_runit_eq`, the mirror of (L-id)
`lunitInvNaturality_runitInv_eq` (UnitLoop), proved from it by vertical mates along `R_r ⊣ R•_r` (`vmate`, VerticalMate):
`lunitInvNaturality_runit_eq_vmate` (M1) mates the `L•`-square at `R•_r` to the one at `R_r`, `runitNat_symm_eq_vmate` (V1')
mates `runitInvNaturality` to `(runitNat)⁻¹`, `whiskerLeftEquivUnit_runitInvTensor_eq` (U) turns the unit of `U_I ⊗ R_r`
followed by `runitInvTensor I r` into the unit of `R_{I⊗r}` followed by `rightTwoUnitor I r`, and the generic
`vmate_conj_upper`, `vmate_transport`, `vmate_extend` carry the mate through the conjugations of the right-hand side
(`vmate_lunitInv_runitInv_rhs`). The three letters pasted (`srcBottomPast_runit_isModif_asm`),
the tensorators by `runitNat_symm_isModif`, the assembled regroup cell identified with `(srcRegroup S r I)⁻¹`
(`srcRegroup_inv_eq`: `assocNat` against `assocInvNat` through the counits of `a`, `assocInv_whiskerLeft_assocNat_hom`, and
four interchanges). The iso form `srcBottomPast_runit` follows; `srcBottomPast_runit_isModif` is its modification form.

Generic tools: `IsModif.rhoSquare_counit`, `IsModif.rhoSquare_transpose` (the `ρ`-squares of a mate pass the counit /
transpose a modification of mates), `IsModif.unconjLower`; `vmate_conj_upper`, `vmate_transport`, `vmate_extend` (how a
vertical mate passes a conjugation of the upper 1-cell, a change of the lower-right 1-cell, an extension by a 1-cell).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B]

/-- **The `ρ`-squares of a mate pass the counit**: for `ε : e' ≫ e ≅ 𝟙` and `mh : y ≅ e ≫ x`, the square `ρ_x ≪≫ m⁻¹`
(`m = varTgtFirst ε mh : e' ≫ y ≅ x` the mate) followed by `ρ_y ≪≫ mh` is a modification to the identity square of `x`
along `ε` (bare cell `λ_{𝟙}`): `mh⁻¹` meets `mh`, `ε⁻¹` meets `ε`. -/
theorem IsModif.rhoSquare_counit {P Q R : B} {e : P ⟶ Q} {e' : Q ⟶ P} (ε : e' ≫ e ≅ 𝟙 Q) {x : Q ⟶ R} {y : P ⟶ R}
    (mh : y ≅ e ≫ x) :
    IsModif (compNat (ρ_ x ≪≫ (varTgtFirst ε mh).symm) (ρ_ y ≪≫ mh)) (idNat x) (λ_ (𝟙 R)).hom ε.hom := by
  unfold IsModif varTgtFirst
  simp only [compNat_hom, idNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  have key : (e' ◁ mh.inv) ▷ 𝟙 R ≫ (α_ e' y (𝟙 R)).hom ≫ e' ◁ (ρ_ y).hom ≫ e' ◁ mh.hom =
      (α_ e' (e ≫ x) (𝟙 R)).hom ≫ e' ◁ (ρ_ (e ≫ x)).hom := by
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, rightUnitor_naturality, whiskerLeft_comp_assoc,
      whiskerLeft_inv_hom, Category.comp_id]
  rw [reassoc_of% key]
  symm
  calc _ = (α_ x (𝟙 R) (𝟙 R)).inv ≫ ((ρ_ x).hom ≫ (λ_ x).inv) ▷ 𝟙 R ≫ (ρ_ (𝟙 Q ≫ x)).hom ≫ ε.inv ▷ x ≫
        ε.hom ▷ x := by
        bicategory
    _ = _ := by rw [inv_hom_whiskerRight, Category.comp_id]; bicategory

/-- **Transposing a modification of mates to `ρ`-squares**: if `m' : t' ≫ y' ≅ τ'`, `m : t ≫ y ≅ τ` satisfy the axiom
from `compNat tN yN` to `τN` (the naturality squares along a letter), then the `ρ`-square `ρ_τ ≪≫ m⁻¹` followed by `yN⁻¹`
is a modification to `τN⁻¹` followed by `ρ_{τ'} ≪≫ m'⁻¹`, with structural bare cell and `tN⁻¹` on the other side. -/
theorem IsModif.rhoSquare_transpose {P Q R S T U : B} {xE : P ⟶ Q} {t' : Q ⟶ R} {t : P ⟶ S} {xM : S ⟶ R}
    {y' : R ⟶ U} {y : S ⟶ T} {yE : T ⟶ U} {τ' : Q ⟶ U} {τ : P ⟶ T}
    (tN : xE ≫ t' ≅ t ≫ xM) (yN : xM ≫ y' ≅ y ≫ yE) (τN : xE ≫ τ' ≅ τ ≫ yE)
    (m' : t' ≫ y' ≅ τ') (m : t ≫ y ≅ τ) (h : IsModif (compNat tN yN) τN m'.hom m.hom) :
    IsModif (compNat (ρ_ τ ≪≫ m.symm) yN.symm) (compNat τN.symm (ρ_ τ' ≪≫ m'.symm))
      ((λ_ yE).hom ≫ (ρ_ yE).inv) tN.inv := by
  have h₂ := IsModif.symm (θ := m') (θ' := m) h
  unfold IsModif at h₂ ⊢
  simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight] at h₂ ⊢
  have h₃ : xE ◁ m'.inv = τN.hom ≫ m.inv ▷ yE ≫ (α_ t y yE).hom ≫ t ◁ yN.inv ≫ (α_ t xM y').inv ≫
      tN.inv ▷ y' ≫ (α_ xE t' y').hom := by
    rw [← reassoc_of% h₂]
    simp only [Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [h₃]
  simp only [Category.assoc]
  have key : τN.inv ▷ 𝟙 U ≫ (α_ xE τ' (𝟙 U)).hom ≫ xE ◁ (ρ_ τ').hom ≫ τN.hom = (ρ_ (τ ≫ yE)).hom := by
    rw [whiskerLeft_rightUnitor]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [rightUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% key]
  bicategory

/-- Removing a lower conjugation of the second square. -/
theorem IsModif.unconjLower {P Q R S : B} {x : P ⟶ Q} {y : S ⟶ R} {s s' : Q ⟶ R} {t t' t₁' : P ⟶ S} {n : x ≫ s ≅ t ≫ y}
    {n' : x ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t₁'} (φ' : t' ≅ t₁')
    (h : IsModif n (n' ≪≫ whiskerRightIso φ' y) θ θ') : IsModif n n' θ (θ' ≫ φ'.inv) := by
  have H := h.conjLower (Iso.refl t) φ'.symm
  rw [whiskerRightIso_refl', Iso.trans_refl, Iso.trans_assoc, ← whiskerRightIso_trans', Iso.self_symm_id,
    whiskerRightIso_refl', Iso.trans_refl] at H
  simpa only [Iso.refl_inv, Category.id_comp, Iso.symm_hom] using H

/-- `vmate` of a square conjugated on its upper 1-cell: the conjugation moves to the right (one interchange). -/
theorem vmate_conj_upper {P P' R S : B} {e : P ⟶ P'} {e' : P' ⟶ P}
    (ε : e' ≫ e ≅ 𝟙 P') {y : S ⟶ R} {y' : R ⟶ S} (η : 𝟙 S ≅ y ≫ y') {s₀ s : P' ⟶ R} {t : P ⟶ S} (φ : s₀ ≅ s)
    (n : e ≫ s ≅ t ≫ y) :
    vmate ε η (whiskerLeftIso e φ ≪≫ n) = vmate ε η n ≪≫ whiskerRightIso φ.symm y' := by
  have key : e' ◁ e ◁ φ.inv ≫ (α_ e' e s₀).inv ≫ ε.hom ▷ s₀ ≫ (λ_ s₀).hom =
      (α_ e' e s).inv ≫ ε.hom ▷ s ≫ (λ_ s).hom ≫ φ.inv := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  ext
  simp only [vmate_hom, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc, whiskerLeft_comp]
  rw [key]
  simp only [comp_whiskerRight, Category.assoc]

/-- `vmate` of a square whose lower-right 1-cell is changed along `ψ`: `ψ` moves into the unit (coherence only). -/
theorem vmate_transport {P P' R S : B} {e : P ⟶ P'} {e' : P' ⟶ P}
    (ε : e' ≫ e ≅ 𝟙 P') {y₀ y : S ⟶ R} {y' : R ⟶ S} (η : 𝟙 S ≅ y ≫ y') {s : P' ⟶ R} {t : P ⟶ S} (ψ : y₀ ≅ y)
    (n : e ≫ s ≅ t ≫ y₀) :
    vmate ε η (n ≪≫ whiskerLeftIso t ψ) = vmate ε (η ≪≫ whiskerRightIso ψ.symm y') n := by
  ext
  simp only [vmate_hom, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- `vmate` of a square extended on the right by a 1-cell `a`, along the unit `η₁ ≪≫ y₁ ◁ θ ≪≫ α⁻¹` of `y₁ ≫ a`
(`θ : y₁' ≅ a ≫ y'`): the mate along `y₁` followed by `θ` (one interchange). -/
theorem vmate_extend {P P' Q R S : B} {e : P ⟶ P'} {e' : P' ⟶ P}
    (ε : e' ≫ e ≅ 𝟙 P') {y₁ : S ⟶ Q} {y₁' : Q ⟶ S} (η₁ : 𝟙 S ≅ y₁ ≫ y₁') {a : Q ⟶ R} {y' : R ⟶ S}
    (θ : y₁' ≅ a ≫ y') {s₁ : P' ⟶ Q} {t : P ⟶ S} (n : e ≫ s₁ ≅ t ≫ y₁) :
    vmate ε (η₁ ≪≫ whiskerLeftIso y₁ θ ≪≫ (α_ y₁ a y').symm)
        (((α_ e s₁ a).symm ≪≫ whiskerRightIso n a) ≪≫ α_ t y₁ a) =
      vmate ε η₁ n ≪≫ whiskerLeftIso s₁ θ ≪≫ (α_ s₁ a y').symm := by
  ext
  simp only [vmate_hom, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_inv, Category.assoc, whiskerLeft_comp]
  calc _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ η₁.hom ⊗≫
          (((e' ≫ t) ≫ y₁) ◁ θ.hom ≫
            ((α_ e' t y₁).hom ≫ e' ◁ n.inv ≫ (α_ e' e s₁).inv ≫ ε.hom ▷ s₁ ≫ (λ_ s₁).hom) ▷ (a ≫ y')) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ η₁.hom ⊗≫
          (((α_ e' t y₁).hom ≫ e' ◁ n.inv ≫ (α_ e' e s₁).inv ≫ ε.hom ▷ s₁ ≫ (λ_ s₁).hom) ▷ y₁' ≫
            s₁ ◁ θ.hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

end Generic

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **(S) The interchange of any 1-cell `f : X ⟶ X'` with the right unitor letter `R_r`**: `blockInterchange f (runit r)` is
`ρ•_{X,r}` read backwards, the inverse of the naturality squares of `a•` and `R` at `f ⊗ U_r`, `ρ•_{X',r}` and the unit
constraint `tensorIdRight f r I` (a450e's `blockInterchange_sink_runit_eq`, generic in `f`; by `rightTwoUnitor_isModif f (𝟙 r)`
mated along the counit of `a`). -/
theorem blockInterchange_runit_eq_general {X X' : B} (f : X ⟶ X') (r : B) :
    blockInterchange f (runit r) =
      whiskerRightIso (rightTwoUnitorAssocInv X r).symm (f ⊗ₘ 𝟙 r) ≪≫
        (compNat (assocInvNat f (𝟙 r) (𝟙 (unitObj B))) (runitNat (f ⊗ₘ 𝟙 r))).symm ≪≫
        whiskerLeftIso (f ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) (rightTwoUnitorAssocInv X' r) ≪≫
        whiskerRightIso (tensorIdRight f r (unitObj B)) (𝟙 X' ⊗ₘ runit r) := by
  have h1 := rightTwoUnitor_isModif f (𝟙 r)
  unfold rightTwoUnitorSrcNat rightTwoUnitorTgtNat at h1
  have h : (f ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) ◁ (rightTwoUnitorAssocInv X' r).hom ≫
        (whiskerNatLeft f (runitNat (𝟙 r))).hom =
      (compNat (assocInvNat f (𝟙 r) (𝟙 (unitObj B))) (runitNat (f ⊗ₘ 𝟙 r))).hom ≫
        (rightTwoUnitorAssocInv X r).hom ▷ (f ⊗ₘ 𝟙 r) :=
    (IsModif.varTgtFirst (assocCounit_isModif f (𝟙 r) (𝟙 (unitObj B))) h1).eq
  have e : blockInterchange f (runit r) =
      (whiskerNatLeft f (runitNat (𝟙 r))).symm ≪≫
        whiskerRightIso (tensorIdRight f r (unitObj B)) (𝟙 X' ⊗ₘ runit r) := by
    rw [whiskerNatLeft_runitNat_id]
    ext
    simp
  have e2 : (whiskerNatLeft f (runitNat (𝟙 r))).symm =
      whiskerRightIso (rightTwoUnitorAssocInv X r).symm (f ⊗ₘ 𝟙 r) ≪≫
        (compNat (assocInvNat f (𝟙 r) (𝟙 (unitObj B))) (runitNat (f ⊗ₘ 𝟙 r))).symm ≪≫
        whiskerLeftIso (f ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) (rightTwoUnitorAssocInv X' r) := by
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    rw [← cancel_epi (whiskerNatLeft f (runitNat (𝟙 r))).hom, Iso.hom_inv_id,
      ← cancel_epi ((f ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) ◁ (rightTwoUnitorAssocInv X' r).hom), ← Category.assoc, h]
    simp
  rw [e, e2]
  simp only [Iso.trans_assoc]

/-- **(a-src) The `a`-letter of the source carry at `R_r`, as a modification axiom**: the inverse naturality of `R` at
`a_{X,Y,Z}` followed by the `ρ`-cocycle `rhoComp` is a modification to the `ρ`-square `ρ ≪≫ ρ_{X⊗Y,Z}` followed by
`κ_{X,Y}(R_Z)`, along the pentagonator (`unit_XYZI_isModif` transposed by `IsModif.rhoSquare_transpose`). -/
theorem slotKappa_runit_isModif (X Y Z : B) :
    IsModif (compNat (runitNat (assoc X Y Z)).symm (ρ_ (runit (X ⊗ (Y ⊗ Z))) ≪≫ rhoComp X Y Z))
      (compNat (ρ_ (runit ((X ⊗ Y) ⊗ Z)) ≪≫ rightTwoUnitor (X ⊗ Y) Z) (slotKappa X Y (runit Z)))
      ((ρ_ (assoc X Y Z)).hom ≫ (λ_ (assoc X Y Z)).inv) (pentagonator X Y Z (unitObj B)).hom := by
  have h := IsModif.rhoSquare_transpose (pentagonator X Y Z (unitObj B)) (slotKappa X Y (runit Z)).symm
    (runitNat (assoc X Y Z)) (rhoComp X Y Z).symm (rightTwoUnitor (X ⊗ Y) Z).symm
    (IsModif.symm (θ := rhoComp X Y Z) (θ' := rightTwoUnitor (X ⊗ Y) Z) (unit_XYZI_isModif X Y Z))
  simp only [Iso.symm_symm_eq] at h
  exact IsModif.symm (θ := λ_ (assoc X Y Z) ≪≫ (ρ_ (assoc X Y Z)).symm)
    (θ' := (pentagonator X Y Z (unitObj B)).symm) h

/-- **(S-src) The interchange letter of the source carry at `R_r`, as a modification axiom**: the inverse naturality of `R`
at `f ⊗ U_r` followed by the `ρ`-square `ρ ≪≫ ρ_{X',r}` is a modification to the `ρ`-square `ρ ≪≫ ρ_{X,r}` followed by the
interchange `blockInterchange f (runit r)` and the unit constraint, along the naturality of `a` (`rightTwoUnitor_isModif f (𝟙 r)`
transposed). -/
theorem blockInterchange_runit_isModif {X X' : B} (f : X ⟶ X') (r : B) :
    IsModif (compNat (runitNat (f ⊗ₘ 𝟙 r)).symm (ρ_ (runit (X' ⊗ r)) ≪≫ rightTwoUnitor X' r))
      (compNat (ρ_ (runit (X ⊗ r)) ≪≫ rightTwoUnitor X r)
        (blockInterchange f (runit r) ≪≫ whiskerRightIso (tensorIdRight f r (unitObj B)).symm (𝟙 X' ⊗ₘ runit r)))
      ((ρ_ (f ⊗ₘ 𝟙 r)).hom ≫ (λ_ (f ⊗ₘ 𝟙 r)).inv) (assocNat f (𝟙 r) (𝟙 (unitObj B))).hom := by
  have h0 := rightTwoUnitor_isModif f (𝟙 r)
  unfold rightTwoUnitorSrcNat rightTwoUnitorTgtNat at h0
  rw [whiskerNatLeft_runitNat_id] at h0
  have h := IsModif.rhoSquare_transpose (assocNat f (𝟙 r) (𝟙 (unitObj B)))
    (whiskerRightIso (tensorIdRight f r (unitObj B)) (𝟙 X' ⊗ₘ runit r) ≪≫ (blockInterchange f (runit r)).symm)
    (runitNat (f ⊗ₘ 𝟙 r)) (rightTwoUnitor X' r).symm (rightTwoUnitor X r).symm
    (IsModif.symm (θ := rightTwoUnitor X' r) (θ' := rightTwoUnitor X r) h0)
  simp only [Iso.symm_symm_eq, Iso.trans_symm, Iso.symm_symm_eq] at h
  exact IsModif.symm (θ := λ_ (f ⊗ₘ 𝟙 r) ≪≫ (ρ_ (f ⊗ₘ 𝟙 r)).symm)
    (θ' := (assocNat f (𝟙 r) (𝟙 (unitObj B))).symm) h

/-- **(L-sink) as a modification axiom**: the unit square `unitSq₁ I r` followed by the inverse naturality of `R` at `L_r` is a
modification to `lunitNat (runit r)` along `leftTwoUnitorAssocInv r I` (`lunitNat_runit_eq`, UnitLoop; standard axioms). -/
theorem lunitNat_runit_isModif (r : B) :
    IsModif (compNat (ρ_ (𝟙 (unitObj B) ⊗ₘ runit r) ≪≫ (rightTwoUnitorAssocInv (unitObj B) r).symm)
        (runitNat (lunit r)).symm)
      (lunitNat (runit r)) (λ_ (lunit r)).hom (leftTwoUnitorAssocInv r (unitObj B)).hom := by
  unfold IsModif
  rw [lunitNat_runit_eq]
  simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    comp_whiskerRight]
  bicategory

/-- The inverted right triangle of `R_r ⊣ R•_r`: the left triangle of `R•_r ⊣ R_r` with unit `(runitCounit r)⁻¹` and counit
`(runitUnit r)⁻¹`. -/
theorem runitInv_left_triangle (r : B) :
    (runitCounit r).inv ▷ runitInv r ⊗≫ runitInv r ◁ (runitUnit r).inv = (λ_ (runitInv r)).hom ≫ (ρ_ (runitInv r)).inv := by
  have h0 : runitInv r ◁ (runitUnit r).hom ⊗≫ (runitCounit r).hom ▷ runitInv r =
      (ρ_ (runitInv r)).hom ≫ (λ_ (runitInv r)).inv := ((runitEquiv B).app r).right_triangle_hom
  have h0' : runitInv r ◁ (runitUnit r).hom ≫ (α_ _ _ _).inv ≫ (runitCounit r).hom ▷ runitInv r =
      (ρ_ (runitInv r)).hom ≫ (λ_ (runitInv r)).inv := by
    rw [← h0]; bicategory
  calc _ = (runitCounit r).inv ▷ runitInv r ≫ (α_ _ _ _).hom ≫ runitInv r ◁ (runitUnit r).inv := by bicategory
    _ = _ := by
      rw [← cancel_mono (runitInv r ◁ (runitUnit r).hom ≫ (α_ _ _ _).inv ≫ (runitCounit r).hom ▷ runitInv r)]
      simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight]
      rw [h0']
      simp

/-- **M1**: the naturality square of `L•` at `R_r` is the vertical mate of its square at `R•_r` along `R_r ⊣ R•_r`
(`lunitInvNaturality_natural` at `(runitCounit r)⁻¹`, `lunitInvNaturality_comp`, `lunitInvNaturality_id`;
`eq_vmate_of_whiskerLeft`). -/
theorem lunitInvNaturality_runit_eq_vmate (r : B) :
    lunitInvNaturality (runit r) =
      vmate (runitUnit r).symm (whiskerLeftEquivUnit (unitObj B) (runitCounit r).symm)
        (lunitInvNaturality (runitInv r)) := by
  have hn := lunitInvNaturality_natural (runitCounit r).inv
  rw [lunitInvNaturality_comp, lunitInvNaturality_id] at hn
  simp only [Iso.trans_hom, whiskerLeftIso_hom, squarePaste_hom, unitSwapIso_hom, Iso.refl_hom, id_whiskerRight,
    Category.id_comp, Category.assoc] at hn
  apply eq_vmate_of_whiskerLeft (runitUnit r).symm (runitCounit r).symm (runitInv_left_triangle r)
  simp only [whiskerLeftEquivUnit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    whiskerLeft_comp, Category.assoc, Iso.symm_inv]
  rw [← cancel_epi ((runitCounit r).inv ▷ lunitInv r ≫ (α_ _ _ _).hom)]
  simp only [Category.assoc]
  rw [← cancel_mono ((α_ _ _ _).inv ≫ (lunitInvNaturality (runitInv r)).hom ▷ (𝟙 (unitObj B) ⊗ₘ runit r) ≫ (α_ _ _ _).hom ≫
    lunitInv r ◁ (tensorLeftComp (unitObj B) (runitInv r) (runit r)).hom)]
  simp only [Category.assoc]
  rw [hn]
  simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom, Category.comp_id]

/-- **V1'**: the inverse square of `R` at `E` is the vertical mate of the inverse square of `R•` at `E` along `R ⊣ R•`
(`runitCounit_isModif`, `eq_vmate_of_whiskerLeft` with the triangle `runitInv_left_triangle`). -/
theorem runitNat_symm_eq_vmate {R R' : B} (E : R ⟶ R') :
    (runitNat E).symm = vmate (runitUnit R).symm (runitCounit R').symm (runitInvNaturality E).symm := by
  have M : E ◁ (runitCounit R').hom ≫ (ρ_ E).hom ≫ (λ_ E).inv =
      ((α_ _ _ _).inv ≫ (runitInvNaturality E).hom ▷ runit R' ≫ (α_ _ _ _).hom ≫ runitInv R ◁ (runitNat E).hom ≫
        (α_ _ _ _).inv) ≫ (runitCounit R).hom ▷ E := (runitCounit_isModif E).eq
  simp only [Category.assoc] at M
  have M' : (α_ _ _ _).inv ≫ (runitInvNaturality E).hom ▷ runit R' ≫ (α_ _ _ _).hom ≫ runitInv R ◁ (runitNat E).hom =
      E ◁ (runitCounit R').hom ≫ (ρ_ E).hom ≫ (λ_ E).inv ≫ (runitCounit R).inv ▷ E ≫ (α_ _ _ _).hom := by
    rw [← cancel_mono ((α_ _ _ _).inv ≫ (runitCounit R).hom ▷ E)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight, Category.comp_id]
    exact M.symm
  apply eq_vmate_of_whiskerLeft (runitUnit R).symm (runitCounit R).symm
  · simpa using runitInv_left_triangle R
  simp only [Iso.symm_hom, Iso.symm_inv]
  rw [← cancel_mono (runitInv R ◁ (runitNat E).hom), whiskerLeft_inv_hom]
  simp only [Category.assoc]
  rw [M']
  simp only [whiskerLeft_inv_hom_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
    Iso.inv_hom_id]

/-- The unit of the whiskered equivalence `U_X ⊗ R_Y ⊣ U_X ⊗ R•_Y` is `whiskerLeftEquivUnit` of the unit of `R_Y`
(the `MonoidalBicategory` form of `runitUnitW_eq_whiskerLeftEquivUnit`, which is stated under `SyllepticMonoidalBicategory`). -/
theorem runitUnitW_eq_whiskerLeftEquivUnit_gen (X Y : B) :
    runitUnitW X Y = whiskerLeftEquivUnit X (runitUnit Y) := by
  ext
  simp only [runitUnitW, whiskerLeftEquivUnit, tensorIdIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc]
  rfl

/-- **(U)**: the unit of `(U ⊗ R•_r) ⊣ (U ⊗ R_r)` followed by `runitInvTensor I r` is the unit of `R•_{I⊗r} ⊣ R_{I⊗r}`
followed by `rightTwoUnitor I r` (`runitInvTensor_eq_mate`, two interchanges, the whiskered triangle
`whiskerLeftEquiv_left_triangle` of `R_r`). -/
theorem whiskerLeftEquivUnit_runitInvTensor_eq (r : B) :
    whiskerLeftEquivUnit (unitObj B) (runitCounit r).symm ≪≫
        whiskerRightIso (runitInvTensor (unitObj B) r) (𝟙 (unitObj B) ⊗ₘ runit r) =
      (runitCounit (unitObj B ⊗ r)).symm ≪≫ whiskerLeftIso (runitInv (unitObj B ⊗ r)) (rightTwoUnitor (unitObj B) r) ≪≫
        (α_ _ _ _).symm := by
  have tri := whiskerLeftEquiv_left_triangle (unitObj B) (runitUnit r) (runitCounit r) (runit_left_triangle r)
  have hc : whiskerLeftEquivCounit (unitObj B) (runitCounit r) =
      (whiskerLeftEquivUnit (unitObj B) (runitCounit r).symm).symm := by
    rw [← whiskerLeftEquivCounit_symm_unit, Iso.symm_symm_eq]
  rw [← runitUnitW_eq_whiskerLeftEquivUnit_gen, hc] at tri
  simp only [Iso.symm_hom] at tri
  have tri' : (𝟙 (unitObj B) ⊗ₘ runit r) ◁ (whiskerLeftEquivUnit (unitObj B) (runitCounit r).symm).hom ≫
      (α_ _ _ _).inv ≫ (runitUnitW (unitObj B) r).inv ▷ (𝟙 (unitObj B) ⊗ₘ runit r) =
      (ρ_ _).hom ≫ (λ_ _).inv := by
    rw [← cancel_epi ((runitUnitW (unitObj B) r).hom ▷ (𝟙 (unitObj B) ⊗ₘ runit r) ≫ (α_ _ _ _).hom ≫
      (𝟙 (unitObj B) ⊗ₘ runit r) ◁ (whiskerLeftEquivUnit (unitObj B) (runitCounit r).symm).inv)]
    simp only [Category.assoc]
    conv_rhs => rw [reassoc_of% tri]
    simp only [whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, runitInvTensor_eq_mate, varSrcFirst,
    varTgtLast, whiskerLeft_comp, comp_whiskerRight]
  rw [show runitCounitC (unitObj B ⊗ r) = runitCounit (unitObj B ⊗ r) from rfl]
  calc _ = 𝟙 _ ⊗≫ (𝟙 (unitObj B ⊗ r) ◁ (whiskerLeftEquivUnit (unitObj B) (runitCounit r).symm).hom ≫
            (runitCounit (unitObj B ⊗ r)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ runitInv r) ≫ (𝟙 (unitObj B) ⊗ₘ runit r))) ⊗≫
          runitInv (unitObj B ⊗ r) ◁
            ((rightTwoUnitor (unitObj B) r).hom ▷ ((𝟙 (unitObj B) ⊗ₘ runitInv r) ≫ (𝟙 (unitObj B) ⊗ₘ runit r))) ⊗≫
          runitInv (unitObj B ⊗ r) ◁ assoc (unitObj B) r (unitObj B) ◁
            ((runitUnitW (unitObj B) r).inv ▷ (𝟙 (unitObj B) ⊗ₘ runit r)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((runitCounit (unitObj B ⊗ r)).inv ▷ 𝟙 _ ≫
            (runitInv (unitObj B ⊗ r) ≫ runit (unitObj B ⊗ r)) ◁
              (whiskerLeftEquivUnit (unitObj B) (runitCounit r).symm).hom) ⊗≫
          runitInv (unitObj B ⊗ r) ◁
            ((rightTwoUnitor (unitObj B) r).hom ▷ ((𝟙 (unitObj B) ⊗ₘ runitInv r) ≫ (𝟙 (unitObj B) ⊗ₘ runit r))) ⊗≫
          runitInv (unitObj B ⊗ r) ◁ assoc (unitObj B) r (unitObj B) ◁
            ((runitUnitW (unitObj B) r).inv ▷ (𝟙 (unitObj B) ⊗ₘ runit r)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (runitCounit (unitObj B ⊗ r)).inv ▷ 𝟙 _ ⊗≫
          runitInv (unitObj B ⊗ r) ◁
            (runit (unitObj B ⊗ r) ◁ (whiskerLeftEquivUnit (unitObj B) (runitCounit r).symm).hom ≫
              (rightTwoUnitor (unitObj B) r).hom ▷ ((𝟙 (unitObj B) ⊗ₘ runitInv r) ≫ (𝟙 (unitObj B) ⊗ₘ runit r))) ⊗≫
          runitInv (unitObj B ⊗ r) ◁ assoc (unitObj B) r (unitObj B) ◁
            ((runitUnitW (unitObj B) r).inv ▷ (𝟙 (unitObj B) ⊗ₘ runit r)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (runitCounit (unitObj B ⊗ r)).inv ▷ 𝟙 _ ⊗≫
          runitInv (unitObj B ⊗ r) ◁
            ((rightTwoUnitor (unitObj B) r).hom ▷ 𝟙 _ ≫
              (assoc (unitObj B) r (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit r)) ◁
                (whiskerLeftEquivUnit (unitObj B) (runitCounit r).symm).hom) ⊗≫
          runitInv (unitObj B ⊗ r) ◁ assoc (unitObj B) r (unitObj B) ◁
            ((runitUnitW (unitObj B) r).inv ▷ (𝟙 (unitObj B) ⊗ₘ runit r)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (runitCounit (unitObj B ⊗ r)).inv ▷ 𝟙 _ ⊗≫
          runitInv (unitObj B ⊗ r) ◁ (rightTwoUnitor (unitObj B) r).hom ▷ 𝟙 _ ⊗≫
          runitInv (unitObj B ⊗ r) ◁ assoc (unitObj B) r (unitObj B) ◁
            ((𝟙 (unitObj B) ⊗ₘ runit r) ◁ (whiskerLeftEquivUnit (unitObj B) (runitCounit r).symm).hom ≫
              (α_ _ _ _).inv ≫ (runitUnitW (unitObj B) r).inv ▷ (𝟙 (unitObj B) ⊗ₘ runit r)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (runitCounit (unitObj B ⊗ r)).inv ▷ 𝟙 _ ⊗≫
          runitInv (unitObj B ⊗ r) ◁ (rightTwoUnitor (unitObj B) r).hom ▷ 𝟙 _ ⊗≫
          runitInv (unitObj B ⊗ r) ◁ assoc (unitObj B) r (unitObj B) ◁ ((ρ_ _).hom ≫ (λ_ _).inv) ⊗≫ 𝟙 _ := by
        rw [tri']
    _ = _ := by bicategory

/-- **The massage**: the vertical mate (along `R_r ⊣ R•_r`) of the right-hand side of (L-id) is the right-hand side of (L-src):
the conjugation by `lunitInvTensor'` moves out (`vmate_conj_upper`), `runitInvTensor` moves into the unit (`vmate_transport`),
the unit is rewritten by (U), the extension by `assoc` splits off (`vmate_extend`), and the core is V1'. -/
theorem vmate_lunitInv_runitInv_rhs (r : B) :
    vmate (runitUnit r).symm (whiskerLeftEquivUnit (unitObj B) (runitCounit r).symm)
      (whiskerLeftIso (runitInv r) (lunitInvTensor' r (unitObj B)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (runitInvNaturality (lunitInv r)).symm (assoc (unitObj B) r (unitObj B)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (lunitInv r) (runitInvTensor (unitObj B) r).symm) =
      (runitNat (lunitInv r)).symm ≪≫ whiskerLeftIso (lunitInv r ⊗ₘ 𝟙 (unitObj B)) (rightTwoUnitor (unitObj B) r) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (lunitInvTensor' r (unitObj B)).symm (𝟙 (unitObj B) ⊗ₘ runit r) := by
  have hX : (whiskerLeftIso (runitInv r) (lunitInvTensor' r (unitObj B)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (runitInvNaturality (lunitInv r)).symm (assoc (unitObj B) r (unitObj B)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (lunitInv r) (runitInvTensor (unitObj B) r).symm) =
      whiskerLeftIso (runitInv r) (lunitInvTensor' r (unitObj B)) ≪≫
        ((((α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (lunitInv r)).symm (assoc (unitObj B) r (unitObj B))) ≪≫
          α_ _ _ _) ≪≫ whiskerLeftIso (lunitInv r) (runitInvTensor (unitObj B) r).symm) := by
    simp only [Iso.trans_assoc]
  rw [hX, vmate_conj_upper, vmate_transport, Iso.symm_symm_eq, whiskerLeftEquivUnit_runitInvTensor_eq, vmate_extend,
    ← runitNat_symm_eq_vmate]
  simp only [Iso.trans_assoc]

/-- **(L-src) The `L•`-letter of the source carry at `R_r`**: the naturality of `L•` at `R_r` is the inverse naturality of
`R` at `L•_r`, the 2-unitor `ρ_{I,r}` and `lunitInvTensor' r I` read backwards. The exact mirror of (L-id)
`lunitInvNaturality_runitInv_eq` (UnitLoop) with `R_r` for `R•_r`, and proved from it by mates along `R_r ⊣ R•_r`: the
square is the vertical mate of the square at `R•_r` (`lunitInvNaturality_runit_eq_vmate`), and the mate of the right-hand
side of (L-id) is the right-hand side here (`vmate_lunitInv_runitInv_rhs`). -/
theorem lunitInvNaturality_runit_eq (r : B) :
    lunitInvNaturality (runit r) =
      (runitNat (lunitInv r)).symm ≪≫ whiskerLeftIso (lunitInv r ⊗ₘ 𝟙 (unitObj B)) (rightTwoUnitor (unitObj B) r) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (lunitInvTensor' r (unitObj B)).symm (𝟙 (unitObj B) ⊗ₘ runit r) := by
  rw [lunitInvNaturality_runit_eq_vmate, lunitInvNaturality_runitInv_eq, vmate_lunitInv_runitInv_rhs]

/-- (L-src) as a modification axiom. -/
theorem lunitInvNaturality_runit_isModif (r : B) :
    IsModif (compNat (runitNat (lunitInv r)).symm (ρ_ (runit (unitObj B ⊗ r)) ≪≫ rightTwoUnitor (unitObj B) r))
      (lunitInvNaturality (runit r)) (ρ_ (lunitInv r)).hom (lunitInvTensor' r (unitObj B)).inv := by
  unfold IsModif
  rw [lunitInvNaturality_runit_eq]
  simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  bicategory

/-- The naturality of `a` at `(S, U_r, U_I)` against that of `a•`, through the counits of `a` at `(I, r, I)` and
`((z₁ ⊗ z₂), r, I)` (`assocCounit_isModif`, solved for `a• ◁ (assocNat)⁻¹`; a0426's `hε`). -/
theorem assocInv_whiskerLeft_assocNat_inv {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B) :
    (assocCounit (unitObj B) r (unitObj B)).inv ▷ (S ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
        assocInv (unitObj B) r (unitObj B) ◁ (assocNat S (𝟙 r) (𝟙 (unitObj B))).inv =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ (S ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) ◁ (assocCounit (z₁ ⊗ z₂) r (unitObj B)).inv ≫
        (α_ _ _ _).inv ≫ (assocInvNat S (𝟙 r) (𝟙 (unitObj B))).hom ▷ assoc (z₁ ⊗ z₂) r (unitObj B) ≫ (α_ _ _ _).hom := by
  have h := (assocCounit_isModif S (𝟙 r) (𝟙 (unitObj B))).eq
  simp only [compNat_hom, idNat_hom, Category.assoc] at h
  have h' : (α_ _ _ _).inv ≫ (assocInvNat S (𝟙 r) (𝟙 (unitObj B))).hom ▷ assoc (z₁ ⊗ z₂) r (unitObj B) ≫ (α_ _ _ _).hom ≫
      assocInv (unitObj B) r (unitObj B) ◁ (assocNat S (𝟙 r) (𝟙 (unitObj B))).hom =
    (S ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) ◁ (assocCounit (z₁ ⊗ z₂) r (unitObj B)).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
      (assocCounit (unitObj B) r (unitObj B)).inv ▷ (S ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom := by
    rw [reassoc_of% h]
    simp only [hom_inv_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← cancel_mono (assocInv (unitObj B) r (unitObj B) ◁ (assocNat S (𝟙 r) (𝟙 (unitObj B))).hom),
    ← cancel_epi ((assocCounit (unitObj B) r (unitObj B)).hom ▷ (S ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))))]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_inv_hom, Category.comp_id]
  rw [h']
  simp only [whiskerLeft_inv_hom_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]

/-- The regroup cell produced by the pasting of the three letters. -/
def srcRegroupCell' {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B) :
    ((lunitInv r ≫ (S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) ⊗ₘ 𝟙 (unitObj B)) ≫ srcNest z₁ z₂ r (unitObj B) ⟶
      lunitInv (r ⊗ unitObj B) ≫ (S ⊗ₘ 𝟙 (r ⊗ unitObj B)) ≫ assoc z₁ z₂ (r ⊗ unitObj B) :=
  (tensorRightComp (lunitInv r) ((S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) (unitObj B)).inv ▷ srcNest z₁ z₂ r (unitObj B) ≫
    (α_ (lunitInv r ⊗ₘ 𝟙 (unitObj B)) (((S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) ⊗ₘ 𝟙 (unitObj B)) (srcNest z₁ z₂ r (unitObj B))).hom ≫
    (lunitInv r ⊗ₘ 𝟙 (unitObj B)) ◁ (tensorRightComp (S ⊗ₘ 𝟙 r) (assoc z₁ z₂ r) (unitObj B)).inv ▷ srcNest z₁ z₂ r (unitObj B) ≫
    (lunitInv r ⊗ₘ 𝟙 (unitObj B)) ◁
      (α_ ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 (unitObj B)) (assoc z₁ z₂ r ⊗ₘ 𝟙 (unitObj B)) (srcNest z₁ z₂ r (unitObj B))).hom ≫
    (lunitInv r ⊗ₘ 𝟙 (unitObj B)) ◁ ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 (unitObj B)) ◁ (pentagonator z₁ z₂ r (unitObj B)).hom ≫
    (lunitInv r ⊗ₘ 𝟙 (unitObj B)) ◁
      (α_ ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 (unitObj B)) (assoc (z₁ ⊗ z₂) r (unitObj B)) (assoc z₁ z₂ (r ⊗ unitObj B))).inv ≫
    (lunitInv r ⊗ₘ 𝟙 (unitObj B)) ◁
      ((assocNat S (𝟙 r) (𝟙 (unitObj B))).hom ≫
        (whiskerLeftIso (assoc (unitObj B) r (unitObj B)) (tensorIdRight S r (unitObj B)).symm).inv) ▷
          assoc z₁ z₂ (r ⊗ unitObj B) ≫
    (lunitInv r ⊗ₘ 𝟙 (unitObj B)) ◁
      (α_ (assoc (unitObj B) r (unitObj B)) (S ⊗ₘ 𝟙 (r ⊗ unitObj B)) (assoc z₁ z₂ (r ⊗ unitObj B))).hom ≫
    (α_ (lunitInv r ⊗ₘ 𝟙 (unitObj B)) (assoc (unitObj B) r (unitObj B))
      ((S ⊗ₘ 𝟙 (r ⊗ unitObj B)) ≫ assoc z₁ z₂ (r ⊗ unitObj B))).inv ≫
    (lunitInvTensor' r (unitObj B)).inv ▷ ((S ⊗ₘ 𝟙 (r ⊗ unitObj B)) ≫ assoc z₁ z₂ (r ⊗ unitObj B))

/-- The `.hom` form of `assocInv_whiskerLeft_assocNat_inv`. -/
theorem assocInv_whiskerLeft_assocNat_hom {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B) :
    assocInv (unitObj B) r (unitObj B) ◁ (assocNat S (𝟙 r) (𝟙 (unitObj B))).hom =
      (α_ _ _ _).inv ≫ (assocInvNat S (𝟙 r) (𝟙 (unitObj B))).inv ▷ assoc (z₁ ⊗ z₂) r (unitObj B) ≫ (α_ _ _ _).hom ≫
        (S ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) ◁ (assocCounit (z₁ ⊗ z₂) r (unitObj B)).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (assocCounit (unitObj B) r (unitObj B)).inv ▷ (S ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom := by
  rw [← cancel_mono (assocInv (unitObj B) r (unitObj B) ◁ (assocNat S (𝟙 r) (𝟙 (unitObj B))).inv), whiskerLeft_hom_inv]
  simp only [Category.assoc]
  rw [assocInv_whiskerLeft_assocNat_inv]
  simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, inv_hom_whiskerRight_assoc,
    Iso.inv_hom_id]

section Ident

variable {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B)

set_option hygiene false in
local notation "𝐈" => unitObj B
set_option hygiene false in
local notation "T₁" => (tensorRightComp (lunitInv r) ((S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) (unitObj B)).inv
set_option hygiene false in
local notation "T₂" => (tensorRightComp (S ⊗ₘ 𝟙 r) (assoc z₁ z₂ r) (unitObj B)).inv
set_option hygiene false in
local notation "LT" => (lunitInvTensor r (unitObj B)).hom
set_option hygiene false in
local notation "AN" => (assocNat S (𝟙 r) (𝟙 (unitObj B))).hom
set_option hygiene false in
local notation "AIN" => (assocInvNat S (𝟙 r) (𝟙 (unitObj B))).inv
set_option hygiene false in
local notation "tI" => (tensorIdRight S r (unitObj B)).hom
set_option hygiene false in
local notation "P" => (pentagonator z₁ z₂ r (unitObj B)).hom
set_option hygiene false in
local notation "ε'" => (assocCounit (z₁ ⊗ z₂) r (unitObj B)).hom
set_option hygiene false in
local notation "εI" => (assocCounit (unitObj B) r (unitObj B)).hom
set_option hygiene false in
local notation "εIi" => (assocCounit (unitObj B) r (unitObj B)).inv
set_option hygiene false in
local notation "L" => lunitInv r ⊗ₘ 𝟙 (unitObj B)
set_option hygiene false in
local notation "Li" => lunitInv (r ⊗ unitObj B)
set_option hygiene false in
local notation "aI" => assoc (unitObj B) r (unitObj B)
set_option hygiene false in
local notation "aIi" => assocInv (unitObj B) r (unitObj B)
set_option hygiene false in
local notation "a'" => assoc (z₁ ⊗ z₂) r (unitObj B)
set_option hygiene false in
local notation "a'i" => assocInv (z₁ ⊗ z₂) r (unitObj B)
set_option hygiene false in
local notation "SS" => (S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 (unitObj B)
set_option hygiene false in
local notation "aZ" => assoc z₁ z₂ r ⊗ₘ 𝟙 (unitObj B)
set_option hygiene false in
local notation "N" => assoc z₁ (z₂ ⊗ r) (unitObj B) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (unitObj B))
set_option hygiene false in
local notation "A₀" => S ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))
set_option hygiene false in
local notation "A" => S ⊗ₘ 𝟙 (r ⊗ unitObj B)
set_option hygiene false in
local notation "Z" => assoc z₁ z₂ (r ⊗ unitObj B)

set_option maxHeartbeats 1000000 in
/-- **The assembled regroup cell is `(srcRegroup S r I)⁻¹`**: the `L•`-letter's `lunitInvTensor'` is `lunitInvTensor` mated
through the counit of `a_{I,r,I}`, the interchange letter's `assocNat` is `assocInvNat⁻¹` through the two counits
(`assocInv_whiskerLeft_assocNat_hom`), the counits of `a_{I,r,I}` cancel, and four interchanges put the letters in the
order of `srcRegroup`. -/
theorem srcRegroup_inv_eq : (srcRegroup S r (unitObj B)).inv = srcRegroupCell' S r := by
  simp only [srcRegroup, srcRegroupCell', lunitInvTensor', varTgtLast, tensorRightComp₃, srcNest, bicategoricalIsoComp,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Iso.refl_hom,
    Iso.symm_symm_eq, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight,
    id_whiskerRight]
  symm
  calc _ = 𝟙 _ ⊗≫ T₁ ▷ N ⊗≫ L ◁ (T₂ ▷ N) ⊗≫
        (L ◁ (SS ◁ P ⊗≫ AN ▷ Z ⊗≫ (aI ◁ tI) ▷ Z) ≫ LT ▷ ((aI ≫ A) ≫ Z)) ⊗≫
        Li ◁ (εI ▷ (A ≫ Z)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ T₁ ▷ N ⊗≫ L ◁ (T₂ ▷ N) ⊗≫
        (LT ▷ (SS ≫ aZ ≫ N) ≫ (Li ≫ aIi) ◁ (SS ◁ P ⊗≫ AN ▷ Z ⊗≫ (aI ◁ tI) ▷ Z)) ⊗≫
        Li ◁ (εI ▷ (A ≫ Z)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ T₁ ▷ N ⊗≫ L ◁ (T₂ ▷ N) ⊗≫ LT ▷ (SS ≫ aZ ≫ N) ⊗≫ Li ◁ (aIi ◁ (SS ◁ P)) ⊗≫
        Li ◁ ((aIi ◁ AN) ▷ Z) ⊗≫ Li ◁ (aIi ◁ ((aI ◁ tI) ▷ Z)) ⊗≫ Li ◁ (εI ▷ (A ≫ Z)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ T₁ ▷ N ⊗≫ L ◁ (T₂ ▷ N) ⊗≫ LT ▷ (SS ≫ aZ ≫ N) ⊗≫ Li ◁ (aIi ◁ (SS ◁ P)) ⊗≫
        Li ◁ (AIN ▷ (a' ≫ Z)) ⊗≫ Li ◁ (A₀ ◁ (ε' ▷ Z)) ⊗≫
        Li ◁ ((εIi ▷ A₀ ≫ (aIi ≫ aI) ◁ tI ≫ εI ▷ A) ▷ Z) ⊗≫ 𝟙 _ := by
        rw [assocInv_whiskerLeft_assocNat_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ T₁ ▷ N ⊗≫ L ◁ (T₂ ▷ N) ⊗≫ LT ▷ (SS ≫ aZ ≫ N) ⊗≫ Li ◁ (aIi ◁ (SS ◁ P)) ⊗≫
        Li ◁ (AIN ▷ (a' ≫ Z)) ⊗≫ Li ◁ (A₀ ◁ (ε' ▷ Z)) ⊗≫
        Li ◁ ((εIi ▷ A₀ ≫ εI ▷ A₀ ≫ 𝟙 _ ◁ tI) ▷ Z) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ T₁ ▷ N ⊗≫ L ◁ (T₂ ▷ N) ⊗≫ LT ▷ (SS ≫ aZ ≫ N) ⊗≫
        Li ◁ ((aIi ≫ SS) ◁ P ≫ AIN ▷ (a' ≫ Z)) ⊗≫ Li ◁ (A₀ ◁ (ε' ▷ Z)) ⊗≫ Li ◁ (tI ▷ Z) ⊗≫ 𝟙 _ := by
        rw [inv_hom_whiskerRight_assoc]
        bicategory
    _ = 𝟙 _ ⊗≫ T₁ ▷ N ⊗≫ L ◁ (T₂ ▷ N) ⊗≫ LT ▷ (SS ≫ aZ ≫ N) ⊗≫
        Li ◁ (AIN ▷ (aZ ≫ N) ≫ (A₀ ≫ a'i) ◁ P) ⊗≫ Li ◁ (A₀ ◁ (ε' ▷ Z)) ⊗≫ Li ◁ (tI ▷ Z) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ T₁ ▷ N ⊗≫ L ◁ (T₂ ▷ N) ⊗≫ LT ▷ (SS ≫ aZ ≫ N) ⊗≫ Li ◁ (AIN ▷ (aZ ≫ N)) ⊗≫
        Li ◁ (A₀ ◁ (a'i ◁ P ⊗≫ ε' ▷ Z) ≫ tI ▷ (𝟙 _ ≫ Z)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ T₁ ▷ N ⊗≫ L ◁ (T₂ ▷ N) ⊗≫ LT ▷ (SS ≫ aZ ≫ N) ⊗≫ Li ◁ (AIN ▷ (aZ ≫ N)) ⊗≫
        Li ◁ (tI ▷ (a'i ≫ aZ ≫ N) ≫ A ◁ (a'i ◁ P ⊗≫ ε' ▷ Z)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

end Ident

theorem srcBottomPast_runit_bare {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B) :
    (Iso.refl (lunitInv r ≫ (S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r)).inv ▷ 𝟙 (z₁ ⊗ (z₂ ⊗ r)) ≫
      (α_ (lunitInv r) ((S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) (𝟙 (z₁ ⊗ (z₂ ⊗ r)))).hom ≫
      lunitInv r ◁ (Iso.refl ((S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r)).inv ▷ 𝟙 (z₁ ⊗ (z₂ ⊗ r)) ≫
      lunitInv r ◁ (α_ (S ⊗ₘ 𝟙 r) (assoc z₁ z₂ r) (𝟙 (z₁ ⊗ (z₂ ⊗ r)))).hom ≫
      lunitInv r ◁ (S ⊗ₘ 𝟙 r) ◁ ((ρ_ (assoc z₁ z₂ r)).hom ≫ (λ_ (assoc z₁ z₂ r)).inv) ≫
      lunitInv r ◁ (α_ (S ⊗ₘ 𝟙 r) (𝟙 ((z₁ ⊗ z₂) ⊗ r)) (assoc z₁ z₂ r)).inv ≫
      lunitInv r ◁ ((ρ_ (S ⊗ₘ 𝟙 r)).hom ≫ (λ_ (S ⊗ₘ 𝟙 r)).inv) ▷ assoc z₁ z₂ r ≫
      lunitInv r ◁ (α_ (𝟙 (unitObj B ⊗ r)) (S ⊗ₘ 𝟙 r) (assoc z₁ z₂ r)).hom ≫
      (α_ (lunitInv r) (𝟙 (unitObj B ⊗ r)) ((S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r)).inv ≫
      (ρ_ (lunitInv r)).hom ▷ ((S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) =
    (ρ_ (lunitInv r ≫ (S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r)).hom := by
  simp only [Iso.refl_inv, id_whiskerRight, Category.id_comp, whiskerLeft_id]
  bicategory

/-- **(U') as a modification axiom, assembled**: the inverse naturality of `R` at `srcAt S r` followed by the `ρ`-cocycle
`rhoComp` is a modification to the carry `srcBottomPast S (runit r)` along `(srcRegroup S r I)⁻¹`, with bare cell `ρ`. -/
theorem srcBottomPast_runit_isModif_asm {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B) :
    IsModif (compNat (runitNat (srcAt S r)).symm (ρ_ (runit (z₁ ⊗ (z₂ ⊗ r))) ≪≫ rhoComp z₁ z₂ r))
      (srcBottomPast S (runit r)) (ρ_ (srcAt S r)).hom (srcRegroup S r (unitObj B)).inv := by
  have hT₁ := IsModif.symm (θ := Iso.refl _) (θ' := tensorRightComp (lunitInv r) ((S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) (unitObj B))
    (runitNat_symm_isModif (lunitInv r) ((S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r))
  have hT₂ := IsModif.symm (θ := Iso.refl _) (θ' := tensorRightComp (S ⊗ₘ 𝟙 r) (assoc z₁ z₂ r) (unitObj B))
    (runitNat_symm_isModif (S ⊗ₘ 𝟙 r) (assoc z₁ z₂ r))
  have ha := slotKappa_runit_isModif z₁ z₂ r
  have hS0 := blockInterchange_runit_isModif S r
  rw [compNat_conj_lower₂] at hS0
  have hS := IsModif.unconjLower _ hS0
  have hL := lunitInvNaturality_runit_isModif r
  have H₁ := hT₁.whiskerRight (ρ_ (runit (z₁ ⊗ (z₂ ⊗ r))) ≪≫ rhoComp z₁ z₂ r)
  have H₂ := (IsModif.associator (runitNat (lunitInv r)).symm (runitNat ((S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r)).symm
    (ρ_ (runit (z₁ ⊗ (z₂ ⊗ r))) ≪≫ rhoComp z₁ z₂ r))
  have H₃ := ((hT₂.whiskerRight (ρ_ (runit (z₁ ⊗ (z₂ ⊗ r))) ≪≫ rhoComp z₁ z₂ r)).whiskerLeft
    (runitNat (lunitInv r)).symm)
  have H₄ := (IsModif.associator (runitNat (S ⊗ₘ 𝟙 r)).symm (runitNat (assoc z₁ z₂ r)).symm
    (ρ_ (runit (z₁ ⊗ (z₂ ⊗ r))) ≪≫ rhoComp z₁ z₂ r)).whiskerLeft (runitNat (lunitInv r)).symm
  have H₅ := (ha.whiskerLeft (runitNat (S ⊗ₘ 𝟙 r)).symm).whiskerLeft (runitNat (lunitInv r)).symm
  have H₆ := (IsModif.associator_inv (runitNat (S ⊗ₘ 𝟙 r)).symm
    (ρ_ (runit ((z₁ ⊗ z₂) ⊗ r)) ≪≫ rightTwoUnitor (z₁ ⊗ z₂) r) (slotKappa z₁ z₂ (runit r))).whiskerLeft
    (runitNat (lunitInv r)).symm
  have H₇ := ((hS.whiskerRight (slotKappa z₁ z₂ (runit r))).whiskerLeft (runitNat (lunitInv r)).symm)
  have H₈ := (IsModif.associator (ρ_ (runit (unitObj B ⊗ r)) ≪≫ rightTwoUnitor (unitObj B) r)
    (blockInterchange S (runit r)) (slotKappa z₁ z₂ (runit r))).whiskerLeft (runitNat (lunitInv r)).symm
  have H₉ := IsModif.associator_inv (runitNat (lunitInv r)).symm
    (ρ_ (runit (unitObj B ⊗ r)) ≪≫ rightTwoUnitor (unitObj B) r)
    (compNat (blockInterchange S (runit r)) (slotKappa z₁ z₂ (runit r)))
  have H₁₀ := hL.whiskerRight (compNat (blockInterchange S (runit r)) (slotKappa z₁ z₂ (runit r)))
  have H := H₁.comp (H₂.comp (H₃.comp (H₄.comp (H₅.comp (H₆.comp (H₇.comp (H₈.comp (H₉.comp H₁₀))))))))
  rw [← srcBottomPast_eq_compNat] at H
  refine IsModif.congr_cell H ?_ ?_
  · exact srcBottomPast_runit_bare S r
  · rw [srcRegroup_inv_eq]
    simp only [srcRegroupCell', whiskerLeftIso_inv, Iso.symm_inv]

/-- **(U') The carry of a source past the right unitor of its rest**: `srcBottomPast S (runit r)` is the inverse regrouping
at the unit rest, the inverse naturality of `R` at the source insertion `srcAt S r`, and the `ρ`-cocycle `rhoComp` (the
mirror of a0426's `srcBottomPast_runitInv`; the three letters `lunitInvNaturality_runit_eq` (L•), `blockInterchange_runit_eq_general`
(S), `slotKappa_runit_isModif` (a), pasted as modification axioms in `srcBottomPast_runit_isModif_asm`, the regroup cell
identified by `srcRegroup_inv_eq`). -/
theorem srcBottomPast_runit {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B) :
    srcBottomPast S (runit r) =
      whiskerLeftIso (runit r) (ρ_ (srcAt S r)).symm ≪≫
        compNat (runitNat (srcAt S r)).symm (ρ_ (runit (z₁ ⊗ (z₂ ⊗ r))) ≪≫ rhoComp z₁ z₂ r) ≪≫
        whiskerRightIso (srcRegroup S r (unitObj B)).symm (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ runit r)) := by
  have H := srcBottomPast_runit_isModif_asm S r
  unfold IsModif at H
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [← H, whiskerLeft_inv_hom_assoc]

/-- (U') as a modification axiom: the letter `R_r` passing the regrouped source `(src_r ⊗ U_I) ⊙ Φ_I` by the naturality of
`R` at `src_r` and the `ρ`-cocycle `rhoComp` (bare word `src_r ⊙ 𝟙`), and passing `src_{r⊗I}` by its carry (bare word
`src_r`), with the right unitor on the bare side and the inverse regrouping `srcRegroup S r I` on the slot side — the
form the unit layer of the slot opening consumes. -/
theorem srcBottomPast_runit_isModif {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B) :
    IsModif (compNat (runitNat (srcAt S r)).symm (ρ_ (runit (z₁ ⊗ (z₂ ⊗ r))) ≪≫ rhoComp z₁ z₂ r))
      (srcBottomPast S (runit r)) (ρ_ (srcAt S r)).hom (srcRegroup S r (unitObj B)).inv := by
  unfold IsModif
  rw [srcBottomPast_runit]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeft_hom_inv_assoc]

end MonoidalBicategory

end Cattrace
