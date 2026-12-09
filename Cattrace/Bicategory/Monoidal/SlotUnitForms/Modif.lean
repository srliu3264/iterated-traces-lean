import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.WhiskerNatLean

/-!
# The slot bricks at the closed slot, part `Modif`: the `IsModif` calculus of the mates and tensorators

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (ad855): the modification axioms of the mates (V1)-(V4)
(`IsModif.varSrcFirst`, `varTgtFirst`, `varSrcLast`, `varTgtLast`), of the full reversal (`IsModif.fullMate`) and of the
composite units and counits (`IsModif.compUnit₂`, `compCounit₂`), in the componentwise calculus `IsModif`; the product
of two `IsModif`s (`IsModif.prod`); and the modification axioms of the tensorator pieces of `lowerTriangleOpen` /
`upperTriangleOpen` (`tensorRightComp_isModif`, `tensorRightComp_inv_isModif`, `tensorLeftComp_isModif`,
`tensorLeftComp_inv_isModif`), the inputs of `lowerTriangleOpen_natural` and `upperTriangleOpen_natural`.

v2 (ad855): the vertical whiskerings `IsModif.postWhisker`, `IsModif.preWhisker`; `postNat_whiskerLeft`, `postNat_whiskerRight`,
`idNat_prod`; the tensor-identity blocks `tensorIdLeft_blockInterchange`, `tensorIdRight_isModif`; the square ends
`compNat_whiskerLeft`, `compNat_whiskerRight`; `slotKappaInv_kappa`, `srcEventBox_isModif`, `slotPast_boxLower_isModif` and
**`slotPast_boxLower`** (the right twin of the main module's `slotPast_boxUpper`: `slotPast (f ⊗ₘ 𝟙 y₂) G ≪≫ (slotBoxLower f R ▷ _)
= (_ ◁ slotBoxLower f R') ≪≫ blockInterchange f (𝟙 y₂ ⊗ₘ G)`, under `[MonoidalBicategory B]`). Uses SlotRemovalSteps'
`blockInterchange_eq_postNat` (v10, under `[MonoidalBicategory B]`).

v3 (ad855, a1c63): `lunitInvNaturality_id`, `tensorRightComp_whiskerNatRight_isModif`, `lunitUnit_unitSq_isModif`,
`whiskerNatRight_idNat_unit`, `lunitAssocInv_isModif`, `lunitAssocInv_block_isModif`, `lunitInvTensor_block_isModif`,
`lunitInvTensor_isModif` (stage (2) of `lowerTriangleOpen` in the κ form); `middleTwoUnitorMirror_isModif`,
`tensorLeftComp₃_isModif`, `assocInvNat_middle_isModif`, `pentRev_isModif`, `pentVar₂Mirror_isModif` (the pentagon pieces,
with ModificationAxioms' `whiskerLeft/RightEquivCounit_isModif`); a1c63's `trComp₂₂_eq_whiskerNatRight`,
`tlComp₂₂_eq_whiskerNatLeft`, `whiskerNatRight_whiskerRightIso`, `pentSrcNat_unit_unit`, `pentTgtNat_unit_unit`,
`pentagonator_isModif_unit_unit`, `tensorIdRight_isModif_mid`, `assocInvNat_mid_isModif`,
`tensorRightComp₃_whiskerNatRight_isModif`, **`srcBottomPast_srcRegroup`**, `slotKappa_id`, **`srcBottomPast_id`**.

v4 (ad855): the assembly **`TwoDualizableData.lowerTriangleOpen_isModif`**, **`lowerTriangleOpen_natural`** (the interface
statement: `blockInterchange d.T G` conjugated by `lowerTriangleOpen` is the `compNat` of the two event moves) and G4's
corollary **`lowerTriangleOpen_slide`** (hom level); the conversions `whiskerNatRight_unitSwapIso`, `whiskerNatLeft_unitSwapIso`,
`map₂Iso_prod_refl`, `whiskerNatRight_runitNat_id`, `whiskerNatRight_assocNat_id`, `postNat_symm'`, `map₂Iso_symm'`,
`assocInvNat_tensorIdLeft`, `assocInvNat_tensorIdLeft'`, `pentIn_eq`, `sinkOut_eq`, `sinkIn_eq`, `map₂Iso_prod_trans`,
`map₂Iso_prod_symm`; the iso helpers `whiskerLeftIso_symm_self`, `whiskerLeftIso_self_symm`, `whiskerRightIso_symm_self`,
`whiskerRightIso_self_symm`, `whiskerLeftIso_refl'`, `whiskerRightIso_refl'`.

v5 (a1c63; a0426): `postNat_symm`, `IsModif.letter_hex`, `whiskerNatLeft_whiskerRightIso`, `slotKappa_nest_conj`,
`slotKappa_assocNat_conj`, `whiskerNatRight_assocNat_id_conj`, `nestNat_conj`, `pentSrcNat_unit_unit_rest`,
`pentTgtNat_unit_unit_rest`, `pentagonator_isModif_unit_unit_rest`, `whiskerNatRight_blockInterchange_id_conj`,
`assocInvNat_rest_isModif`, `srcRegroup_isModif_rest`, `srcBottomPast_srcRegroup_rest`; a0426's `srcAt`, `srcNest`,
`srcSwap` (canonical home) with `srcSwap_symm`, `srcRegroup_hex_src_eq`, **`srcRegroup_hex`** (the regrouped source carry in
hexagon form); `sinkBottomPast_id` (the unit law of the sink carry). -/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory (compNat)

section Variations

variable {C : Type u} [Bicategory.{w, v} C]

namespace IsModif

variable {X X₁ Y Y₁ W W₁ : C} {xf : X ⟶ X₁} {yf : Y ⟶ Y₁} {wf : W ⟶ W₁} {e : X ⟶ Y} {e₁ : X₁ ⟶ Y₁}
  {e' : Y ⟶ X} {e₁' : Y₁ ⟶ X₁}

/-- (V1) `varSrcFirst` preserves the modification axiom: if the counits `ε₁`, `ε` satisfy it from
`compNat e'N eN` to `idNat yf` and `θ₁ : e₁ ≫ F'₁ ≅ G₁`, `θ : e ≫ F' ≅ G` satisfy it from `compNat eN nF` to
`nG`, then `varSrcFirst ε₁ θ₁ : F'₁ ≅ e₁' ≫ G₁` and `varSrcFirst ε θ` satisfy it from `nF` to `compNat e'N nG`
(`lem_variation_of_modification` (V1), componentwise: unitor, whiskered counit, associator, whiskered `θ`). -/
theorem varSrcFirst {ε : e' ≫ e ≅ 𝟙 Y} {ε₁ : e₁' ≫ e₁ ≅ 𝟙 Y₁} {eN : xf ≫ e₁ ≅ e ≫ yf}
    {e'N : yf ≫ e₁' ≅ e' ≫ xf} (hε : IsModif (compNat e'N eN) (idNat yf) ε₁.hom ε.hom)
    {F' : Y ⟶ W} {F'₁ : Y₁ ⟶ W₁} {G : X ⟶ W} {G₁ : X₁ ⟶ W₁} {θ : e ≫ F' ≅ G} {θ₁ : e₁ ≫ F'₁ ≅ G₁}
    {nF : yf ≫ F'₁ ≅ F' ≫ wf} {nG : xf ≫ G₁ ≅ G ≫ wf} (hθ : IsModif (compNat eN nF) nG θ₁.hom θ.hom) :
    IsModif nF (compNat e'N nG) (Cattrace.varSrcFirst ε₁ θ₁).hom (Cattrace.varSrcFirst ε θ).hom := by
  unfold Cattrace.varSrcFirst
  exact (IsModif.leftUnitor_inv nF).comp ((hε.symm.whiskerRight nF).comp
    ((IsModif.associator e'N eN nF).comp (hθ.whiskerLeft e'N)))

/-- (V2) `varTgtFirst` preserves the modification axiom: from `θ₁ : F₁ ≅ e₁ ≫ G'₁`, `θ` satisfying it from `nF` to
`compNat eN nG`, `varTgtFirst ε₁ θ₁ : e₁' ≫ F₁ ≅ G'₁` and `varTgtFirst ε θ` satisfy it from `compNat e'N nF` to `nG`. -/
theorem varTgtFirst {ε : e' ≫ e ≅ 𝟙 Y} {ε₁ : e₁' ≫ e₁ ≅ 𝟙 Y₁} {eN : xf ≫ e₁ ≅ e ≫ yf}
    {e'N : yf ≫ e₁' ≅ e' ≫ xf} (hε : IsModif (compNat e'N eN) (idNat yf) ε₁.hom ε.hom)
    {F : X ⟶ W} {F₁ : X₁ ⟶ W₁} {G' : Y ⟶ W} {G'₁ : Y₁ ⟶ W₁} {θ : F ≅ e ≫ G'} {θ₁ : F₁ ≅ e₁ ≫ G'₁}
    {nF : xf ≫ F₁ ≅ F ≫ wf} {nG : yf ≫ G'₁ ≅ G' ≫ wf} (hθ : IsModif nF (compNat eN nG) θ₁.hom θ.hom) :
    IsModif (compNat e'N nF) nG (Cattrace.varTgtFirst ε₁ θ₁).hom (Cattrace.varTgtFirst ε θ).hom := by
  unfold Cattrace.varTgtFirst
  exact (hθ.whiskerLeft e'N).comp ((IsModif.associator_inv e'N eN nG).comp
    ((hε.whiskerRight nG).comp (IsModif.leftUnitor nG)))

/-- (V3) `varSrcLast` preserves the modification axiom: if the units `η₁`, `η` satisfy it from `idNat xf` to
`compNat eN e'N` and `θ₁ : F'₁ ≫ e₁ ≅ G₁`, `θ` satisfy it from `compNat nF eN` to `nG`, then
`varSrcLast η₁ θ₁ : F'₁ ≅ G₁ ≫ e₁'` and `varSrcLast η θ` satisfy it from `nF` to `compNat nG e'N`. -/
theorem varSrcLast {η : 𝟙 X ≅ e ≫ e'} {η₁ : 𝟙 X₁ ≅ e₁ ≫ e₁'} {eN : xf ≫ e₁ ≅ e ≫ yf}
    {e'N : yf ≫ e₁' ≅ e' ≫ xf} (hη : IsModif (idNat xf) (compNat eN e'N) η₁.hom η.hom)
    {F' : W ⟶ X} {F'₁ : W₁ ⟶ X₁} {G : W ⟶ Y} {G₁ : W₁ ⟶ Y₁} {θ : F' ≫ e ≅ G} {θ₁ : F'₁ ≫ e₁ ≅ G₁}
    {nF : wf ≫ F'₁ ≅ F' ≫ xf} {nG : wf ≫ G₁ ≅ G ≫ yf} (hθ : IsModif (compNat nF eN) nG θ₁.hom θ.hom) :
    IsModif nF (compNat nG e'N) (Cattrace.varSrcLast η₁ θ₁).hom (Cattrace.varSrcLast η θ).hom := by
  unfold Cattrace.varSrcLast
  exact (IsModif.rightUnitor_inv nF).comp ((hη.whiskerLeft nF).comp
    ((IsModif.associator_inv nF eN e'N).comp (hθ.whiskerRight e'N)))

/-- (V4) `varTgtLast` preserves the modification axiom: from `θ₁ : F₁ ≅ G'₁ ≫ e₁`, `θ` satisfying it from `nF` to
`compNat nG eN`, `varTgtLast η₁ θ₁ : F₁ ≫ e₁' ≅ G'₁` and `varTgtLast η θ` satisfy it from `compNat nF e'N` to `nG`. -/
theorem varTgtLast {η : 𝟙 X ≅ e ≫ e'} {η₁ : 𝟙 X₁ ≅ e₁ ≫ e₁'} {eN : xf ≫ e₁ ≅ e ≫ yf}
    {e'N : yf ≫ e₁' ≅ e' ≫ xf} (hη : IsModif (idNat xf) (compNat eN e'N) η₁.hom η.hom)
    {F : W ⟶ Y} {F₁ : W₁ ⟶ Y₁} {G' : W ⟶ X} {G'₁ : W₁ ⟶ X₁} {θ : F ≅ G' ≫ e} {θ₁ : F₁ ≅ G'₁ ≫ e₁}
    {nF : wf ≫ F₁ ≅ F ≫ yf} {nG : wf ≫ G'₁ ≅ G' ≫ xf} (hθ : IsModif nF (compNat nG eN) θ₁.hom θ.hom) :
    IsModif (compNat nF e'N) nG (Cattrace.varTgtLast η₁ θ₁).hom (Cattrace.varTgtLast η θ).hom := by
  unfold Cattrace.varTgtLast
  exact (hθ.whiskerRight e'N).comp ((IsModif.associator nG eN e'N).comp
    ((hη.symm.whiskerLeft nG).comp (IsModif.rightUnitor nG)))

/-- The full reversal `fullMate` preserves the modification axiom: if the counit `εF₁`, `εF` of `F` satisfies it from
`compNat F'N FN` to `idNat yf`, the unit `ηG₁`, `ηG` of `G` from `idNat xf` to `compNat GN G'N`, and `Γ₁ : F₁ ≅ G₁`,
`Γ : F ≅ G` from `FN` to `GN`, then `fullMate εF₁ ηG₁ Γ₁ : F₁' ≅ G₁'` and `fullMate εF ηG Γ` satisfy it from `F'N`
to `G'N` (`lem_variation_of_modification`, full reversal, componentwise). -/
theorem fullMate {F G : X ⟶ Y} {F₁ G₁ : X₁ ⟶ Y₁} {F' G' : Y ⟶ X} {F₁' G₁' : Y₁ ⟶ X₁}
    {εF : F' ≫ F ≅ 𝟙 Y} {εF₁ : F₁' ≫ F₁ ≅ 𝟙 Y₁} {ηG : 𝟙 X ≅ G ≫ G'} {ηG₁ : 𝟙 X₁ ≅ G₁ ≫ G₁'}
    {FN : xf ≫ F₁ ≅ F ≫ yf} {F'N : yf ≫ F₁' ≅ F' ≫ xf} {GN : xf ≫ G₁ ≅ G ≫ yf} {G'N : yf ≫ G₁' ≅ G' ≫ xf}
    (hε : IsModif (compNat F'N FN) (idNat yf) εF₁.hom εF.hom)
    (hη : IsModif (idNat xf) (compNat GN G'N) ηG₁.hom ηG.hom) {Γ : F ≅ G} {Γ₁ : F₁ ≅ G₁}
    (hΓ : IsModif FN GN Γ₁.hom Γ.hom) :
    IsModif F'N G'N (Cattrace.fullMate εF₁ ηG₁ Γ₁).hom (Cattrace.fullMate εF ηG Γ).hom := by
  unfold Cattrace.fullMate
  exact (IsModif.rightUnitor_inv F'N).comp ((hη.whiskerLeft F'N).comp
    ((IsModif.associator_inv F'N GN G'N).comp (((hΓ.symm.whiskerLeft F'N).whiskerRight G'N).comp
      ((hε.whiskerRight G'N).comp (IsModif.leftUnitor G'N)))))

variable {Z Z₁ : C} {zf : Z ⟶ Z₁} {s₁ : X ⟶ Y} {t₁ : Y ⟶ X} {s₂ : Y ⟶ Z} {t₂ : Z ⟶ Y}
  {s₁' : X₁ ⟶ Y₁} {t₁' : Y₁ ⟶ X₁} {s₂' : Y₁ ⟶ Z₁} {t₂' : Z₁ ⟶ Y₁}
  {s₁N : xf ≫ s₁' ≅ s₁ ≫ yf} {t₁N : yf ≫ t₁' ≅ t₁ ≫ xf} {s₂N : yf ≫ s₂' ≅ s₂ ≫ zf} {t₂N : zf ≫ t₂' ≅ t₂ ≫ yf}

/-- The composite unit `compUnit₂ η₁ η₂ : 𝟙 ≅ (s₁ ≫ s₂) ≫ (t₂ ≫ t₁)` preserves the modification axiom: from
`idNat xf` to `compNat (compNat s₁N s₂N) (compNat t₂N t₁N)`. -/
theorem compUnit₂ {η₁ : 𝟙 X ≅ s₁ ≫ t₁} {η₂ : 𝟙 Y ≅ s₂ ≫ t₂} {η₁' : 𝟙 X₁ ≅ s₁' ≫ t₁'} {η₂' : 𝟙 Y₁ ≅ s₂' ≫ t₂'}
    (h₁ : IsModif (idNat xf) (compNat s₁N t₁N) η₁'.hom η₁.hom)
    (h₂ : IsModif (idNat yf) (compNat s₂N t₂N) η₂'.hom η₂.hom) :
    IsModif (idNat xf) (compNat (compNat s₁N s₂N) (compNat t₂N t₁N))
      (Cattrace.compUnit₂ η₁' η₂').hom (Cattrace.compUnit₂ η₁ η₂).hom := by
  unfold Cattrace.compUnit₂
  exact h₁.comp ((((IsModif.leftUnitor_inv t₁N).comp ((h₂.whiskerRight t₁N).comp
    (IsModif.associator s₂N t₂N t₁N))).whiskerLeft s₁N).comp (IsModif.associator_inv s₁N s₂N _))

/-- The composite counit `compCounit₂ ε₁ ε₂ : (t₂ ≫ t₁) ≫ (s₁ ≫ s₂) ≅ 𝟙` preserves the modification axiom: from
`compNat (compNat t₂N t₁N) (compNat s₁N s₂N)` to `idNat zf`. -/
theorem compCounit₂ {ε₁ : t₁ ≫ s₁ ≅ 𝟙 Y} {ε₂ : t₂ ≫ s₂ ≅ 𝟙 Z} {ε₁' : t₁' ≫ s₁' ≅ 𝟙 Y₁} {ε₂' : t₂' ≫ s₂' ≅ 𝟙 Z₁}
    (h₁ : IsModif (compNat t₁N s₁N) (idNat yf) ε₁'.hom ε₁.hom)
    (h₂ : IsModif (compNat t₂N s₂N) (idNat zf) ε₂'.hom ε₂.hom) :
    IsModif (compNat (compNat t₂N t₁N) (compNat s₁N s₂N)) (idNat zf)
      (Cattrace.compCounit₂ ε₁' ε₂').hom (Cattrace.compCounit₂ ε₁ ε₂).hom := by
  unfold Cattrace.compCounit₂
  exact (IsModif.associator t₂N t₁N _).comp ((((IsModif.associator_inv t₁N s₁N s₂N).comp
    ((h₁.whiskerRight s₂N).comp (IsModif.leftUnitor s₂N))).whiskerLeft t₂N).comp h₂)

end IsModif

end Variations

section Prod

variable {C : Type u} [Bicategory.{w, v} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- Two squares satisfying the modification axiom in `C` and in `D` give one in `C × D` (`Iso.prod` of the squares,
`×ₘ` of the 2-cells): the axiom in `C × D` is the pair of the axioms. -/
theorem IsModif.prod {P Q R S : C} {x : P ⟶ Q} {s s' : Q ⟶ R} {t t' : P ⟶ S} {y : S ⟶ R}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t'} (h : IsModif n n' θ θ')
    {P₂ Q₂ R₂ S₂ : D} {x₂ : P₂ ⟶ Q₂} {s₂ s₂' : Q₂ ⟶ R₂} {t₂ t₂' : P₂ ⟶ S₂} {y₂ : S₂ ⟶ R₂}
    {n₂ : x₂ ≫ s₂ ≅ t₂ ≫ y₂} {n₂' : x₂ ≫ s₂' ≅ t₂' ≫ y₂} {θ₂ : s₂ ⟶ s₂'} {θ₂' : t₂ ⟶ t₂'}
    (h₂ : IsModif n₂ n₂' θ₂ θ₂') :
    IsModif (x := x ×ₘ x₂) (s := s ×ₘ s₂) (s' := s' ×ₘ s₂') (t := t ×ₘ t₂) (t' := t' ×ₘ t₂') (y := y ×ₘ y₂)
      (Iso.prod n n₂) (Iso.prod n' n₂') (θ ×ₘ θ₂) (θ' ×ₘ θ₂') := by
  unfold IsModif at *
  exact Prod.ext h h₂

end Prod

namespace MonoidalBicategory

section Tensorator

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The tensorator `tensorRightComp u v W : (u ⊗ U_W) ⊙ (v ⊗ U_W) ≅ (u ⊙ v) ⊗ U_W` is natural in the strands `W`:
its two instances along `G : Y ⟶ Y'` satisfy the modification axiom from `compNat (blockInterchange u G)
(blockInterchange v G)` to `blockInterchange (u ≫ v) G` (`blockInterchange_comp_compNat` read as an axiom). -/
theorem tensorRightComp_isModif {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y') :
    IsModif (compNat (blockInterchange u G) (blockInterchange v G)) (blockInterchange (u ≫ v) G)
      (tensorRightComp u v Y').hom (tensorRightComp u v Y).hom := by
  have h := congrArg Iso.hom (blockInterchange_comp_compNat u v G)
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom] at h
  unfold IsModif
  rw [h, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]

/-- `tensorRightComp_isModif` for the inverse tensorator (the splitting of `(u ⊙ v) ⊗ U_W`). -/
theorem tensorRightComp_inv_isModif {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y') :
    IsModif (blockInterchange (u ≫ v) G) (compNat (blockInterchange u G) (blockInterchange v G))
      (tensorRightComp u v Y').inv (tensorRightComp u v Y).inv :=
  IsModif.symm (θ := tensorRightComp u v Y') (θ' := tensorRightComp u v Y) (tensorRightComp_isModif u v G)

/-- The tensorator `tensorLeftComp X s₁ s₂ : (U_X ⊗ s₁) ⊙ (U_X ⊗ s₂) ≅ U_X ⊗ (s₁ ⊙ s₂)` is natural in `s₁`, `s₂`: at
squares `m₁`, `m₂` its two instances satisfy the modification axiom from `compNat (whiskerNatLeft (𝟙 X) m₁)
(whiskerNatLeft (𝟙 X) m₂)` to `whiskerNatLeft (𝟙 X) (compNat m₁ m₂)` (`IsModif.mapComp` for `X ⊗ −`,
`postNat_tensorLeft`). -/
theorem tensorLeftComp_isModif (X : B) {P Q R S T U : B} {x : P ⟶ Q} {s₁' : Q ⟶ R} {s₂' : R ⟶ S}
    {s₁ : P ⟶ T} {c : T ⟶ R} {s₂ : T ⟶ U} {b : U ⟶ S} (m₁ : x ≫ s₁' ≅ s₁ ≫ c) (m₂ : c ≫ s₂' ≅ s₂ ≫ b) :
    IsModif (compNat (whiskerNatLeft (𝟙 X) m₁) (whiskerNatLeft (𝟙 X) m₂))
      (whiskerNatLeft (𝟙 X) (compNat m₁ m₂)) (tensorLeftComp X s₁' s₂').hom (tensorLeftComp X s₁ s₂).hom := by
  have h := IsModif.mapComp (tensorLeft X) m₁ m₂
  simp only [postNat_tensorLeft, tensorLeft_mapComp_eq] at h
  exact IsModif.symm (θ := (tensorLeftComp X s₁' s₂').symm) (θ' := (tensorLeftComp X s₁ s₂).symm) h

/-- `tensorLeftComp_isModif` for the inverse tensorator. -/
theorem tensorLeftComp_inv_isModif (X : B) {P Q R S T U : B} {x : P ⟶ Q} {s₁' : Q ⟶ R} {s₂' : R ⟶ S}
    {s₁ : P ⟶ T} {c : T ⟶ R} {s₂ : T ⟶ U} {b : U ⟶ S} (m₁ : x ≫ s₁' ≅ s₁ ≫ c) (m₂ : c ≫ s₂' ≅ s₂ ≫ b) :
    IsModif (whiskerNatLeft (𝟙 X) (compNat m₁ m₂))
      (compNat (whiskerNatLeft (𝟙 X) m₁) (whiskerNatLeft (𝟙 X) m₂))
      (tensorLeftComp X s₁' s₂').inv (tensorLeftComp X s₁ s₂).inv :=
  IsModif.symm (θ := tensorLeftComp X s₁' s₂') (θ' := tensorLeftComp X s₁ s₂) (tensorLeftComp_isModif X m₁ m₂)

end Tensorator

end MonoidalBicategory



section VerticalWhisker

variable {C : Type u} [Bicategory.{w, v} C] {P Q R S : C} {x : P ⟶ Q} {y : S ⟶ R}

/-- An isomorphism `φ : y ≅ y'` of the lower-right side passes through the modification axiom (`whisker_exchange`). -/
theorem IsModif.postWhisker {s s' : Q ⟶ R} {t t' : P ⟶ S} {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y}
    {θ : s ⟶ s'} {θ' : t ⟶ t'} (h : IsModif n n' θ θ') {y' : S ⟶ R} (φ : y ≅ y') :
    IsModif (n ≪≫ whiskerLeftIso t φ) (n' ≪≫ whiskerLeftIso t' φ) θ θ' := by
  unfold IsModif at *
  simp only [Iso.trans_hom, whiskerLeftIso_hom]
  rw [← Category.assoc, h, Category.assoc, Category.assoc, whisker_exchange]

/-- An isomorphism `ψ : x' ≅ x` of the upper-left side passes through the modification axiom. -/
theorem IsModif.preWhisker {s s' : Q ⟶ R} {t t' : P ⟶ S} {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y}
    {θ : s ⟶ s'} {θ' : t ⟶ t'} (h : IsModif n n' θ θ') {x' : P ⟶ Q} (ψ : x' ≅ x) :
    IsModif (whiskerRightIso ψ s ≪≫ n) (whiskerRightIso ψ s' ≪≫ n') θ θ' := by
  unfold IsModif at *
  simp only [Iso.trans_hom, whiskerRightIso_hom]
  rw [← Category.assoc, whisker_exchange, Category.assoc, h, Category.assoc]

end VerticalWhisker

namespace MonoidalBicategory

section PostNatWhisker

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (H : C ⥤ᵖ D)



/-- `idNat` of a pair is the pair of the `idNat`s. -/
theorem idNat_prod {P Q : C} (f : P ⟶ Q) {P₂ Q₂ : D} (g : P₂ ⟶ Q₂) :
    idNat (f ×ₘ g) = (Iso.prod (idNat f) (idNat g) : (f ×ₘ g) ≫ 𝟙 (Q, Q₂) ≅ 𝟙 (P, P₂) ≫ (f ×ₘ g)) :=
  Iso.ext rfl

end PostNatWhisker

section TensorIdBlocks

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The unit constraint `ι_{Z,Y}` on the first factor passes a block `S ⊗ U_Y` (with `G` on the rest): the interchange of
`(S ⊗ U_Y) ⊗ U_R` with `G`, read from `U_{Z⊗Y} ⊗ G`, is the interchange of `(S ⊗ U_Y, U_R)` with `((U_Z ⊗ U_Y) ⊙ −, G)`
followed by `ι_{W,Y}` (`blockInterchange_id_right`: `blockInterchange S (𝟙 Y)` is the unit swap through `ι`). -/
theorem tensorIdLeft_blockInterchange {Z W : B} (S : Z ⟶ W) (Y : B) {R R' : B} (G : R ⟶ R') :
    whiskerRightIso (tensorIdLeft Z Y G) ((S ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R') ≪≫ blockInterchange (S ⊗ₘ 𝟙 Y) G =
      whiskerNatRight (blockInterchange S (𝟙 Y)) G ≪≫
        whiskerLeftIso ((S ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) (tensorIdLeft W Y G) := by
  rw [blockInterchange_eq_postNat (S ⊗ₘ 𝟙 Y) G, whiskerNatRight_eq_postNat]
  unfold tensorIdLeft
  rw [postNat_whiskerRight (tensorFun B), postNat_whiskerLeft (tensorFun B)]
  congr 1
  ext
  refine Prod.ext ?_ ?_
  · show ((tensorFun B).mapId (Z, Y)).hom ▷ (S ⊗ₘ 𝟙 Y) ≫ (λ_ (S ⊗ₘ 𝟙 Y)).hom ≫ (ρ_ (S ⊗ₘ 𝟙 Y)).inv =
      (blockInterchange S (𝟙 Y)).hom ≫ (S ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).mapId (W, Y)).hom
    rw [blockInterchange_id_right_hom]
    simp
  · show 𝟙 G ▷ 𝟙 R' ≫ (ρ_ G).hom ≫ (λ_ G).inv = ((ρ_ G).hom ≫ (λ_ G).inv) ≫ 𝟙 R ◁ 𝟙 G
    simp

/-- The unit constraint `tensorIdRight S Y R : S ⊗ (U_Y ⊗ U_R) ≅ S ⊗ U_{Y⊗R}` is natural in the strands `R`: its two
instances along `G` satisfy the modification axiom from the interchange of `S` with the square `(U_Y ⊗ G) ⊙ (U_Y ⊗ U) ≅
(U_Y ⊗ U) ⊙ (U_Y ⊗ G)` to `blockInterchange S (𝟙 Y ⊗ₘ G)` (`IsModif.mapId` of `⊗` at `(U_Y, G)`, `IsModif.prod`). -/
theorem tensorIdRight_isModif {Z W : B} (S : Z ⟶ W) (Y : B) {R R' : B} (G : R ⟶ R') :
    IsModif (postNat (tensorFun B) (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (whiskerNatLeft (𝟙 Y) (idNat G))))
      (blockInterchange S (𝟙 Y ⊗ₘ G)) (tensorIdRight S Y R').hom (tensorIdRight S Y R).hom := by
  have h := IsModif.map₂ (tensorFun B)
    ((IsModif.id (λ_ S ≪≫ (ρ_ S).symm)).prod (IsModif.mapId (tensorFun B) (𝟙 Y ×ₘ G)))
  rw [idNat_prod] at h
  rw [blockInterchange_eq_postNat, whiskerNatLeft_eq_postNat]
  exact h

end TensorIdBlocks

section SquareEnds

variable {C : Type u} [Bicategory.{w, v} C]

/-- An isomorphism of the lower-right side of a pasting is absorbed into its second square. -/
theorem compNat_whiskerLeft {P Q R S T U : C} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y y' : U ⟶ S} (n : x ≫ s₁ ≅ t₁ ≫ y₁) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) (φ : y ≅ y') :
    compNat n m ≪≫ whiskerLeftIso (t₁ ≫ t₂) φ = compNat n (m ≪≫ whiskerLeftIso t₂ φ) := by
  ext
  simp only [compNat_hom, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, whiskerLeft_comp]
  bicategory

/-- An isomorphism of the upper-left side of a pasting is absorbed into its first square. -/
theorem compNat_whiskerRight {P Q R S T U : C} {x x' : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (ψ : x' ≅ x) (n : x ≫ s₁ ≅ t₁ ≫ y₁) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    whiskerRightIso ψ (s₁ ≫ s₂) ≪≫ compNat n m = compNat (whiskerRightIso ψ s₁ ≪≫ n) m := by
  ext
  simp only [compNat_hom, Iso.trans_hom, whiskerRightIso_hom, Category.assoc, comp_whiskerRight]
  bicategory

end SquareEnds

section SrcEventBox

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `κ⁻ ; κ` at `(y₁, y₂, G)` is the pasting of the naturality squares of `a•` and `a` at `(U, U, G)` (the `tensorIdLeft`
conjugation cancels in the middle). -/
theorem slotKappaInv_kappa (y₁ y₂ : B) {R R' : B} (G : R ⟶ R') :
    compNat (slotKappaInv y₁ y₂ G) (slotKappa y₁ y₂ G) =
      compNat (assocInvNat (𝟙 y₁) (𝟙 y₂) G) (assocNat (𝟙 y₁) (𝟙 y₂) G) := by
  unfold slotKappaInv slotKappa
  rw [compNat_conj_middle]
  congr 1
  ext
  simp

/-- **The source-event box is natural in the strands.** The brick `a•_{Z,Y,R} ⊙ ((S ⊗ U_Y) ⊗ U_R) ≅ (S ⊗ U_{Y⊗R}) ⊙ a•_{W,Y,R}`
(the naturality of `a•` at `(S, U, U)` and `tensorIdRight S Y R`, the core of `slotBoxLower` and of stage (3) of
`lowerTriangleOpen`) satisfies the modification axiom along `G : R ⟶ R'` from `compNat (slotKappaInv Z Y G)
(blockInterchange (S ⊗ₘ 𝟙 Y) G)` to `compNat (blockInterchange S (𝟙 Y ⊗ₘ G)) (slotKappaInv W Y G)`: the interchanger
of `a•` with the product square `(l;r⁻¹ at S, idNat U_Y, idNat G)` (`IsModif.interchange`, `postNat_assocSource/Target`),
`tensorIdRight_isModif`, and the unit constraints moved to the ends by `tensorIdLeft_blockInterchange`. -/
theorem srcEventBox_isModif {Z W : B} (S : Z ⟶ W) (Y : B) {R R' : B} (G : R ⟶ R') :
    IsModif (compNat (slotKappaInv Z Y G) (blockInterchange (S ⊗ₘ 𝟙 Y) G))
      (compNat (blockInterchange S (𝟙 Y ⊗ₘ G)) (slotKappaInv W Y G))
      ((assocInvNat S (𝟙 Y) (𝟙 R')).symm ≪≫ whiskerRightIso (tensorIdRight S Y R') (assocInv W Y R')).hom
      ((assocInvNat S (𝟙 Y) (𝟙 R)).symm ≪≫ whiskerRightIso (tensorIdRight S Y R) (assocInv W Y R)).hom := by
  have hA := IsModif.interchange (assocEquiv B).inv
    (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (Iso.prod (idNat (𝟙 Y)) (idNat G)) :
      (𝟙 Z ×ₘ (𝟙 Y ×ₘ G)) ≫ (S ×ₘ (𝟙 Y ×ₘ 𝟙 R')) ≅ (S ×ₘ (𝟙 Y ×ₘ 𝟙 R)) ≫ (𝟙 W ×ₘ (𝟙 Y ×ₘ G)))
  rw [postNat_assocSource, postNat_assocTarget] at hA
  have hAB := IsModif.trans (A := (assocInvNat S (𝟙 Y) (𝟙 R')).symm) (A' := (assocInvNat S (𝟙 Y) (𝟙 R)).symm)
    (B := whiskerRightIso (tensorIdRight S Y R') (assocInv W Y R'))
    (B' := whiskerRightIso (tensorIdRight S Y R) (assocInv W Y R))
    (IsModif.symm (θ := assocInvNat S (𝟙 Y) (𝟙 R')) (θ' := assocInvNat S (𝟙 Y) (𝟙 R)) hA)
    ((tensorIdRight_isModif S Y G).whiskerRight (assocInvNat (𝟙 W) (𝟙 Y) G))
  have hC := hAB.postWhisker (tensorIdLeft W Y G)
  have e : postNat (tensorFun B) (Iso.prod (postNat (tensorFun B) (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (idNat (𝟙 Y))))
      (idNat G)) = whiskerNatRight (blockInterchange S (𝟙 Y)) G := by
    rw [blockInterchange_eq_postNat]; rfl
  have e₁ : compNat (slotKappaInv Z Y G) (blockInterchange (S ⊗ₘ 𝟙 Y) G) =
      compNat (assocInvNat (𝟙 Z) (𝟙 Y) G) (postNat (tensorFun B)
          (Iso.prod (postNat (tensorFun B) (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (idNat (𝟙 Y)))) (idNat G))) ≪≫
        whiskerLeftIso (assocInv Z Y R ≫ ((S ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R)) (tensorIdLeft W Y G) := by
    unfold slotKappaInv
    rw [compNat_conj_middle, tensorIdLeft_blockInterchange, ← compNat_whiskerLeft, e]
  have e₂ : compNat (blockInterchange S (𝟙 Y ⊗ₘ G)) (slotKappaInv W Y G) =
      compNat (blockInterchange S (𝟙 Y ⊗ₘ G)) (assocInvNat (𝟙 W) (𝟙 Y) G) ≪≫
        whiskerLeftIso ((S ⊗ₘ 𝟙 (Y ⊗ R)) ≫ assocInv W Y R) (tensorIdLeft W Y G) := by
    unfold slotKappaInv
    rw [← compNat_whiskerLeft]
  rw [e₁, e₂]
  exact hC

/-- (L2) **The move past the slot `f ⊗ U` read as a box** (the right twin of `slotPast_boxUpper`): `slotPast (f ⊗ₘ 𝟙 y₂) G`
conjugated by `slotBoxLower f` at both ends is the interchange of the box `f` with `U_{y₂} ⊗ G`,
`blockInterchange f (𝟙 y₂ ⊗ₘ G)`: in the calculus `IsModif`, `srcEventBox_isModif` for the first factor of `slotBoxLower`,
the modification axiom of the counit of `a` at `(U, U, G)` for the second (`slotKappaInv_kappa`), the unitor steps. -/
theorem slotPast_boxLower_isModif {y₁ y₂ R R' : B} (f : y₁ ⟶ y₁) (G : R ⟶ R') :
    IsModif (slotPast (f ⊗ₘ 𝟙 y₂) G) (blockInterchange f (𝟙 y₂ ⊗ₘ G))
      (slotBoxLower f R').hom (slotBoxLower f R).hom := by
  rw [slotPast_eq_compNat]
  unfold slotBoxLower
  have h₁ := (srcEventBox_isModif f y₂ G).whiskerRight (slotKappa y₁ y₂ G)
  have h₂ := ((assocCounit_isModif (𝟙 y₁) (𝟙 y₂) G).whiskerLeft (blockInterchange f (𝟙 y₂ ⊗ₘ G)))
  rw [← slotKappaInv_kappa] at h₂
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp h₁ ?_
    (IsModif.bicategoricalIsoComp h₂ ?_ (IsModif.id _)))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

theorem slotPast_boxLower {y₁ y₂ R R' : B} (f : y₁ ⟶ y₁) (G : R ⟶ R') :
    slotPast (f ⊗ₘ 𝟙 y₂) G ≪≫ whiskerRightIso (slotBoxLower f R) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) =
      whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) (slotBoxLower f R') ≪≫ blockInterchange f (𝟙 y₂ ⊗ₘ G) := by
  ext
  exact (slotPast_boxLower_isModif f G).eq.symm

end SrcEventBox

end MonoidalBicategory


namespace MonoidalBicategory

/-! ### v3 (ad855, a1c63): the tensorator/unitor modification axioms, the pentagon pieces, `srcBottomPast_srcRegroup`, `srcBottomPast_id` -/

section TensoratorWhiskerNat

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The naturality of `L•` at `U_X`: `L•_{(U_X)}` is the unit swap of `U_X` past `L•_X` into the box `U_I ⊗ U_X` through the
unit constraint `ι_{I,X}` (Mathlib's `StrongTrans.naturality_id` of `(lunitEquiv B).inv`; the twin of `lunitNat_id`). -/
theorem lunitInvNaturality_id (X : B) :
    lunitInvNaturality (𝟙 X) =
      unitSwapIso (Iso.refl (𝟙 X)) ((tensorFun B).mapId (unitObj B, X)) (lunitInv X) := by
  have h := (lunitEquiv B).inv.naturality_id X
  simp only [Pseudofunctor.comp_mapId, Pseudofunctor.id_mapId] at h
  have e : (tensorFun B).map₂Iso ((Bicategory.Prod.sectR (unitObj B) B).mapId X) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (eqToHom rfl) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.refl_hom, Category.id_comp, Iso.refl_hom, id_whiskerRight, Category.id_comp] at h
  ext
  rw [unitSwapIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp, ← Category.assoc]
  erw [← h, Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]

/-- The tensorator `tensorRightComp s₁ s₂ W : (s₁ ⊗ U_W) ⊙ (s₂ ⊗ U_W) ≅ (s₁ ⊙ s₂) ⊗ U_W` is natural in `s₁`, `s₂` and in
the strands `W` at once: at squares `m₁`, `m₂` and `G : W ⟶ W'` its instances satisfy the modification axiom from
`compNat (whiskerNatRight m₁ G) (whiskerNatRight m₂ G)` to `whiskerNatRight (compNat m₁ m₂) G` (`IsModif.mapComp` of
`⊗` at the product squares, the pasting of pairs being the pair of the pastings, the left unitor of `U_W`). -/
theorem tensorRightComp_whiskerNatRight_isModif {P Q R S T U : B} {x : P ⟶ Q} {s₁' : Q ⟶ R} {s₂' : R ⟶ S}
    {s₁ : P ⟶ T} {c : T ⟶ R} {s₂ : T ⟶ U} {b : U ⟶ S} (m₁ : x ≫ s₁' ≅ s₁ ≫ c) (m₂ : c ≫ s₂' ≅ s₂ ≫ b)
    {W W' : B} (G : W ⟶ W') :
    IsModif (compNat (whiskerNatRight m₁ G) (whiskerNatRight m₂ G)) (whiskerNatRight (compNat m₁ m₂) G)
      (tensorRightComp s₁' s₂' W').hom (tensorRightComp s₁ s₂ W).hom := by
  have h := (IsModif.mapComp (tensorFun B)
    (Iso.prod m₁ (ρ_ G ≪≫ (λ_ G).symm) : (x ×ₘ G) ≫ (s₁' ×ₘ 𝟙 W') ≅ (s₁ ×ₘ 𝟙 W) ≫ (c ×ₘ G))
    (Iso.prod m₂ (ρ_ G ≪≫ (λ_ G).symm) : (c ×ₘ G) ≫ (s₂' ×ₘ 𝟙 W') ≅ (s₂ ×ₘ 𝟙 W) ≫ (b ×ₘ G))).symm
  have h2 : IsModif (x := x ×ₘ G) (s := (s₁' ×ₘ 𝟙 W') ≫ (s₂' ×ₘ 𝟙 W')) (s' := (s₁' ≫ s₂') ×ₘ 𝟙 W')
      (t := (s₁ ×ₘ 𝟙 W) ≫ (s₂ ×ₘ 𝟙 W)) (t' := (s₁ ≫ s₂) ×ₘ 𝟙 W) (y := b ×ₘ G)
      (compNat (Iso.prod m₁ (ρ_ G ≪≫ (λ_ G).symm) : (x ×ₘ G) ≫ (s₁' ×ₘ 𝟙 W') ≅ (s₁ ×ₘ 𝟙 W) ≫ (c ×ₘ G))
        (Iso.prod m₂ (ρ_ G ≪≫ (λ_ G).symm) : (c ×ₘ G) ≫ (s₂' ×ₘ 𝟙 W') ≅ (s₂ ×ₘ 𝟙 W) ≫ (b ×ₘ G)))
      (Iso.prod (compNat m₁ m₂) (ρ_ G ≪≫ (λ_ G).symm))
      (𝟙 (s₁' ≫ s₂') ×ₘ (λ_ (𝟙 W')).hom) (𝟙 (s₁ ≫ s₂) ×ₘ (λ_ (𝟙 W)).hom) := by
    unfold IsModif
    refine Prod.ext ?_ ?_
    · exact (IsModif.id (compNat m₁ m₂)).eq
    · exact (IsModif.leftUnitor (ρ_ G ≪≫ (λ_ G).symm)).eq
  exact h.comp (IsModif.map₂ (tensorFun B) h2)

end TensoratorWhiskerNat

section UnitSquares

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The unit `η^L_X : 𝟙 ≅ L_X ⊙ L•_X` of the left unitor at `X`, read at the identity 1-cell with the box `U_I ⊗ U_X` on
one side: `(η^L_X)⁻¹` satisfies the modification axiom from `compNat (lunitNat (𝟙 X)) (l ; r⁻¹ at L•_X)` to
`idNat (U_I ⊗ U_X) ; (𝟙 ◁ ι_{I,X})` (`lunitUnit_isModif` at `U_X`, `lunitInvNaturality_id`). -/
theorem lunitUnit_unitSq_isModif (X : B) :
    IsModif (compNat (lunitNat (𝟙 X)) (λ_ (lunitInv X) ≪≫ (ρ_ (lunitInv X)).symm))
      (idNat (𝟙 (unitObj B) ⊗ₘ 𝟙 X) ≪≫ whiskerLeftIso (𝟙 (unitObj B ⊗ X)) ((tensorFun B).mapId (unitObj B, X)))
      (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) X).inv (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) X).inv := by
  have h := (lunitUnit_isModif (𝟙 X)).symm
  have e := lunitInvNaturality_id X
  unfold lunitInvNaturality at e
  rw [e] at h
  have h' := h.postWhisker ((tensorFun B).mapId (unitObj B, X))
  have e₂ : compNat (lunitNat (𝟙 X)) (λ_ (lunitInv X) ≪≫ (ρ_ (lunitInv X)).symm) =
      compNat (lunitNat (𝟙 X)) (unitSwapIso (Iso.refl (𝟙 X)) ((tensorFun B).mapId (unitObj B, X)) (lunitInv X)) ≪≫
        whiskerLeftIso (lunit X ≫ lunitInv X) ((tensorFun B).mapId (unitObj B, X)) := by
    rw [compNat_whiskerLeft]
    congr 1
    ext
    simp [unitSwapIso]
  rw [e₂]
  exact h'

/-- `whiskerNatRight` of a unit square `idNat a ; (𝟙 ◁ φ)`, `φ : a ≅ U_Q`, with `G` on the right: the 2-cell
`⊗(φ, 1_G)` on the upper-left side, then the pair `(idNat U_Q, idNat G)` carried through `⊗` (`postNat_whiskerRight`, the
unitors natural). -/
theorem whiskerNatRight_idNat_unit {Q : B} {a : Q ⟶ Q} (φ : a ≅ 𝟙 Q) {R R' : B} (G : R ⟶ R') :
    whiskerNatRight (idNat a ≪≫ whiskerLeftIso (𝟙 Q) φ) G =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl G))) (𝟙 Q ⊗ₘ 𝟙 R') ≪≫
        postNat (tensorFun B) (Iso.prod (idNat (𝟙 Q)) (idNat G)) := by
  rw [whiskerNatRight_eq_postNat, postNat_whiskerRight]
  congr 1
  ext
  · show ((ρ_ a).hom ≫ (λ_ a).inv) ≫ 𝟙 Q ◁ φ.hom = φ.hom ▷ 𝟙 Q ≫ (ρ_ (𝟙 Q)).hom ≫ (λ_ (𝟙 Q)).inv
    bicategory
  · show (ρ_ G).hom ≫ (λ_ G).inv = 𝟙 G ▷ 𝟙 R' ≫ (ρ_ G).hom ≫ (λ_ G).inv
    simp

end UnitSquares

section LunitInvTensor

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- Stay's `λ` for `L•` as a modification: `lunitAssocInv X R : L_{X⊗R} ⊙ (L•_X ⊗ U_R) ≅ a•_{I,X,R}` is natural in the strands
`R`: along `G : R ⟶ R'` its instances satisfy the axiom from `compNat (lunitNat (U_X ⊗ G)) (whiskerNatRight (l;r⁻¹ at L•_X) G)`
to `slotKappaInv I X G`: the counit of `a` (`assocCounit_isModif`), the left 2-unitor (`leftTwoUnitor_isModif`), the
tensorator (`tensorRightComp_whiskerNatRight_isModif`), the unit of `L` (`lunitUnit_unitSq_isModif`), the unit constraint
(`IsModif.mapId` with `whiskerNatRight_idNat_unit`), the right unitor. -/
theorem lunitAssocInv_isModif (X : B) {R R' : B} (G : R ⟶ R') :
    IsModif (compNat (lunitNat (𝟙 X ⊗ₘ G)) (whiskerNatRight (λ_ (lunitInv X) ≪≫ (ρ_ (lunitInv X)).symm) G))
      (slotKappaInv (unitObj B) X G) (Swallowtail.lunitAssocInv X R').hom (Swallowtail.lunitAssocInv X R).hom := by
  have h4 := (leftTwoUnitor_isModif (𝟙 X) G).symm
  unfold leftTwoUnitorTgtNat leftTwoUnitorSrcNat at h4
  have h6 := tensorRightComp_whiskerNatRight_isModif (lunitNat (𝟙 X)) (λ_ (lunitInv X) ≪≫ (ρ_ (lunitInv X)).symm) G
  have h7 := IsModif.map₂ (tensorFun B) ((lunitUnit_unitSq_isModif X).prod (IsModif.id (ρ_ G ≪≫ (λ_ G).symm)))
  have h8 := (IsModif.mapId (tensorFun B) (𝟙 (unitObj B ⊗ X) ×ₘ G)).preWhisker (tensorIdLeft (unitObj B) X G)
  rw [idNat_prod] at h8
  unfold tensorIdLeft at h8
  have e8 : whiskerNatRight (idNat (𝟙 (unitObj B) ⊗ₘ 𝟙 X) ≪≫
        whiskerLeftIso (𝟙 (unitObj B ⊗ X)) ((tensorFun B).mapId (unitObj B, X))) G =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapId (unitObj B, X)) (Iso.refl G)))
          ((tensorFun B).map (𝟙 (unitObj B ⊗ X, R'))) ≪≫
        postNat (tensorFun B) (Iso.prod (idNat (𝟙 (unitObj B ⊗ X))) (idNat G)) :=
    whiskerNatRight_idNat_unit ((tensorFun B).mapId (unitObj B, X)) G
  rw [← e8] at h8
  have h9 := IsModif.rightUnitor (slotKappaInv (unitObj B) X G)
  unfold slotKappaInv at h9
  rw [compNat_conj_middle] at h9
  unfold Swallowtail.lunitAssocInv
  exact ((IsModif.leftUnitor_inv (lunitNat (𝟙 X ⊗ₘ G))).whiskerRight _).comp
    ((((assocCounit_isModif (𝟙 (unitObj B)) (𝟙 X) G).symm.whiskerRight _).whiskerRight _).comp
    (((IsModif.associator _ _ _).whiskerRight _).comp
    (((h4.whiskerLeft _).whiskerRight _).comp
    ((IsModif.associator _ _ _).comp
    ((h6.whiskerLeft _).comp
    ((h7.whiskerLeft _).comp
    ((h8.whiskerLeft _).comp h9)))))))

/-- Stay's `λ` for `L•` is natural in the strand being unitored: along `E : r ⟶ r'` (the stacking `T` fixed) the instances
of `lunitAssocInv r T : L_{r⊗T} ⊙ (L•_r ⊗ U_T) ≅ a•_{I,r,T}` satisfy the axiom from
`compNat (lunitNat (E ⊗ U_T)) (whiskerNatRight (lunitInvNaturality E) (𝟙 T))` to `assocInvNat (𝟙 I) E (𝟙 T)` (the same
pieces as `lunitAssocInv_isModif`, with `lunitUnit_isModif E` and `IsModif.mapId` at `(U_I ⊗ E, U_T)` directly). -/
theorem lunitAssocInv_block_isModif {r r' : B} (E : r ⟶ r') (T : B) :
    IsModif (compNat (lunitNat (E ⊗ₘ 𝟙 T)) (whiskerNatRight (lunitInvNaturality E) (𝟙 T)))
      (assocInvNat (𝟙 (unitObj B)) E (𝟙 T)) (Swallowtail.lunitAssocInv r' T).hom (Swallowtail.lunitAssocInv r T).hom := by
  have h4 := (leftTwoUnitor_isModif E (𝟙 T)).symm
  unfold leftTwoUnitorTgtNat leftTwoUnitorSrcNat at h4
  have h6 := tensorRightComp_whiskerNatRight_isModif (lunitNat E) (lunitInvNaturality E) (𝟙 T)
  have h7 := IsModif.map₂ (tensorFun B)
    ((lunitUnit_isModif E).symm.prod (IsModif.id (ρ_ (𝟙 T) ≪≫ (λ_ (𝟙 T)).symm)))
  have h8 := IsModif.mapId (tensorFun B) ((𝟙 (unitObj B) ⊗ₘ E) ×ₘ 𝟙 T)
  rw [idNat_prod] at h8
  unfold Swallowtail.lunitAssocInv
  exact ((IsModif.leftUnitor_inv (lunitNat (E ⊗ₘ 𝟙 T))).whiskerRight _).comp
    ((((assocCounit_isModif (𝟙 (unitObj B)) E (𝟙 T)).symm.whiskerRight _).whiskerRight _).comp
    (((IsModif.associator _ _ _).whiskerRight _).comp
    (((h4.whiskerLeft _).whiskerRight _).comp
    ((IsModif.associator _ _ _).comp
    ((h6.whiskerLeft _).comp
    ((h7.whiskerLeft _).comp
    ((h8.whiskerLeft _).comp (IsModif.rightUnitor (assocInvNat (𝟙 (unitObj B)) E (𝟙 T))))))))))

/-- **`lunitInvTensor` is natural in the strand being unitored** (a1c63's shape for `srcBottomPast_srcRegroup`): along
`E : r ⟶ r'`, `lunitInvTensor r T : L•_r ⊗ U_T ≅ L•_{r⊗T} ⊙ a•_{I,r,T}` satisfies the modification axiom from
`whiskerNatRight (lunitInvNaturality E) (𝟙 T)` to `compNat (lunitInvNaturality (E ⊗ₘ 𝟙 T)) (assocInvNat (𝟙 I) E (𝟙 T))`
(the counit of `L` and `lunitAssocInv_block_isModif`). -/
theorem lunitInvTensor_block_isModif {r r' : B} (E : r ⟶ r') (T : B) :
    IsModif (whiskerNatRight (lunitInvNaturality E) (𝟙 T))
      (compNat (lunitInvNaturality (E ⊗ₘ 𝟙 T)) (assocInvNat (𝟙 (unitObj B)) E (𝟙 T)))
      (lunitInvTensor r' T).hom (lunitInvTensor r T).hom := by
  unfold lunitInvTensor
  exact (IsModif.leftUnitor_inv _).comp (((lunitCounit_isModif (E ⊗ₘ 𝟙 T)).symm.whiskerRight _).comp
    ((IsModif.associator _ _ _).comp ((lunitAssocInv_block_isModif E T).whiskerLeft _)))

/-- **`lunitInvTensor` is natural in the strands** (stage (2) of `lowerTriangleOpen`): along `G : R ⟶ R'`,
`lunitInvTensor X R : L•_X ⊗ U_R ≅ L•_{X⊗R} ⊙ a•_{I,X,R}` satisfies the modification axiom from
`blockInterchange (lunitInv X) G` to `compNat (lunitInvNaturality (𝟙 X ⊗ₘ G)) (slotKappaInv I X G)` (the counit of `L` and
`lunitAssocInv_isModif`). -/
theorem lunitInvTensor_isModif (X : B) {R R' : B} (G : R ⟶ R') :
    IsModif (blockInterchange (lunitInv X) G)
      (compNat (lunitInvNaturality (𝟙 X ⊗ₘ G)) (slotKappaInv (unitObj B) X G))
      (lunitInvTensor X R').hom (lunitInvTensor X R).hom := by
  have e : blockInterchange (lunitInv X) G = whiskerNatRight (λ_ (lunitInv X) ≪≫ (ρ_ (lunitInv X)).symm) G :=
    blockInterchange_eq_postNat _ _
  rw [e]
  unfold lunitInvTensor
  exact (IsModif.leftUnitor_inv _).comp (((lunitCounit_isModif (𝟙 X ⊗ₘ G)).symm.whiskerRight _).comp
    ((IsModif.associator _ _ _).comp ((lunitAssocInv_isModif X G).whiskerLeft _)))

end LunitInvTensor

section Pieces

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The mirrored middle 2-unitor `μ̄ : a•_{X,I,R} ⊙ (R_X ⊗ U_R) ≅ U_X ⊗ L_R` (`(middleTwoUnitorMirror X R).symm`) is natural in
the strands `R`: along `G` its instances satisfy the axiom from `compNat (assocInvNat (𝟙 X) (𝟙 I) G) (whiskerNatRight
(runitNat (𝟙 X)) G)` to `whiskerNatLeft (𝟙 X) (lunitNat G)` (`IsModif.varTgtFirst` of `middleTwoUnitor_isModif (𝟙 X) G`
with `assocCounit_isModif`). -/
theorem middleTwoUnitorMirror_isModif (X : B) {R R' : B} (G : R ⟶ R') :
    IsModif (compNat (assocInvNat (𝟙 X) (𝟙 (unitObj B)) G) (whiskerNatRight (runitNat (𝟙 X)) G))
      (whiskerNatLeft (𝟙 X) (lunitNat G)) (middleTwoUnitorMirror X R').inv (middleTwoUnitorMirror X R).inv := by
  have h := middleTwoUnitor_isModif (𝟙 X) G
  unfold middleTwoUnitorSrcNat middleTwoUnitorTgtNat at h
  exact IsModif.varTgtFirst (assocCounit_isModif (𝟙 X) (𝟙 (unitObj B)) G) h

/-- `tensorLeftComp₃ X s₁ s₂ s₃` is natural in the three factors: `tensorLeftComp_isModif` twice. -/
theorem tensorLeftComp₃_isModif (X : B) {P Q R S T U V W : B} {x : P ⟶ Q} {s₁' : Q ⟶ R} {s₂' : R ⟶ S} {s₃' : S ⟶ T}
    {s₁ : P ⟶ U} {c₁ : U ⟶ R} {s₂ : U ⟶ V} {c₂ : V ⟶ S} {s₃ : V ⟶ W} {b : W ⟶ T}
    (m₁ : x ≫ s₁' ≅ s₁ ≫ c₁) (m₂ : c₁ ≫ s₂' ≅ s₂ ≫ c₂) (m₃ : c₂ ≫ s₃' ≅ s₃ ≫ b) :
    IsModif (compNat (whiskerNatLeft (𝟙 X) m₁) (compNat (whiskerNatLeft (𝟙 X) m₂) (whiskerNatLeft (𝟙 X) m₃)))
      (whiskerNatLeft (𝟙 X) (compNat m₁ (compNat m₂ m₃)))
      (tensorLeftComp₃ X s₁' s₂' s₃').hom (tensorLeftComp₃ X s₁ s₂ s₃).hom := by
  unfold tensorLeftComp₃
  exact ((tensorLeftComp_isModif X m₂ m₃).whiskerLeft _).comp (tensorLeftComp_isModif X m₁ (compNat m₂ m₃))

/-- The naturality of `a•` at `(U_X, S, U_R)` is itself natural in the middle event: for a square `m : x ≫ S' ≅ S ≫ y` and
`G : R ⟶ R'`, the instances `assocInvNat (𝟙 X) S' (𝟙 R')`, `assocInvNat (𝟙 X) S (𝟙 R)` satisfy the axiom from
`compNat (assocInvNat (𝟙 X) x G) (whiskerNatRight (whiskerNatLeft (𝟙 X) m) G)` to
`compNat (whiskerNatLeft (𝟙 X) (whiskerNatRight m G)) (assocInvNat (𝟙 X) y G)` (`IsModif.interchange` of `a•` at the
product square `(idNat U_X, m, idNat G)`, `postNat_assocSource/Target`). -/
theorem assocInvNat_middle_isModif (X : B) {Y Y' W W' : B} {x : Y ⟶ Y'} {S' : Y' ⟶ W'} {S : Y ⟶ W} {y : W ⟶ W'}
    (m : x ≫ S' ≅ S ≫ y) {R R' : B} (G : R ⟶ R') :
    IsModif (compNat (assocInvNat (𝟙 X) x G) (whiskerNatRight (whiskerNatLeft (𝟙 X) m) G))
      (compNat (whiskerNatLeft (𝟙 X) (whiskerNatRight m G)) (assocInvNat (𝟙 X) y G))
      (assocInvNat (𝟙 X) S' (𝟙 R')).inv (assocInvNat (𝟙 X) S (𝟙 R)).inv := by
  have h := IsModif.interchange (assocEquiv B).inv
    (Iso.prod (idNat (𝟙 X)) (Iso.prod m (idNat G)) :
      (𝟙 X ×ₘ (x ×ₘ G)) ≫ (𝟙 X ×ₘ (S' ×ₘ 𝟙 R')) ≅ (𝟙 X ×ₘ (S ×ₘ 𝟙 R)) ≫ (𝟙 X ×ₘ (y ×ₘ G)))
  rw [postNat_assocSource, postNat_assocTarget] at h
  exact IsModif.symm (θ := assocInvNat (𝟙 X) S' (𝟙 R')) (θ' := assocInvNat (𝟙 X) S (𝟙 R)) h

end Pieces

section Pentagon

open BraidedMonoidalBicategory (whiskerLeftEquivCounit_isModif whiskerRightEquivCounit_isModif)

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The reversed pentagonator `π• = pentRev` is a modification: at `(f, g, h, k)` its instances satisfy the axiom from the
pasting of the `a•` squares of its source to that of its target (`IsModif.fullMate` with `IsModif.compCounit₂`,
`IsModif.compUnit₂`, `whiskerRightEquivCounit_isModif`, `whiskerLeftEquivCounit_isModif`, `assocCounit_isModif`,
`assocUnit_isModif`, and `pentagonator_isModif`). -/
theorem pentRev_isModif {X X' Y Y' Z Z' W W' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W ⟶ W') :
    IsModif (compNat (whiskerNatLeft f (assocInvNat g h k))
        (compNat (assocInvNat f (g ⊗ₘ h) k) (whiskerNatRight (assocInvNat f g h) k)))
      (compNat (assocInvNat f g (h ⊗ₘ k)) (assocInvNat (f ⊗ₘ g) h k))
      (pentRev X' Y' Z' W').hom (pentRev X Y Z W).hom := by
  have hε := IsModif.compCounit₂ (whiskerRightEquivCounit_isModif (assocCounit_isModif f g h) k)
    (IsModif.compCounit₂ (assocCounit_isModif f (g ⊗ₘ h) k)
      (whiskerLeftEquivCounit_isModif (assocCounit_isModif g h k) f))
  have hη := IsModif.compUnit₂ (assocUnit_isModif (f ⊗ₘ g) h k) (assocUnit_isModif f g (h ⊗ₘ k))
  have hΓ := pentagonator_isModif f g h k
  unfold pentSrcNat pentTgtNat at hΓ
  unfold pentRev
  exact (IsModif.associator_inv _ _ _).comp (IsModif.fullMate hε hη hΓ)

/-- The mirrored pentagon `pentVar₂Mirror : a•_{X⊗Y,Z,W} ⊙ (a_{X,Y,Z} ⊗ U_W) ≅ a_{X,Y,Z⊗W} ⊙ (U_X ⊗ a•_{Y,Z,W}) ⊙ a•_{X,Y⊗Z,W}`
is a modification: at `(f, g, h, k)` its instances satisfy the axiom from `compNat (assocInvNat (f ⊗ₘ g) h k)
(whiskerNatRight (assocNat f g h) k)` to `compNat (assocNat f g (h ⊗ₘ k)) (compNat (whiskerNatLeft f (assocInvNat g h k))
(assocInvNat f (g ⊗ₘ h) k))` (`IsModif.varSrcFirst` and `IsModif.varTgtLast` of `pentRev_isModif`). -/
theorem pentVar₂Mirror_isModif {X X' Y Y' Z Z' W W' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W ⟶ W') :
    IsModif (compNat (assocInvNat (f ⊗ₘ g) h k) (whiskerNatRight (assocNat f g h) k))
      (compNat (assocNat f g (h ⊗ₘ k)) (compNat (whiskerNatLeft f (assocInvNat g h k)) (assocInvNat f (g ⊗ₘ h) k)))
      (pentVar₂Mirror X' Y' Z' W').hom (pentVar₂Mirror X Y Z W).hom := by
  have hv := IsModif.varSrcFirst (ε := (assocUnit X Y (Z ⊗ W)).symm) (ε₁ := (assocUnit X' Y' (Z' ⊗ W')).symm)
    (θ := (pentRev X Y Z W).symm) (θ₁ := (pentRev X' Y' Z' W').symm)
    (IsModif.symm (θ := assocUnit X' Y' (Z' ⊗ W')) (θ' := assocUnit X Y (Z ⊗ W)) (assocUnit_isModif f g (h ⊗ₘ k)))
    (IsModif.symm (θ := pentRev X' Y' Z' W') (θ' := pentRev X Y Z W) (pentRev_isModif f g h k))
  have hw : IsModif (assocInvNat (f ⊗ₘ g) h k)
      (compNat (compNat (assocNat f g (h ⊗ₘ k)) (compNat (whiskerNatLeft f (assocInvNat g h k))
        (assocInvNat f (g ⊗ₘ h) k))) (whiskerNatRight (assocInvNat f g h) k))
      (varSrcFirst (assocUnit X' Y' (Z' ⊗ W')).symm (pentRev X' Y' Z' W').symm ≪⊗≫
        Iso.refl ((assoc X' Y' (Z' ⊗ W') ≫ (𝟙 X' ⊗ₘ assocInv Y' Z' W') ≫ assocInv X' (Y' ⊗ Z') W') ≫
          (assocInv X' Y' Z' ⊗ₘ 𝟙 W'))).hom
      (varSrcFirst (assocUnit X Y (Z ⊗ W)).symm (pentRev X Y Z W).symm ≪⊗≫
        Iso.refl ((assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W) ≫
          (assocInv X Y Z ⊗ₘ 𝟙 W))).hom := by
    refine IsModif.bicategoricalIsoComp hv ?_ (IsModif.id _)
    unfold IsModif
    simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, BicategoricalCoherence.assoc'_iso, Category.assoc,
      whiskerLeft_comp, comp_whiskerRight]
    bicategory
  unfold pentVar₂Mirror
  exact IsModif.varTgtLast (η := (whiskerRightEquivCounit (assocCounit X Y Z) W).symm)
    (η₁ := (whiskerRightEquivCounit (assocCounit X' Y' Z') W').symm)
    (IsModif.symm (θ := whiskerRightEquivCounit (assocCounit X' Y' Z') W')
      (θ' := whiskerRightEquivCounit (assocCounit X Y Z) W)
      (whiskerRightEquivCounit_isModif (assocCounit_isModif f g h) k)) hw

end Pentagon

section SrcRegroup

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `trComp₂₂ h W` is the square `h` whiskered on the right by the strand `W` (`whiskerNatRight h (𝟙 W)`; the unitors of
`U_W` agree). -/
theorem trComp₂₂_eq_whiskerNatRight {Y Z Z' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V}
    (h : a ≫ b ≅ a' ≫ b') (W : B) : trComp₂₂ h W = whiskerNatRight h (𝟙 W) := by
  ext
  simp only [trComp₂₂, tensorRightComp, trWhisk, whiskerNatRight, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp [unitors_equal])

/-- `tlComp₂₂ W h` is the square `h` whiskered on the left by the strand `W` (`whiskerNatLeft (𝟙 W) h`). -/
theorem tlComp₂₂_eq_whiskerNatLeft (W : B) {Y Z Z' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V}
    (h : a ≫ b ≅ a' ≫ b') : tlComp₂₂ W h = whiskerNatLeft (𝟙 W) h := by
  ext
  simp only [tlComp₂₂, tensorLeftComp, tlWhisk, whiskerNatLeft, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp [unitors_equal]) (by simp)

/-- `whiskerNatRight` of a square whose event is rewritten by `φ`: the rewriting passes through `⊗` as `φ ⊗ U`
(`postNat_whiskerRight`). -/
theorem whiskerNatRight_whiskerRightIso {X X' Y Y' : B} {x₀ x : X ⟶ X'} (φ : x₀ ≅ x) {s' : X' ⟶ Y'} {s : X ⟶ Y}
    {y : Y ⟶ Y'} (n : x ≫ s' ≅ s ≫ y) (T : B) :
    whiskerNatRight (whiskerRightIso φ s' ≪≫ n) (𝟙 T) =
      whiskerRightIso (trWhisk φ T) (s' ⊗ₘ 𝟙 T) ≪≫ whiskerNatRight n (𝟙 T) := by
  rw [whiskerNatRight_eq_postNat, whiskerNatRight_eq_postNat, postNat_whiskerRight]
  congr 1
  ext
  all_goals
    simp only [Iso.trans_hom, Iso.prod_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom, CategoryTheory.prod_comp_fst,
      CategoryTheory.prod_comp_snd]
    first | rfl | simp

/-- The source square of the pentagonator at `(U_{z₁}, U_{z₂}, E, U_T)`, its event rewritten by the unit constraint
`ι_{z₁,z₂}` into `(U_{z₁⊗z₂} ⊗ E) ⊗ U_T`: the pasting of `κ_E ⊗ U_T` (`slotKappa`) with the two associator squares. -/
theorem pentSrcNat_unit_unit (z₁ z₂ : B) {r r' : B} (E : r ⟶ r') (T : B) :
    whiskerRightIso (trWhisk (tensorIdLeft z₁ z₂ E).symm T) (pentSrc z₁ z₂ r' T) ≪≫
        pentSrcNat (𝟙 z₁) (𝟙 z₂) E (𝟙 T) =
      compNat (whiskerNatRight (slotKappa z₁ z₂ E) (𝟙 T))
        (compNat (assocNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ E) (𝟙 T)) (whiskerNatLeft (𝟙 z₁) (assocNat (𝟙 z₂) E (𝟙 T)))) := by
  unfold pentSrcNat slotKappa
  rw [compNat_whiskerRight, whiskerNatRight_whiskerRightIso]

/-- The target square of the pentagonator at `(U_{z₁}, U_{z₂}, E, U_T)`, its event rewritten by `ι_{z₁,z₂}`: the pasting
of `a_{(U_{z₁⊗z₂}, E, U_T)}` with `κ_{E ⊗ U_T}` (`assocNat_natural` at `ι⁻¹`). -/
theorem pentTgtNat_unit_unit (z₁ z₂ : B) {r r' : B} (E : r ⟶ r') (T : B) :
    whiskerRightIso (trWhisk (tensorIdLeft z₁ z₂ E).symm T) (pentTgt z₁ z₂ r' T) ≪≫
        pentTgtNat (𝟙 z₁) (𝟙 z₂) E (𝟙 T) =
      compNat (assocNat (𝟙 (z₁ ⊗ z₂)) E (𝟙 T)) (slotKappa z₁ z₂ (E ⊗ₘ 𝟙 T)) := by
  unfold pentTgtNat slotKappa
  rw [compNat_whiskerRight, ← compNat_conj_middle]
  congr 1
  ext
  have h := assocNat_natural (f := 𝟙 (z₁ ⊗ z₂)) (f₁ := 𝟙 z₁ ⊗ₘ 𝟙 z₂) ((tensorFun B).mapId (z₁, z₂)).inv (𝟙 E)
    (𝟙 (𝟙 T))
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, trWhisk, tensorIdLeft,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  have e : (tensorFun B).map₂ (𝟙 E ×ₘ 𝟙 (𝟙 T)) = 𝟙 (E ⊗ₘ 𝟙 T) := (tensorFun B).map₂_id (E ×ₘ 𝟙 T)
  rw [e] at h
  exact h

/-- **The pentagonator is natural in its third strand**, at the identity boxes `U_{z₁}`, `U_{z₂}`, `U_T` and with the
event written on `U_{z₁⊗z₂}`: the modification axiom from the source square `(κ_E ⊗ U_T) ; a_{(U,U⊗E,U)} ; U ⊗ a_{(U,E,U)}`
to the target square `a_{(U_{z₁⊗z₂},E,U_T)} ; κ_{E⊗U_T}` (`pentagonator_isModif`, the event rewritten by `ι_{z₁,z₂}`). -/
theorem pentagonator_isModif_unit_unit (z₁ z₂ : B) {r r' : B} (E : r ⟶ r') (T : B) :
    IsModif (compNat (whiskerNatRight (slotKappa z₁ z₂ E) (𝟙 T))
        (compNat (assocNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ E) (𝟙 T)) (whiskerNatLeft (𝟙 z₁) (assocNat (𝟙 z₂) E (𝟙 T)))))
      (compNat (assocNat (𝟙 (z₁ ⊗ z₂)) E (𝟙 T)) (slotKappa z₁ z₂ (E ⊗ₘ 𝟙 T)))
      (pentagonator z₁ z₂ r' T).hom (pentagonator z₁ z₂ r T).hom := by
  have h := (pentagonator_isModif (𝟙 z₁) (𝟙 z₂) E (𝟙 T)).preWhisker (trWhisk (tensorIdLeft z₁ z₂ E).symm T)
  rwa [pentSrcNat_unit_unit, pentTgtNat_unit_unit] at h

/-- The unit constraint `tensorIdRight S r T : S ⊗ (U_r ⊗ U_T) ≅ S ⊗ U_{r⊗T}` is natural in the middle strand: along
`E : r ⟶ r'` its instances satisfy the modification axiom from the interchange of `S` with `(E ⊗ U_T) ⊙ (U_{r'} ⊗ U_T) ≅
(U_r ⊗ U_T) ⊙ (E ⊗ U_T)` to `blockInterchange S (E ⊗ₘ 𝟙 T)` (`IsModif.mapId` of `⊗` at `(E, U_T)`; the twin of
`tensorIdRight_isModif`). -/
theorem tensorIdRight_isModif_mid {Z W : B} (S : Z ⟶ W) {r r' : B} (E : r ⟶ r') (T : B) :
    IsModif (postNat (tensorFun B) (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (whiskerNatRight (idNat E) (𝟙 T))))
      (blockInterchange S (E ⊗ₘ 𝟙 T)) (tensorIdRight S r' T).hom (tensorIdRight S r T).hom := by
  have h := IsModif.map₂ (tensorFun B)
    ((IsModif.id (λ_ S ≪≫ (ρ_ S).symm)).prod (IsModif.mapId (tensorFun B) (E ×ₘ 𝟙 T)))
  rw [idNat_prod] at h
  rw [blockInterchange_eq_postNat, whiskerNatRight_eq_postNat]
  exact h

/-- The naturality square `a•_{(S, U_r, U_T)}` of `a•` is natural in the middle strand: along `E : r ⟶ r'` its instances
satisfy the modification axiom from the pasting of the interchange of `S` with `(E ⊗ U_T)` (on `S ⊗ (U_r ⊗ U_T)`) and
`a•_{(U_W, E, U_T)}` to the pasting of `a•_{(U_Z, E, U_T)}` and `blockInterchange S E ⊗ U_T` (`IsModif.interchange` of `a•`
at the triple of unit swaps, `postNat_assocTarget`, `postNat_assocSource`). -/
theorem assocInvNat_mid_isModif {Z W : B} (S : Z ⟶ W) {r r' : B} (E : r ⟶ r') (T : B) :
    IsModif
      (compNat (postNat (tensorFun B) (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (whiskerNatRight (idNat E) (𝟙 T))))
        (assocInvNat (𝟙 W) E (𝟙 T)))
      (compNat (assocInvNat (𝟙 Z) E (𝟙 T)) (whiskerNatRight (blockInterchange S E) (𝟙 T)))
      (assocInvNat S (𝟙 r') (𝟙 T)).hom (assocInvNat S (𝟙 r) (𝟙 T)).hom := by
  have h := IsModif.interchange (assocEquiv B).inv
    (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (Iso.prod (idNat E) (ρ_ (𝟙 T) ≪≫ (λ_ (𝟙 T)).symm)) :
      (𝟙 Z ×ₘ (E ×ₘ 𝟙 T)) ≫ (S ×ₘ (𝟙 r' ×ₘ 𝟙 T)) ≅ (S ×ₘ (𝟙 r ×ₘ 𝟙 T)) ≫ (𝟙 W ×ₘ (E ×ₘ 𝟙 T)))
  rw [postNat_assocSource, postNat_assocTarget] at h
  simp only [whiskerNatRight_eq_postNat, blockInterchange_eq_postNat]
  exact h

/-- The tensorator of three factors `tensorRightComp₃ s₁ s₂ s₃ T` is natural in the three factors: at squares `m₁ m₂ m₃`
(the strand `T` fixed) its instances satisfy the modification axiom from the pasting of the three whiskered squares to
the whiskered pasting (`tensorRightComp_whiskerNatRight_isModif` twice). -/
theorem tensorRightComp₃_whiskerNatRight_isModif {P Q R S U V W X : B} {x : P ⟶ Q} {s₁' : Q ⟶ R} {s₂' : R ⟶ S}
    {s₃' : S ⟶ U} {s₁ : P ⟶ V} {c₁ : V ⟶ R} {s₂ : V ⟶ W} {c₂ : W ⟶ S} {s₃ : W ⟶ X} {b : X ⟶ U}
    (m₁ : x ≫ s₁' ≅ s₁ ≫ c₁) (m₂ : c₁ ≫ s₂' ≅ s₂ ≫ c₂) (m₃ : c₂ ≫ s₃' ≅ s₃ ≫ b) (T : B) :
    IsModif (compNat (whiskerNatRight m₁ (𝟙 T)) (compNat (whiskerNatRight m₂ (𝟙 T)) (whiskerNatRight m₃ (𝟙 T))))
      (whiskerNatRight (compNat m₁ (compNat m₂ m₃)) (𝟙 T))
      (tensorRightComp₃ s₁' s₂' s₃' T).hom (tensorRightComp₃ s₁ s₂ s₃ T).hom :=
  ((tensorRightComp_whiskerNatRight_isModif m₂ m₃ (𝟙 T)).whiskerLeft (whiskerNatRight m₁ (𝟙 T))).comp
    (tensorRightComp_whiskerNatRight_isModif m₁ (compNat m₂ m₃) (𝟙 T))

/-- **The carry commutes with the regrouping of the rest** (the engine-side law behind the `g1e…` bricks): for
`E : r ⟶ r'`, carrying `E ⊗ U_T` past `ev_{r⊗T}` and then regrouping (`srcRegroup S r T`) is regrouping first and
carrying `E` past `ev_r` under `− ⊗ U_T`, then past the two associators. Proof: `srcRegroup` is a modification between
the squares `srcBottomPast S (E ⊗ U_T)` and the pasting on the right, factor by factor: the tensorator
(`tensorRightComp₃_whiskerNatRight_isModif`), Stay's `λ` (`lunitInvTensor_block_isModif`), the naturality of `a•`
(`assocInvNat_mid_isModif`), the unit constraint (`tensorIdRight_isModif_mid`), the pentagonator
(`pentagonator_isModif_unit_unit`), the counit of `a` and the unitors; the `≪⊗≫` junctions are coherence. -/
theorem srcBottomPast_srcRegroup {z₁ z₂ r r' : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E : r ⟶ r') (T : B) :
    srcBottomPast S (E ⊗ₘ 𝟙 T) ≪≫ whiskerRightIso (srcRegroup S r T) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (E ⊗ₘ 𝟙 T))) =
      whiskerLeftIso (E ⊗ₘ 𝟙 T) (srcRegroup S r' T) ≪≫
        compNat (trComp₂₂ (srcBottomPast S E) T)
          (compNat (assocNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ E) (𝟙 T)) (tlComp₂₂ z₁ (assocNat (𝟙 z₂) E (𝟙 T)))) := by
  rw [trComp₂₂_eq_whiskerNatRight, tlComp₂₂_eq_whiskerNatLeft]
  simp only [srcBottomPast_eq_compNat]
  unfold srcRegroup
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  refine (IsModif.symm ?_).eq.symm
  refine IsModif.bicategoricalIsoComp
    ((tensorRightComp₃_whiskerNatRight_isModif (lunitInvNaturality E) (blockInterchange S E) (slotKappa z₁ z₂ E)
      T).symm.whiskerRight
      (compNat (assocNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ E) (𝟙 T)) (whiskerNatLeft (𝟙 z₁) (assocNat (𝟙 z₂) E (𝟙 T))))) ?_
    (IsModif.bicategoricalIsoComp
    ((lunitInvTensor_block_isModif E T).whiskerRight
      (compNat (whiskerNatRight (blockInterchange S E) (𝟙 T)) (compNat (whiskerNatRight (slotKappa z₁ z₂ E) (𝟙 T))
        (compNat (assocNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ E) (𝟙 T)) (whiskerNatLeft (𝟙 z₁) (assocNat (𝟙 z₂) E (𝟙 T))))))) ?_
    (IsModif.bicategoricalIsoComp
    (((assocInvNat_mid_isModif S E T).symm.whiskerRight
      (compNat (whiskerNatRight (slotKappa z₁ z₂ E) (𝟙 T))
        (compNat (assocNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ E) (𝟙 T)) (whiskerNatLeft (𝟙 z₁) (assocNat (𝟙 z₂) E (𝟙 T)))))).whiskerLeft
      (lunitInvNaturality (E ⊗ₘ 𝟙 T))) ?_
    (IsModif.bicategoricalIsoComp
    (((tensorIdRight_isModif_mid S E T).whiskerRight
      (compNat (assocInvNat (𝟙 (z₁ ⊗ z₂)) E (𝟙 T)) (compNat (whiskerNatRight (slotKappa z₁ z₂ E) (𝟙 T))
        (compNat (assocNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ E) (𝟙 T)) (whiskerNatLeft (𝟙 z₁) (assocNat (𝟙 z₂) E (𝟙 T))))))).whiskerLeft
      (lunitInvNaturality (E ⊗ₘ 𝟙 T))) ?_
    (IsModif.bicategoricalIsoComp
    (((((pentagonator_isModif_unit_unit z₁ z₂ E T).whiskerLeft (assocInvNat (𝟙 (z₁ ⊗ z₂)) E (𝟙 T))).comp
      ((IsModif.associator_inv (assocInvNat (𝟙 (z₁ ⊗ z₂)) E (𝟙 T)) (assocNat (𝟙 (z₁ ⊗ z₂)) E (𝟙 T))
        (slotKappa z₁ z₂ (E ⊗ₘ 𝟙 T))).comp
      (((assocCounit_isModif (𝟙 (z₁ ⊗ z₂)) E (𝟙 T)).whiskerRight (slotKappa z₁ z₂ (E ⊗ₘ 𝟙 T))).comp
      (IsModif.leftUnitor (slotKappa z₁ z₂ (E ⊗ₘ 𝟙 T)))))).whiskerLeft (blockInterchange S (E ⊗ₘ 𝟙 T))).whiskerLeft
      (lunitInvNaturality (E ⊗ₘ 𝟙 T))) ?_
    (IsModif.id _)))))
  all_goals
    unfold IsModif
    simp only [compNat_hom]
    bicategory

end SrcRegroup

section SrcCarry

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `κ` at the identity event: the unit swap of the box `U_{y₁⊗y₂} ⊗ U_R` past `a` through the unit constraints
(`assocNat_id_id_id`, the `tensorIdLeft` conjugation cancelling). -/
theorem slotKappa_id (y₁ y₂ R : B) :
    slotKappa y₁ y₂ (𝟙 R) =
      unitSwapIso ((tensorFun B).mapId (y₁ ⊗ y₂, R))
        (tlWhisk y₁ ((tensorFun B).mapId (y₂, R)) ≪≫ (tensorFun B).mapId (y₁, y₂ ⊗ R)) (assoc y₁ y₂ R) := by
  rw [slotKappa, assocNat_id_id_id]
  ext
  simp [unitSwapIso_hom]

/-- **The unit law of the carry**: the carry past `U_R` is the unitors of `B` and the unit constraints `ι` of `⊗`
(`U_{z₁ ⊗ (z₂ ⊗ R)} ≅ U ⊗ (U ⊗ U)`): the three squares of `srcBottomPast_eq_compNat` are unit swaps
(`lunitInvNaturality_id`, `blockInterchange_id_right`, `slotKappa_id`) and unit swaps compose (`unitSwapIso_comp`). -/
theorem srcBottomPast_id {z₁ z₂ R : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    srcBottomPast S (𝟙 R) =
      λ_ _ ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R)
        (tlWhisk z₁ ((tensorFun B).mapId (z₂, R)) ≪≫ (tensorFun B).mapId (z₁, z₂ ⊗ R)).symm := by
  rw [srcBottomPast_eq_compNat, lunitInvNaturality_id, blockInterchange_id_right, slotKappa_id]
  unfold compNat
  erw [unitSwapIso_comp, unitSwapIso_comp]
  ext
  simp [unitSwapIso_hom]

end SrcCarry

end MonoidalBicategory


/-! ### v4 (ad855): `lowerTriangleOpen_isModif`, `lowerTriangleOpen_natural`, `lowerTriangleOpen_slide` and the unit-constraint conversions -/



namespace MonoidalBicategory















-- ===== batch 4: assembly (private) =====

section IsoAlgebra

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

theorem whiskerLeftIso_symm_self {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} (X : g ≅ h) :
    whiskerLeftIso f X.symm ≪≫ whiskerLeftIso f X = Iso.refl (f ≫ h) := by
  ext; simp

theorem whiskerLeftIso_self_symm {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} (X : g ≅ h) :
    whiskerLeftIso f X ≪≫ whiskerLeftIso f X.symm = Iso.refl (f ≫ g) := by
  ext; simp

theorem whiskerRightIso_symm_self {a b c : C} {f g : a ⟶ b} (X : f ≅ g) (h : b ⟶ c) :
    whiskerRightIso X.symm h ≪≫ whiskerRightIso X h = Iso.refl (g ≫ h) := by
  ext; simp

theorem whiskerRightIso_self_symm {a b c : C} {f g : a ⟶ b} (X : f ≅ g) (h : b ⟶ c) :
    whiskerRightIso X h ≪≫ whiskerRightIso X.symm h = Iso.refl (f ≫ h) := by
  ext; simp


theorem whiskerRightIso_refl' {a b c : C} (f : a ⟶ b) (g : b ⟶ c) : whiskerRightIso (Iso.refl f) g = Iso.refl (f ≫ g) := by
  ext; simp

end IsoAlgebra

section ProdAlgebra

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

theorem map₂Iso_prod_trans {X X' Y Y' : B} {f g h : X ⟶ X'} (a : f ≅ g) (b : g ≅ h) (k : Y ⟶ Y') :
    (tensorFun B).map₂Iso (Iso.prod (a ≪≫ b) (Iso.refl k) : (f ×ₘ k) ≅ (h ×ₘ k)) =
      (tensorFun B).map₂Iso (Iso.prod a (Iso.refl k) : (f ×ₘ k) ≅ (g ×ₘ k)) ≪≫
        (tensorFun B).map₂Iso (Iso.prod b (Iso.refl k) : (g ×ₘ k) ≅ (h ×ₘ k)) := by
  ext
  simp only [PrelaxFunctor.map₂Iso_hom, Iso.trans_hom, Iso.prod_hom, Iso.refl_hom, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext rfl (by simp)

theorem map₂Iso_prod_symm {X X' Y Y' : B} {f g : X ⟶ X'} (a : f ≅ g) (k : Y ⟶ Y') :
    (tensorFun B).map₂Iso (Iso.prod a.symm (Iso.refl k) : (g ×ₘ k) ≅ (f ×ₘ k)) =
      ((tensorFun B).map₂Iso (Iso.prod a (Iso.refl k) : (f ×ₘ k) ≅ (g ×ₘ k))).symm :=
  Iso.ext rfl

end ProdAlgebra

section AssemblyWeak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]




/-- `whiskerNatRight (assocNat (𝟙 X) (𝟙 Y) (𝟙 Z)) G` is `blockInterchange (assoc X Y Z) G` conjugated by the unit constraints of
the split boxes `((U_X ⊗ U_Y) ⊗ U_Z) ⊗ G` and `(U_X ⊗ (U_Y ⊗ U_Z)) ⊗ G` (`assocNat_id_id_id`, `whiskerNatRight_unitSwapIso`). -/
theorem whiskerNatRight_assocNat_id (X Y Z : B) {R R' : B} (G : R ⟶ R') :
    whiskerNatRight (assocNat (𝟙 X) (𝟙 Y) (𝟙 Z)) G =
      whiskerRightIso ((tensorFun B).map₂Iso
          (Iso.prod (tensorIdLeft X Y (𝟙 Z) ≪≫ (tensorFun B).mapId (X ⊗ Y, Z)) (Iso.refl G))) (assoc X Y Z ⊗ₘ 𝟙 R') ≪≫
        blockInterchange (assoc X Y Z) G ≪≫
        whiskerLeftIso (assoc X Y Z ⊗ₘ 𝟙 R) ((tensorFun B).map₂Iso
          (Iso.prod (tlWhisk X ((tensorFun B).mapId (Y, Z)) ≪≫ (tensorFun B).mapId (X, Y ⊗ Z)).symm (Iso.refl G))) := by
  rw [assocNat_id_id_id, whiskerNatRight_unitSwapIso]


/-- `H.map₂Iso` of the inverse isomorphism is the inverse of `H.map₂Iso`. -/
theorem map₂Iso_symm' {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (H : C ⥤ᵖ D)
    {P Q : C} {f g : P ⟶ Q} (φ : f ≅ g) : (H.map₂Iso φ).symm = H.map₂Iso φ.symm :=
  Iso.ext rfl

/-- `whiskerNatLeft (𝟙 X)` of a unit swap `unitSwapIso ι ι' g : e ⊙ g ≅ g ⊙ e'` is the unit swap of `U_X ⊗ g` between the
boxes `U_X ⊗ e`, `U_X ⊗ e'` through `tlWhisk X ι ; ι_{X,Y}`, `tlWhisk X ι' ; ι_{X,Y'}` (`blockInterchange_id_left_inv`:
the swap through the unit constraints alone is `(blockInterchange (𝟙 X) g)⁻¹`, carried by `postNat_whiskerLeft/Right`). -/
theorem whiskerNatLeft_unitSwapIso (X : B) {Y Y' : B} {e : Y ⟶ Y} {e' : Y' ⟶ Y'} (ι : e ≅ 𝟙 Y) (ι' : e' ≅ 𝟙 Y')
    (g : Y ⟶ Y') :
    whiskerNatLeft (𝟙 X) (unitSwapIso ι ι' g) =
      unitSwapIso (tlWhisk X ι ≪≫ (tensorFun B).mapId (X, Y)) (tlWhisk X ι' ≪≫ (tensorFun B).mapId (X, Y'))
        (𝟙 X ⊗ₘ g) := by
  have hb : unitSwapIso ((tensorFun B).mapId (X, Y)) ((tensorFun B).mapId (X, Y')) (𝟙 X ⊗ₘ g) =
      (postNat (tensorFun B) (Iso.prod (λ_ (𝟙 X) ≪≫ (ρ_ (𝟙 X)).symm) (ρ_ g ≪≫ (λ_ g).symm))).symm := by
    rw [← blockInterchange_eq_postNat]
    exact Iso.ext (blockInterchange_id_left_inv g).symm
  have e : unitSwapIso (tlWhisk X ι ≪≫ (tensorFun B).mapId (X, Y)) (tlWhisk X ι' ≪≫ (tensorFun B).mapId (X, Y'))
        (𝟙 X ⊗ₘ g) =
      whiskerRightIso (tlWhisk X ι) (𝟙 X ⊗ₘ g) ≪≫
        unitSwapIso ((tensorFun B).mapId (X, Y)) ((tensorFun B).mapId (X, Y')) (𝟙 X ⊗ₘ g) ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ g) (tlWhisk X ι').symm := by
    ext
    simp [unitSwapIso]
  rw [e, hb, postNat_symm', whiskerNatLeft_eq_postNat]
  unfold tlWhisk
  rw [map₂Iso_symm', postNat_whiskerLeft, postNat_whiskerRight]
  congr 1
  ext
  all_goals simp [unitSwapIso]

/-- The naturality of `a•` at `(U_{Z₁⊗Z₂}, U_Y, G)` is that at `(U_{Z₁} ⊗ U_{Z₂}, U_Y, G)` conjugated by the unit constraint
`ι_{Z₁,Z₂}` on the first factor (`assocInvNat_natural` at `(ι, 1, 1)`). -/
theorem assocInvNat_tensorIdLeft (Z₁ Z₂ Y : B) {R R' : B} (G : R ⟶ R') :
    whiskerRightIso (tensorIdLeft Z₁ Z₂ (𝟙 Y ⊗ₘ G)) (assocInv (Z₁ ⊗ Z₂) Y R') ≪≫
        assocInvNat (𝟙 (Z₁ ⊗ Z₂)) (𝟙 Y) G =
      assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 Y) G ≪≫ whiskerLeftIso (assocInv (Z₁ ⊗ Z₂) Y R)
        ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft Z₁ Z₂ (𝟙 Y)) (Iso.refl G))) := by
  have h := assocInvNat_natural ((tensorFun B).mapId (Z₁, Z₂)).hom (𝟙 (𝟙 Y)) (𝟙 G)
  rw [show (𝟙 (𝟙 Y) ×ₘ 𝟙 G : (𝟙 Y, G) ⟶ (𝟙 Y, G)) = 𝟙 (𝟙 Y, G) from rfl, PrelaxFunctor.map₂_id] at h
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, tensorIdLeft, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom]
  exact h

/-- `assocInvNat_tensorIdLeft` solved for the split instance: the naturality of `a•` at `(U_{Z₁} ⊗ U_{Z₂}, U_Y, G)` read from the
box `U_{Z₁⊗Z₂} ⊗ (U_Y ⊗ G)`. -/
theorem assocInvNat_tensorIdLeft' (Z₁ Z₂ Y : B) {R R' : B} (G : R ⟶ R') :
    whiskerRightIso (tensorIdLeft Z₁ Z₂ (𝟙 Y ⊗ₘ G)).symm (assocInv (Z₁ ⊗ Z₂) Y R') ≪≫
        assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 Y) G =
      assocInvNat (𝟙 (Z₁ ⊗ Z₂)) (𝟙 Y) G ≪≫ whiskerLeftIso (assocInv (Z₁ ⊗ Z₂) Y R)
        ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft Z₁ Z₂ (𝟙 Y)).symm (Iso.refl G))) := by
  have hh := congrArg Iso.hom (assocInvNat_tensorIdLeft Z₁ Z₂ Y G)
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at hh
  rw [map₂Iso_prod_symm]
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← cancel_epi ((tensorIdLeft Z₁ Z₂ (𝟙 Y ⊗ₘ G)).hom ▷ assocInv (Z₁ ⊗ Z₂) Y R'), hom_inv_whiskerRight_assoc,
    ← Category.assoc, hh, Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

end AssemblyWeak

section AssemblyStrong

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The chain's square at `a•_{(Z₁⊗Z₂),Y,R} ⊙ (a_{Z₁,Z₂,Y} ⊗ U_R)` (`κ⁻` and the block interchange) is the mirrored pentagon's
split source square conjugated by the unit constraints `ι_{Z₁,Z₂} ⊗ 1` and `⊗(ι₃, 1)`. -/
theorem pentIn_eq (Z₁ Z₂ Y : B) {R R' : B} (G : R ⟶ R') :
    compNat (slotKappaInv (Z₁ ⊗ Z₂) Y G) (blockInterchange (assoc Z₁ Z₂ Y) G) =
      (whiskerRightIso (tensorIdLeft Z₁ Z₂ (𝟙 Y ⊗ₘ G)).symm (assocInv (Z₁ ⊗ Z₂) Y R' ≫ (assoc Z₁ Z₂ Y ⊗ₘ 𝟙 R')) ≪≫
          compNat (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 Y) G) (whiskerNatRight (assocNat (𝟙 Z₁) (𝟙 Z₂) (𝟙 Y)) G)) ≪≫
        whiskerLeftIso (assocInv (Z₁ ⊗ Z₂) Y R ≫ (assoc Z₁ Z₂ Y ⊗ₘ 𝟙 R))
          ((tensorFun B).map₂Iso (Iso.prod
            (tlWhisk Z₁ ((tensorFun B).mapId (Z₂, Y)) ≪≫ (tensorFun B).mapId (Z₁, Z₂ ⊗ Y)) (Iso.refl G))) := by
  rw [compNat_whiskerRight, compNat_whiskerLeft, whiskerNatRight_assocNat_id, assocInvNat_tensorIdLeft',
    compNat_conj_middle]
  unfold slotKappaInv
  rw [compNat_conj_middle]
  congr 1
  rw [map₂Iso_prod_trans, map₂Iso_prod_symm, map₂Iso_prod_symm, whiskerRightIso_trans', Iso.trans_assoc,
    Iso.trans_assoc, Iso.trans_assoc, whiskerLeftIso_symm_self, Iso.trans_refl, ← Iso.trans_assoc,
    whiskerRightIso_symm_self, Iso.refl_trans]
  rfl

end AssemblyStrong

section AssemblyWeak'

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The chain's square at a sink `S : Y₁ ⊗ Y₂ ⟶ W` on the bottom strands, read from the split box `(U_{Y₁} ⊗ U_{Y₂}) ⊗ G`:
`whiskerNatRight` of the unit swap `(ι_{Y₁,Y₂} ▷ S) ; l ; r⁻¹` (the form `assocInvNat_middle_isModif` and the end of the
chain use). -/
theorem sinkOut_eq (Y₁ Y₂ W : B) (S : Y₁ ⊗ Y₂ ⟶ W) {R R' : B} (G : R ⟶ R') :
    whiskerRightIso (tensorIdLeft Y₁ Y₂ G) (S ⊗ₘ 𝟙 R') ≪≫ blockInterchange S G =
      whiskerNatRight (unitSwapIso ((tensorFun B).mapId (Y₁, Y₂)) (Iso.refl (𝟙 W)) S) G := by
  rw [whiskerNatRight_unitSwapIso, Iso.refl_symm, map₂Iso_prod_refl, whiskerLeftIso_refl', Iso.trans_refl]
  rfl

/-- The chain's square at the sink `U_X ⊗ S` of depth one (the block interchange from the box `U_{X⊗(Y₁⊗Y₂)} ⊗ G` carried in by
`⊗(ι₃, 1)`) is `whiskerNatRight (whiskerNatLeft (𝟙 X) m) G` for the unit-swap square `m` of `S`, up to the unit constraint
`ι_{X,W}` on the way out (`whiskerNatLeft_unitSwapIso`, `whiskerNatRight_unitSwapIso`). -/
theorem sinkIn_eq (X Y₁ Y₂ W : B) (S : Y₁ ⊗ Y₂ ⟶ W) {R R' : B} (G : R ⟶ R') :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod
          (tlWhisk X ((tensorFun B).mapId (Y₁, Y₂)) ≪≫ (tensorFun B).mapId (X, Y₁ ⊗ Y₂)) (Iso.refl G)))
        ((𝟙 X ⊗ₘ S) ⊗ₘ 𝟙 R') ≪≫ blockInterchange (𝟙 X ⊗ₘ S) G =
      whiskerNatRight (whiskerNatLeft (𝟙 X) (unitSwapIso ((tensorFun B).mapId (Y₁, Y₂)) (Iso.refl (𝟙 W)) S)) G ≪≫
        whiskerLeftIso ((𝟙 X ⊗ₘ S) ⊗ₘ 𝟙 R) (tensorIdLeft X W G) := by
  rw [whiskerNatLeft_unitSwapIso, whiskerNatRight_unitSwapIso]
  have e : tlWhisk X (Iso.refl (𝟙 W)) ≪≫ (tensorFun B).mapId (X, W) = (tensorFun B).mapId (X, W) := by
    unfold tlWhisk
    rw [map₂Iso_prod_refl, Iso.refl_trans]
  rw [e, map₂Iso_prod_symm]
  unfold tensorIdLeft
  rw [Iso.trans_assoc, Iso.trans_assoc, whiskerLeftIso_symm_self, Iso.trans_refl]

end AssemblyWeak'

end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory

section LowerTriangle

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **The opened lower triangle is a modification** (stage by stage): along `G : R ⟶ R'` the two instances of
`lowerTriangleOpen` satisfy the axiom from `blockInterchange d.T G` to the pasting of `srcBottomPast d.coev (𝟙 A ⊗ₘ G)` and
`U_A ⊗ sinkBottomPast d.ev G`. The seven stages are `tensorRightComp_inv_isModif` (×4), `lunitInvTensor_isModif`,
`srcEventBox_isModif`, `pentVar₂Mirror_isModif`, `assocInvNat_middle_isModif`, `middleTwoUnitorMirror_isModif`,
`tensorLeftComp₃_isModif`, with the unit constraints moved between the `blockInterchange` squares of stage (1) and the split
squares of stages (4)-(6) by `pentIn_eq`, `sinkIn_eq`, `whiskerNatRight_runitNat_id`, `sinkOut_eq`; the `≪⊗≫` glue is
structural (`bicategory`). -/
theorem lowerTriangleOpen_isModif {A : B} (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') :
    IsModif (blockInterchange d.T G)
      (compNat (srcBottomPast d.coev (𝟙 A ⊗ₘ G)) (tlComp₂₂ A (sinkBottomPast d.ev G)))
      (d.lowerTriangleOpen R').hom (d.lowerTriangleOpen R).hom := by
  have h₁ := (tensorRightComp_inv_isModif (lunitInv A)
      ((d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A ≫ (𝟙 A ⊗ₘ d.ev) ≫ runit A) G).comp
    (((tensorRightComp_inv_isModif (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A ≫ (𝟙 A ⊗ₘ d.ev) ≫ runit A) G).comp
      (((tensorRightComp_inv_isModif (assoc A d.dual A) ((𝟙 A ⊗ₘ d.ev) ≫ runit A) G).comp
        ((tensorRightComp_inv_isModif (𝟙 A ⊗ₘ d.ev) (runit A) G).whiskerLeft _)).whiskerLeft _)).whiskerLeft _)
  have h₂ := (lunitInvTensor_isModif A G).whiskerRight (compNat (blockInterchange (d.coev ⊗ₘ 𝟙 A) G)
    (compNat (blockInterchange (assoc A d.dual A) G)
      (compNat (blockInterchange (𝟙 A ⊗ₘ d.ev) G) (blockInterchange (runit A) G))))
  have h₃ := ((srcEventBox_isModif d.coev A G).whiskerRight (compNat (blockInterchange (assoc A d.dual A) G)
    (compNat (blockInterchange (𝟙 A ⊗ₘ d.ev) G) (blockInterchange (runit A) G)))).whiskerLeft
    (lunitInvNaturality (𝟙 A ⊗ₘ G))
  have h₄₀ := ((pentVar₂Mirror_isModif (𝟙 A) (𝟙 d.dual) (𝟙 A) G).preWhisker
    (tensorIdLeft A d.dual (𝟙 A ⊗ₘ G)).symm).postWhisker ((tensorFun B).map₂Iso (Iso.prod
      (tlWhisk A ((tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, d.dual ⊗ A)) (Iso.refl G)))
  rw [← pentIn_eq] at h₄₀
  have h₄ := ((h₄₀.whiskerRight (compNat (blockInterchange (𝟙 A ⊗ₘ d.ev) G) (blockInterchange (runit A) G))).whiskerLeft
    (blockInterchange d.coev (𝟙 A ⊗ₘ G))).whiskerLeft (lunitInvNaturality (𝟙 A ⊗ₘ G))
  have h₅₀ := (assocInvNat_middle_isModif A
    (unitSwapIso ((tensorFun B).mapId (d.dual, A)) (Iso.refl (𝟙 (unitObj B))) d.ev) G).postWhisker
    (tensorIdLeft A (unitObj B) G)
  rw [compNat_whiskerLeft, compNat_whiskerLeft, ← sinkIn_eq] at h₅₀
  have h₅ := ((((h₅₀.whiskerRight (blockInterchange (runit A) G)).whiskerLeft
    (whiskerNatLeft (𝟙 A) (assocInvNat (𝟙 d.dual) (𝟙 A) G))).whiskerLeft
    (slotKappa A d.dual (𝟙 A ⊗ₘ G))).whiskerLeft (blockInterchange d.coev (𝟙 A ⊗ₘ G))).whiskerLeft
    (lunitInvNaturality (𝟙 A ⊗ₘ G))
  have h₆₀ := middleTwoUnitorMirror_isModif A G
  rw [whiskerNatRight_runitNat_id, ← compNat_conj_middle] at h₆₀
  have h₆ := ((((h₆₀.whiskerLeft (whiskerNatLeft (𝟙 A) (whiskerNatRight
    (unitSwapIso ((tensorFun B).mapId (d.dual, A)) (Iso.refl (𝟙 (unitObj B))) d.ev) G))).whiskerLeft
    (whiskerNatLeft (𝟙 A) (assocInvNat (𝟙 d.dual) (𝟙 A) G))).whiskerLeft
    (slotKappa A d.dual (𝟙 A ⊗ₘ G))).whiskerLeft (blockInterchange d.coev (𝟙 A ⊗ₘ G))).whiskerLeft
    (lunitInvNaturality (𝟙 A ⊗ₘ G))
  have h₇ := (((tensorLeftComp₃_isModif A (assocInvNat (𝟙 d.dual) (𝟙 A) G) (whiskerNatRight
    (unitSwapIso ((tensorFun B).mapId (d.dual, A)) (Iso.refl (𝟙 (unitObj B))) d.ev) G)
    (lunitNat G)).whiskerLeft (slotKappa A d.dual (𝟙 A ⊗ₘ G))).whiskerLeft
    (blockInterchange d.coev (𝟙 A ⊗ₘ G))).whiskerLeft (lunitInvNaturality (𝟙 A ⊗ₘ G))
  rw [srcBottomPast_eq_compNat, sinkBottomPast_eq_compNat, tlComp₂₂_eq_whiskerNatLeft]
  unfold slotKappaInv
  rw [compNat_conj_middle, compNat_whiskerRight, sinkOut_eq]
  unfold TwoDualizableData.lowerTriangleOpen
  refine IsModif.bicategoricalIsoComp h₁ ?_ (IsModif.bicategoricalIsoComp h₂ ?_ (IsModif.bicategoricalIsoComp h₃ ?_
    (IsModif.bicategoricalIsoComp h₄ ?_ (IsModif.bicategoricalIsoComp h₅ ?_ (IsModif.bicategoricalIsoComp h₆ ?_
      (IsModif.bicategoricalIsoComp h₇ ?_ (IsModif.id _)))))))
  all_goals
    unfold IsModif
    simp only [compNat_hom, slotKappa, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

/-- **The opened lower triangle moves past an event** (the right twin of `upperTriangleOpen_natural`):
`blockInterchange d.T G` conjugated by `lowerTriangleOpen` at both ends is the pasting of the source move
`srcBottomPast d.coev (𝟙 A ⊗ₘ G)` and the sink move `U_A ⊗ sinkBottomPast d.ev G` (`lowerTriangleOpen_isModif`). -/
theorem lowerTriangleOpen_natural {A : B} (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') :
    blockInterchange d.T G ≪≫ whiskerRightIso (d.lowerTriangleOpen R) (𝟙 A ⊗ₘ G) =
      whiskerLeftIso (𝟙 A ⊗ₘ G) (d.lowerTriangleOpen R') ≪≫
        compNat (srcBottomPast d.coev (𝟙 A ⊗ₘ G)) (tlComp₂₂ A (sinkBottomPast d.ev G)) := by
  ext
  exact (d.lowerTriangleOpen_isModif G).eq.symm

/-- `lowerTriangleOpen_natural` solved for the slide of the opened pair `(C_1, E_x)` past an event `E : R₁ ⟶ R₂` (G4's
`dtbBack` shape): the opened triangle at `R₁` whiskered by `U_A ⊗ E`, then the inverse moves, is the block interchange
backwards followed by the opened triangle at `R₂`. -/
theorem lowerTriangleOpen_slide {A : B} (d : TwoDualizableData A) {R₁ R₂ : B} (E : R₁ ⟶ R₂) :
    (d.lowerTriangleOpen R₁).hom ▷ (𝟙 A ⊗ₘ E) ≫ (α_ _ _ _).hom ≫
        (lunitInv (A ⊗ R₁) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ R₁)) ≫ assoc A d.dual (A ⊗ R₁)) ◁
          (tlComp₂₂ A (sinkBottomPast d.ev E)).inv ≫
        (α_ _ _ _).inv ≫
        (srcBottomPast d.coev (𝟙 A ⊗ₘ E)).inv ▷ (𝟙 A ⊗ₘ (assocInv d.dual A R₂ ≫ (d.ev ⊗ₘ 𝟙 R₂) ≫ lunit R₂)) ≫
        (α_ _ _ _).hom =
      (blockInterchange d.T E).inv ≫ (𝟙 A ⊗ₘ E) ◁ (d.lowerTriangleOpen R₂).hom := by
  have h := congrArg Iso.hom (d.lowerTriangleOpen_natural E)
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
  rw [(Iso.eq_inv_comp _).mpr h, compNat_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc,
    hom_inv_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]

end LowerTriangle

end TwoDualizableData


/-! ### v5 (a1c63, a0426): the regrouped source carry in hexagon form, `sinkBottomPast_id` -/


section Generic

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (H : C ⥤ᵖ D)

/-- The inverse of a carried square is the carried inverse. -/
theorem MonoidalBicategory.postNat_symm {P Q R S : C} {a : P ⟶ Q} {g' : Q ⟶ R} {g : P ⟶ S} {b : S ⟶ R}
    (m : a ≫ g' ≅ g ≫ b) : (postNat H m).symm = postNat H m.symm := by
  ext
  simp only [postNat, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, PrelaxFunctor.map₂Iso_inv,
    PrelaxFunctor.map₂Iso_hom, Category.assoc]

/-- **The letter hexagon of a modification**: a letter `θ : W ≅ a ⊙ b` between two words, a square `n₀` of `W` and the
squares `N₁`, `N₂` of `a`, `b` at endo-events `x`, `x'`, `y`, with `θ` a modification from `n₀` to the pasting of
`N₁⁻¹`, `N₂`, give the hexagon: the swap `N₁⁻¹ ▷ b`, then the pasting of `θ⁻¹ ; l⁻¹` (the letter as a square over
`U`) with `N₂`, equals the pasting of the trivial square of `x` with `θ⁻¹ ; l⁻¹`, then `U ◁ n₀`. -/
theorem IsModif.letter_hex {P Q R : C} {x : P ⟶ P} {x' : Q ⟶ Q} {y : R ⟶ R} {a : P ⟶ Q} {b : Q ⟶ R} {W : P ⟶ R}
    {N₁ : a ≫ x' ≅ x ≫ a} {N₂ : x' ≫ b ≅ b ≫ y} {n₀ : x ≫ W ≅ W ≫ y} (θ : W ≅ a ≫ b)
    (h : IsModif n₀ (compNat N₁.symm N₂) θ.hom θ.hom) :
    whiskerRightIso N₁.symm b ≪≫ MonoidalBicategory.squarePaste (θ.symm ≪≫ (λ_ W).symm) N₂ =
      MonoidalBicategory.squarePaste (idNat x) (θ.symm ≪≫ (λ_ W).symm) ≪≫ whiskerLeftIso (𝟙 P) n₀ := by
  have h2 := (IsModif.symm h).eq
  simp only [compNat_hom, Iso.symm_hom, Category.assoc] at h2
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, MonoidalBicategory.squarePaste_hom, Iso.symm_hom,
    idNat_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  calc N₁.inv ▷ b ≫ (α_ a x' b).hom ≫ a ◁ N₂.hom ≫ (α_ a b y).inv ≫ θ.inv ▷ y ≫ (λ_ W).inv ▷ y ≫
        (α_ (𝟙 P) W y).hom
      = (α_ x a b).hom ≫ ((α_ x a b).inv ≫ N₁.inv ▷ b ≫ (α_ a x' b).hom ≫ a ◁ N₂.hom ≫ (α_ a b y).inv ≫
          θ.inv ▷ y) ≫ (λ_ (W ≫ y)).inv := by
        bicategory
    _ = (α_ x a b).hom ≫ (x ◁ θ.inv ≫ n₀.hom) ≫ (λ_ (W ≫ y)).inv := by rw [← h2]
    _ = (α_ x a b).hom ≫ x ◁ θ.inv ≫ (λ_ (x ≫ W)).inv ≫ 𝟙 P ◁ n₀.hom := by
        simp only [Category.assoc]; rw [leftUnitor_inv_naturality]
    _ = _ := by bicategory

end Generic

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `whiskerNatLeft f` of a square whose event is rewritten by `φ`: the rewriting passes through `⊗` as `U_f ⊗ φ`
(the twin of `whiskerNatRight_whiskerRightIso`). -/
theorem whiskerNatLeft_whiskerRightIso {A A' : B} (f : A ⟶ A') {X X' Y Y' : B} {x₀ x : X ⟶ X'} (φ : x₀ ≅ x)
    {s' : X' ⟶ Y'} {s : X ⟶ Y} {y : Y ⟶ Y'} (n : x ≫ s' ≅ s ≫ y) :
    whiskerNatLeft f (whiskerRightIso φ s' ≪≫ n) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) φ)) (𝟙 A' ⊗ₘ s') ≪≫ whiskerNatLeft f n := by
  rw [whiskerNatLeft_eq_postNat, whiskerNatLeft_eq_postNat, postNat_whiskerRight]
  congr 1
  ext
  all_goals
    simp only [Iso.trans_hom, Iso.prod_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom,
      CategoryTheory.prod_comp_fst, CategoryTheory.prod_comp_snd]
    simp

/-- The square of `a_{z₁,z₂⊗r}` at an event `t` on the rest, the entering event written on `U_{z₁⊗(z₂⊗r)}` (as the
output of `blockInterchange`) instead of on `U_{z₁} ⊗ (U_{z₂} ⊗ U_r)`: the unit constraint moves to the output. -/
theorem slotKappa_nest_conj (z₁ z₂ r : B) {T T' : B} (t : T ⟶ T') :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod
          (tlWhisk z₁ ((tensorFun B).mapId (z₂, r)) ≪≫ (tensorFun B).mapId (z₁, z₂ ⊗ r)).symm (Iso.refl t)))
        (assoc z₁ (z₂ ⊗ r) T') ≪≫ assocNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ 𝟙 r) t =
      slotKappa z₁ (z₂ ⊗ r) t ≪≫ whiskerLeftIso (assoc z₁ (z₂ ⊗ r) T) (tlWhisk z₁ (tensorIdLeft z₂ r t).symm) := by
  unfold slotKappa
  ext
  have h := assocNat_natural (f := 𝟙 z₁) (f₁ := 𝟙 z₁) (g := 𝟙 (z₂ ⊗ r)) (g₁ := 𝟙 z₂ ⊗ₘ 𝟙 r) (h := t) (h₁ := t)
    (𝟙 (𝟙 z₁)) ((tensorFun B).mapId (z₂, r)).inv (𝟙 t)
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_inv, tlWhisk,
    tensorIdLeft, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv, Category.assoc]
  rw [show ((((tensorFun B).mapId (z₁, z₂ ⊗ r)).inv ≫
        (tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ ((tensorFun B).mapId (z₂, r)).inv)) ×ₘ 𝟙 t) =
      (((tensorFun B).mapId (z₁, z₂ ⊗ r)).inv ×ₘ 𝟙 t) ≫
        ((tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ ((tensorFun B).mapId (z₂, r)).inv) ×ₘ 𝟙 t) from
      Prod.ext rfl (Category.comp_id _).symm,
    PrelaxFunctor.map₂_comp, comp_whiskerRight, Category.assoc, h]

/-- The square of `a_{z₁⊗z₂,r}` at an event `t` on the rest, the entering event written on `U_{(z₁⊗z₂)⊗r}` instead of
on `(U ⊗ U) ⊗ U`: the unit constraint `ι_{z₁,z₂}` moves to the output. -/
theorem slotKappa_assocNat_conj (z₁ z₂ r : B) {T T' : B} (t : T ⟶ T') :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod
          (tensorIdLeft z₁ z₂ (𝟙 r) ≪≫ (tensorFun B).mapId (z₁ ⊗ z₂, r)).symm (Iso.refl t))) (assoc (z₁ ⊗ z₂) r T') ≪≫
        assocNat (𝟙 z₁ ⊗ₘ 𝟙 z₂) (𝟙 r) t =
      slotKappa (z₁ ⊗ z₂) r t ≪≫ whiskerLeftIso (assoc (z₁ ⊗ z₂) r T) (tensorIdLeft z₁ z₂ (𝟙 r ⊗ₘ t)).symm := by
  unfold slotKappa
  ext
  have h := assocNat_natural (f := 𝟙 (z₁ ⊗ z₂)) (f₁ := 𝟙 z₁ ⊗ₘ 𝟙 z₂) (g := 𝟙 r) (g₁ := 𝟙 r) (h := t) (h₁ := t)
    ((tensorFun B).mapId (z₁, z₂)).inv (𝟙 (𝟙 r)) (𝟙 t)
  have e : (tensorFun B).map₂ (𝟙 (𝟙 r) ×ₘ 𝟙 t) = 𝟙 (𝟙 r ⊗ₘ t) := (tensorFun B).map₂_id (𝟙 r ×ₘ t)
  rw [e] at h
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_inv, tensorIdLeft,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc]
  rw [show ((((tensorFun B).mapId (z₁ ⊗ z₂, r)).inv ≫
        (tensorFun B).map₂ (((tensorFun B).mapId (z₁, z₂)).inv ×ₘ 𝟙 (𝟙 r))) ×ₘ 𝟙 t) =
      (((tensorFun B).mapId (z₁ ⊗ z₂, r)).inv ×ₘ 𝟙 t) ≫
        ((tensorFun B).map₂ (((tensorFun B).mapId (z₁, z₂)).inv ×ₘ 𝟙 (𝟙 r)) ×ₘ 𝟙 t) from
      Prod.ext rfl (Category.comp_id _).symm,
    PrelaxFunctor.map₂_comp, comp_whiskerRight, Category.assoc, h]

/-- The square `a_{(U,U,U)} ⊗ t` of `a ⊗ U` at an event `t` on the rest, its events written on `U_{(z₁⊗z₂)⊗r}` and
`U_{z₁⊗(z₂⊗r)}` through the nested unit constraints: `blockInterchange a t` (`assocNat_id_id_id`). -/
theorem whiskerNatRight_assocNat_id_conj (z₁ z₂ r : B) {T T' : B} (t : T ⟶ T') :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod
          (tensorIdLeft z₁ z₂ (𝟙 r) ≪≫ (tensorFun B).mapId (z₁ ⊗ z₂, r)).symm (Iso.refl t)))
        (assoc z₁ z₂ r ⊗ₘ 𝟙 T') ≪≫ whiskerNatRight (assocNat (𝟙 z₁) (𝟙 z₂) (𝟙 r)) t =
      blockInterchange (assoc z₁ z₂ r) t ≪≫ whiskerLeftIso (assoc z₁ z₂ r ⊗ₘ 𝟙 T) ((tensorFun B).map₂Iso (Iso.prod
          (tlWhisk z₁ ((tensorFun B).mapId (z₂, r)) ≪≫ (tensorFun B).mapId (z₁, z₂ ⊗ r)).symm (Iso.refl t))) := by
  rw [whiskerNatRight_eq_postNat, blockInterchange_eq_postNat, postNat_whiskerRight, postNat_whiskerLeft,
    assocNat_id_id_id]
  congr 1
  ext
  all_goals
    simp only [Iso.trans_hom, Iso.prod_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.refl_hom,
      unitSwapIso_hom]
    simp

/-- The two squares of the re-nesting `Φ = a ⊙ (U ⊗ a)` at an event on the rest, the entering event written on
`U_{z₁⊗(z₂⊗r)}`: `κ_{z₁,z₂⊗r}` then `U ⊗ κ_{z₂,r}` (`slotKappa_nest_conj`, the unit constraints pushed through). -/
theorem nestNat_conj (z₁ z₂ r : B) {T T' : B} (t : T ⟶ T') :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod
          (tlWhisk z₁ ((tensorFun B).mapId (z₂, r)) ≪≫ (tensorFun B).mapId (z₁, z₂ ⊗ r)).symm (Iso.refl t)))
        (assoc z₁ (z₂ ⊗ r) T' ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r T')) ≪≫
        compNat (assocNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ 𝟙 r) t) (whiskerNatLeft (𝟙 z₁) (assocNat (𝟙 z₂) (𝟙 r) t)) =
      compNat (slotKappa z₁ (z₂ ⊗ r) t) (whiskerNatLeft (𝟙 z₁) (slotKappa z₂ r t)) := by
  rw [compNat_whiskerRight, slotKappa_nest_conj, compNat_conj_middle]
  unfold slotKappa
  rw [whiskerNatLeft_whiskerRightIso]

/-- The source square of the pentagonator at `(U_{z₁}, U_{z₂}, U_r, t)`, its event written on `U_{(z₁⊗z₂)⊗r}`: the
pasting of `blockInterchange a t` with the two squares of the re-nesting. -/
theorem pentSrcNat_unit_unit_rest (z₁ z₂ r : B) {T T' : B} (t : T ⟶ T') :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod
          (tensorIdLeft z₁ z₂ (𝟙 r) ≪≫ (tensorFun B).mapId (z₁ ⊗ z₂, r)).symm (Iso.refl t))) (pentSrc z₁ z₂ r T') ≪≫
        pentSrcNat (𝟙 z₁) (𝟙 z₂) (𝟙 r) t =
      compNat (blockInterchange (assoc z₁ z₂ r) t)
        (compNat (slotKappa z₁ (z₂ ⊗ r) t) (whiskerNatLeft (𝟙 z₁) (slotKappa z₂ r t))) := by
  unfold pentSrcNat
  rw [compNat_whiskerRight, whiskerNatRight_assocNat_id_conj, compNat_conj_middle, nestNat_conj]

/-- The target square of the pentagonator at `(U_{z₁}, U_{z₂}, U_r, t)`, its event written on `U_{(z₁⊗z₂)⊗r}`: the
pasting of `κ_{z₁⊗z₂,r}` with `κ_{z₁,z₂}` at `U_r ⊗ t`. -/
theorem pentTgtNat_unit_unit_rest (z₁ z₂ r : B) {T T' : B} (t : T ⟶ T') :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod
          (tensorIdLeft z₁ z₂ (𝟙 r) ≪≫ (tensorFun B).mapId (z₁ ⊗ z₂, r)).symm (Iso.refl t))) (pentTgt z₁ z₂ r T') ≪≫
        pentTgtNat (𝟙 z₁) (𝟙 z₂) (𝟙 r) t =
      compNat (slotKappa (z₁ ⊗ z₂) r t) (slotKappa z₁ z₂ (𝟙 r ⊗ₘ t)) := by
  unfold pentTgtNat
  rw [compNat_whiskerRight, slotKappa_assocNat_conj, compNat_conj_middle]
  rfl

/-- **The pentagonator is natural in its last strand**, at the identity boxes `U_{z₁}`, `U_{z₂}`, `U_r` and with the
event written on `U_{(z₁⊗z₂)⊗r}` (the T-twin of `pentagonator_isModif_unit_unit`). -/
theorem pentagonator_isModif_unit_unit_rest (z₁ z₂ r : B) {T T' : B} (t : T ⟶ T') :
    IsModif (compNat (blockInterchange (assoc z₁ z₂ r) t)
        (compNat (slotKappa z₁ (z₂ ⊗ r) t) (whiskerNatLeft (𝟙 z₁) (slotKappa z₂ r t))))
      (compNat (slotKappa (z₁ ⊗ z₂) r t) (slotKappa z₁ z₂ (𝟙 r ⊗ₘ t)))
      (pentagonator z₁ z₂ r T').hom (pentagonator z₁ z₂ r T).hom := by
  have h := (pentagonator_isModif (𝟙 z₁) (𝟙 z₂) (𝟙 r) t).preWhisker ((tensorFun B).map₂Iso (Iso.prod
    (tensorIdLeft z₁ z₂ (𝟙 r) ≪≫ (tensorFun B).mapId (z₁ ⊗ z₂, r)).symm (Iso.refl t)))
  rwa [pentSrcNat_unit_unit_rest, pentTgtNat_unit_unit_rest] at h

/-- The interchange of `S` with the box `U_r` carried along `U ⊗ t` (`blockInterchange S U_r ⊗ t`), its output event
written on `U_{W⊗r}` through `ι_{W,r}`, is `blockInterchange (S ⊗ U_r) t` with its input event written on `U_{Z⊗r}`
(`blockInterchange_id_right`). -/
theorem whiskerNatRight_blockInterchange_id_conj {Z W : B} (S : Z ⟶ W) (r : B) {T T' : B} (t : T ⟶ T') :
    postNat (tensorFun B) (Iso.prod (postNat (tensorFun B)
          (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (ρ_ (𝟙 r) ≪≫ (λ_ (𝟙 r)).symm) :
            (𝟙 Z ×ₘ 𝟙 r) ≫ (S ×ₘ 𝟙 r) ≅ (S ×ₘ 𝟙 r) ≫ (𝟙 W ×ₘ 𝟙 r))) (idNat t) :
          ((𝟙 Z ⊗ₘ 𝟙 r) ×ₘ t) ≫ ((S ⊗ₘ 𝟙 r) ×ₘ 𝟙 T') ≅ ((S ⊗ₘ 𝟙 r) ×ₘ 𝟙 T) ≫ ((𝟙 W ⊗ₘ 𝟙 r) ×ₘ t)) ≪≫
        whiskerLeftIso ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 T) (tensorIdLeft W r t) =
      whiskerRightIso (tensorIdLeft Z r t) ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 T') ≪≫ blockInterchange (S ⊗ₘ 𝟙 r) t := by
  rw [blockInterchange_eq_postNat, ← blockInterchange_eq_postNat S (𝟙 r), blockInterchange_id_right]
  unfold tensorIdLeft
  rw [postNat_whiskerLeft, postNat_whiskerRight]
  congr 1
  ext
  all_goals
    simp only [Iso.trans_hom, Iso.prod_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.refl_hom,
      unitSwapIso_hom, idNat]
    simp

/-- The naturality square `a•_{(S, U_r, U_T)}` of `a•` is natural in the rest: along `t : T ⟶ T'` its instances satisfy
the modification axiom from the pasting of the interchange of `S` with `U_r ⊗ t` and `κ⁻_{W,r}` to the pasting of
`κ⁻_{Z,r}` and `blockInterchange (S ⊗ U_r) t` (the T-twin of `assocInvNat_mid_isModif`). -/
theorem assocInvNat_rest_isModif {Z W : B} (S : Z ⟶ W) (r : B) {T T' : B} (t : T ⟶ T') :
    IsModif
      (compNat (postNat (tensorFun B) (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (whiskerNatLeft (𝟙 r) (idNat t))))
        (slotKappaInv W r t))
      (compNat (slotKappaInv Z r t) (blockInterchange (S ⊗ₘ 𝟙 r) t))
      (assocInvNat S (𝟙 r) (𝟙 T')).hom (assocInvNat S (𝟙 r) (𝟙 T)).hom := by
  have h := IsModif.interchange (assocEquiv B).inv
    (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (Iso.prod (ρ_ (𝟙 r) ≪≫ (λ_ (𝟙 r)).symm) (idNat t)) :
      (𝟙 Z ×ₘ (𝟙 r ×ₘ t)) ≫ (S ×ₘ (𝟙 r ×ₘ 𝟙 T')) ≅ (S ×ₘ (𝟙 r ×ₘ 𝟙 T)) ≫ (𝟙 W ×ₘ (𝟙 r ×ₘ t)))
  rw [postNat_assocSource, postNat_assocTarget] at h
  -- the same statement with the 1-cells written through `⊗ₘ` (the forms of `postNat_assocSource/Target`)
  have h' : IsModif
      (compNat (postNat (tensorFun B) (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (whiskerNatLeft (𝟙 r) (idNat t))))
        (assocInvNat (𝟙 W) (𝟙 r) t))
      (compNat (assocInvNat (𝟙 Z) (𝟙 r) t)
        (postNat (tensorFun B) (Iso.prod (postNat (tensorFun B)
          (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (ρ_ (𝟙 r) ≪≫ (λ_ (𝟙 r)).symm) :
            (𝟙 Z ×ₘ 𝟙 r) ≫ (S ×ₘ 𝟙 r) ≅ (S ×ₘ 𝟙 r) ≫ (𝟙 W ×ₘ 𝟙 r))) (idNat t) :
          ((𝟙 Z ⊗ₘ 𝟙 r) ×ₘ t) ≫ ((S ⊗ₘ 𝟙 r) ×ₘ 𝟙 T') ≅ ((S ⊗ₘ 𝟙 r) ×ₘ 𝟙 T) ≫ ((𝟙 W ⊗ₘ 𝟙 r) ×ₘ t))))
      (assocInvNat S (𝟙 r) (𝟙 T')).hom (assocInvNat S (𝟙 r) (𝟙 T)).hom := h
  have h2 := h'.postWhisker (tensorIdLeft W r t)
  rw [compNat_whiskerLeft, compNat_whiskerLeft, whiskerNatRight_blockInterchange_id_conj,
    ← compNat_conj_middle] at h2
  exact h2

/-- **The regrouping is a modification in the rest**: along `t : T ⟶ T'`, the instances `srcRegroup S r T`,
`srcRegroup S r T'` satisfy the modification axiom from the carry `srcBottomPast S (U_r ⊗ t)` to the pasting of
`blockInterchange ins t` (the regrouped source passed by the event) with the two squares of the re-nesting
(`κ_{z₁,z₂⊗r}`, `U ⊗ κ_{z₂,r}`). Factor by factor, as `srcBottomPast_srcRegroup`: the tensorator
(`tensorRightComp_inv_isModif`), Stay's `λ` (`lunitInvTensor_isModif`), `a•` (`assocInvNat_rest_isModif`), the unit
constraint (`tensorIdRight_isModif`), the pentagonator (`pentagonator_isModif_unit_unit_rest`), the counit of `a`. -/
theorem srcRegroup_isModif_rest {z₁ z₂ T T' : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B) (t : T ⟶ T') :
    IsModif (srcBottomPast S (𝟙 r ⊗ₘ t))
      (compNat (blockInterchange (lunitInv r ≫ (S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) t)
        (compNat (slotKappa z₁ (z₂ ⊗ r) t) (whiskerNatLeft (𝟙 z₁) (slotKappa z₂ r t))))
      (srcRegroup S r T').hom (srcRegroup S r T).hom := by
  have hcounit : IsModif
      (compNat (compNat (slotKappaInv (z₁ ⊗ z₂) r t) (slotKappa (z₁ ⊗ z₂) r t)) (slotKappa z₁ z₂ (𝟙 r ⊗ₘ t)))
      (compNat (idNat (𝟙 (z₁ ⊗ z₂) ⊗ₘ (𝟙 r ⊗ₘ t))) (slotKappa z₁ z₂ (𝟙 r ⊗ₘ t)))
      ((assocCounit (z₁ ⊗ z₂) r T').hom ▷ assoc z₁ z₂ (r ⊗ T'))
      ((assocCounit (z₁ ⊗ z₂) r T).hom ▷ assoc z₁ z₂ (r ⊗ T)) := by
    have h := (assocCounit_isModif (𝟙 (z₁ ⊗ z₂)) (𝟙 r) t).whiskerRight (slotKappa z₁ z₂ (𝟙 r ⊗ₘ t))
    rwa [← slotKappaInv_kappa] at h
  rw [srcBottomPast_eq_compNat]
  unfold srcRegroup
  simp only [Iso.symm_hom]
  refine IsModif.symm ?_
  refine IsModif.bicategoricalIsoComp
    (((tensorRightComp_inv_isModif (lunitInv r) ((S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) t).comp
      (IsModif.whiskerLeft (blockInterchange (lunitInv r) t)
        (tensorRightComp_inv_isModif (S ⊗ₘ 𝟙 r) (assoc z₁ z₂ r) t))).whiskerRight
      (compNat (slotKappa z₁ (z₂ ⊗ r) t) (whiskerNatLeft (𝟙 z₁) (slotKappa z₂ r t)))) ?_
    (IsModif.bicategoricalIsoComp
    ((lunitInvTensor_isModif r t).whiskerRight
      (compNat (blockInterchange (S ⊗ₘ 𝟙 r) t) (compNat (blockInterchange (assoc z₁ z₂ r) t)
        (compNat (slotKappa z₁ (z₂ ⊗ r) t) (whiskerNatLeft (𝟙 z₁) (slotKappa z₂ r t)))))) ?_
    (IsModif.bicategoricalIsoComp
    (((assocInvNat_rest_isModif S r t).symm.whiskerRight
      (compNat (blockInterchange (assoc z₁ z₂ r) t)
        (compNat (slotKappa z₁ (z₂ ⊗ r) t) (whiskerNatLeft (𝟙 z₁) (slotKappa z₂ r t))))).whiskerLeft
      (lunitInvNaturality (𝟙 r ⊗ₘ t))) ?_
    (IsModif.bicategoricalIsoComp
    (((tensorIdRight_isModif S r t).whiskerRight
      (compNat (slotKappaInv (z₁ ⊗ z₂) r t) (compNat (blockInterchange (assoc z₁ z₂ r) t)
        (compNat (slotKappa z₁ (z₂ ⊗ r) t) (whiskerNatLeft (𝟙 z₁) (slotKappa z₂ r t)))))).whiskerLeft
      (lunitInvNaturality (𝟙 r ⊗ₘ t))) ?_
    (IsModif.bicategoricalIsoComp
    (((((pentagonator_isModif_unit_unit_rest z₁ z₂ r t).whiskerLeft (slotKappaInv (z₁ ⊗ z₂) r t)).comp
      ((IsModif.associator_inv (slotKappaInv (z₁ ⊗ z₂) r t) (slotKappa (z₁ ⊗ z₂) r t)
        (slotKappa z₁ z₂ (𝟙 r ⊗ₘ t))).comp
      (hcounit.comp (IsModif.leftUnitor (slotKappa z₁ z₂ (𝟙 r ⊗ₘ t)))))).whiskerLeft
      (blockInterchange S (𝟙 r ⊗ₘ t))).whiskerLeft (lunitInvNaturality (𝟙 r ⊗ₘ t))) ?_
    (IsModif.id _)))))
  all_goals
    unfold IsModif
    simp only [compNat_hom]
    bicategory

/-- **The carry commutes with the regrouping, T-version** (the event on the rest): carrying `U_r ⊗ t` past
`ev_{r⊗T}` and regrouping is regrouping first, then passing the regrouped source `ins ⊗ U` by the event
(`blockInterchange`) and crossing the two associators (`κ`). -/
theorem srcBottomPast_srcRegroup_rest {z₁ z₂ T T' : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B) (t : T ⟶ T') :
    srcBottomPast S (𝟙 r ⊗ₘ t) ≪≫ whiskerRightIso (srcRegroup S r T) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 r ⊗ₘ t))) =
      whiskerLeftIso (𝟙 r ⊗ₘ t) (srcRegroup S r T') ≪≫
        compNat (blockInterchange (lunitInv r ≫ (S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) t)
          (compNat (slotKappa z₁ (z₂ ⊗ r) t) (whiskerNatLeft (𝟙 z₁) (slotKappa z₂ r t))) := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  exact (srcRegroup_isModif_rest S r t).eq.symm

/-! ### a0426's hexagon form: the definitions `srcAt`, `srcNest`, `srcSwap` live here (their canonical home; a0426's
SrcCarryHex scratch defines them only locally) -/

/-- (a0426) The source `S` inserted at the bottom of the stacking `X`. -/
abbrev srcAt {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (X : B) : X ⟶ z₁ ⊗ (z₂ ⊗ X) :=
  lunitInv X ≫ (S ⊗ₘ 𝟙 X) ≫ assoc z₁ z₂ X

/-- (a0426) The re-nesting `Φ_Y = a ⊙ (U ⊗ a)`. -/
abbrev srcNest (z₁ z₂ r Y : B) : (z₁ ⊗ (z₂ ⊗ r)) ⊗ Y ⟶ z₁ ⊗ (z₂ ⊗ (r ⊗ Y)) :=
  assoc z₁ (z₂ ⊗ r) Y ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r Y)

/-- (a0426) The swap of the regrouped source with its idle companions. -/
def srcSwap {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B) :
    srcAt S r ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ 𝟙 r)) ≅ 𝟙 r ≫ srcAt S r :=
  whiskerLeftIso (srcAt S r) (tlWhisk z₁ ((tensorFun B).mapId (z₂, r)) ≪≫ (tensorFun B).mapId (z₁, z₂ ⊗ r)) ≪≫
    ρ_ (srcAt S r) ≪≫ (λ_ (srcAt S r)).symm

/-- `srcSwap` is the inverse of the carry of `U_r` (`srcBottomPast_id`). -/
theorem srcSwap_symm {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B) :
    (srcSwap S r).symm = srcBottomPast S (𝟙 r) := by
  rw [srcBottomPast_id]
  ext
  simp [srcSwap]

/-- The swap `srcSwap S r × (U ⊙ t ≅ t ⊙ U)` carried through `⊗`, inverted: `blockInterchange ins t` with its output
event rewritten from `U_{z₁⊗(z₂⊗r)}` to `U ⊗ (U ⊗ U)`. -/
theorem srcRegroup_hex_src_eq {z₁ z₂ r : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {Y Y' : B} (t : Y ⟶ Y') :
    (postNat (tensorFun B) (Iso.prod (srcSwap S r) (λ_ t ≪≫ (ρ_ t).symm) :
        (srcAt S r ×ₘ 𝟙 Y) ≫ ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ 𝟙 r)) ×ₘ t) ≅ (𝟙 r ×ₘ t) ≫ (srcAt S r ×ₘ 𝟙 Y'))).symm =
      blockInterchange (srcAt S r) t ≪≫ whiskerLeftIso (srcAt S r ⊗ₘ 𝟙 Y) ((tensorFun B).map₂Iso (Iso.prod
        (tlWhisk z₁ ((tensorFun B).mapId (z₂, r)) ≪≫ (tensorFun B).mapId (z₁, z₂ ⊗ r)).symm (Iso.refl t))) := by
  rw [postNat_symm, blockInterchange_eq_postNat, postNat_whiskerLeft]
  congr 1
  ext
  all_goals
    simp only [Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.prod_inv, Iso.trans_hom, Iso.prod_hom,
      whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.refl_hom, srcSwap, Category.assoc]
    simp

/-- **The regrouping letter hexagon** (a0426's form of the T-version): the regrouped source `ins ⊗ U_Y` and an event
`e₀` on the rest `Y` cross the re-nesting `Φ_Y` in either order (`srcRegroup_isModif_rest`, `IsModif.letter_hex`). -/
theorem srcRegroup_hex {z₁ z₂ r Y : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (e₀ : Y ⟶ Y) :
    whiskerRightIso (postNat (tensorFun B) (Iso.prod (srcSwap S r) (λ_ e₀ ≪≫ (ρ_ e₀).symm) :
          (srcAt S r ×ₘ 𝟙 Y) ≫ ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ 𝟙 r)) ×ₘ e₀) ≅ (𝟙 r ×ₘ e₀) ≫ (srcAt S r ×ₘ 𝟙 Y))).symm
        (srcNest z₁ z₂ r Y) ≪≫
        squarePaste ((srcRegroup S r Y).symm ≪≫ (λ_ _).symm)
          (compNat (assocNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ 𝟙 r) e₀) (whiskerNatLeft (𝟙 z₁) (assocNat (𝟙 z₂) (𝟙 r) e₀))) =
      squarePaste (idNat (𝟙 r ⊗ₘ e₀)) ((srcRegroup S r Y).symm ≪≫ (λ_ _).symm) ≪≫
        whiskerLeftIso (𝟙 (r ⊗ Y)) (srcBottomPast S (𝟙 r ⊗ₘ e₀)) := by
  have h := srcRegroup_isModif_rest S r e₀
  rw [← nestNat_conj, ← compNat_conj_middle, ← srcRegroup_hex_src_eq] at h
  exact IsModif.letter_hex (srcRegroup S r Y) h

end MonoidalBicategory


namespace MonoidalBicategory

section SinkCarry

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **The unit law of the sink carry**: the carry of `U_R` past the sink is the unitors of `B` and the unit constraints
`ι` of `⊗` (`U ⊗ (U ⊗ U) ≅ U_{y₁ ⊗ (y₂ ⊗ R)}`), `sinkBottomPast_id_box` at the trivial box. -/
theorem sinkBottomPast_id {y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    sinkBottomPast F (𝟙 R) =
      whiskerRightIso (tlWhisk y₁ ((tensorFun B).mapId (y₂, R)) ≪≫ (tensorFun B).mapId (y₁, y₂ ⊗ R))
          (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ≪≫
        λ_ _ ≪≫ (ρ_ _).symm := by
  rw [sinkBottomPast_id_box F (Iso.refl (𝟙 R))]
  have e : (tensorFun B).map₂ (𝟙 (𝟙 y₂) ×ₘ 𝟙 (𝟙 R)) = 𝟙 (𝟙 y₂ ⊗ₘ 𝟙 R) := (tensorFun B).map₂_id (𝟙 y₂ ×ₘ 𝟙 R)
  ext
  simp [unitSwapIso_hom, tensorIdNest, tensorIdIso, tlWhisk, e]

end SinkCarry

end MonoidalBicategory


namespace BraidedMonoidalBicategory

section SquareTools

/-! The square tools of the jump proofs (moved here from `JumpXiStretch`, where they sat under `omit`): they need only a
bicategory. -/

variable {B : Type u} [Bicategory.{w, v} B]

/-- Conjugating a square by isomorphisms of its two horizontal sides is a modification. -/
theorem IsModif.of_conj_sides {P Q R S' : B} {x : P ⟶ Q} {y : S' ⟶ R} {s s' : Q ⟶ R} {t t' : P ⟶ S'}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} (e : s ≅ s') (e' : t ≅ t')
    (h : n' = whiskerLeftIso x e.symm ≪≫ n ≪≫ whiskerRightIso e' y) : IsModif n n' e.hom e'.hom := by
  subst h; unfold IsModif; simp

/-- An iso on the top edge of the first square of `compNat` comes out in front, whiskered by `x` and the top edge of
the second square. -/
theorem compNat_conj_top_first {P Q R S' T U : B} {x : P ⟶ Q} {s₁ s₁' : Q ⟶ R} {s₂ : R ⟶ S'} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S'} (e : s₁' ≅ s₁) (n : x ≫ s₁ ≅ t₁ ≫ y₁) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    compNat (whiskerLeftIso x e ≪≫ n) m = whiskerLeftIso x (whiskerRightIso e s₂) ≪≫ compNat n m := by
  ext; simp [compNat]

/-- An iso on the top edge of the second square of `compNat` comes out in front, whiskered by `x` and the top edge of
the first square. -/
theorem compNat_conj_top_second {P Q R S' T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ s₂' : R ⟶ S'} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S'} (n : x ≫ s₁ ≅ t₁ ≫ y₁) (e : s₂' ≅ s₂) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    compNat n (whiskerLeftIso y₁ e ≪≫ m) = whiskerLeftIso x (whiskerLeftIso s₁ e) ≪≫ compNat n m := by
  ext
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc, associator_inv_naturality_right_assoc]

/-- The book of a square along an adjoint equivalence `e ⊣ e'` with counit `ε : e' ≫ e ≅ 𝟙` (the shape of `c5_bookOf`, which
is the case `e = a`, `ε = assocCounit`). -/
def bookOfE {P P' R S' : B} {e : P ⟶ P'} {e' : P' ⟶ P} (ε : e' ≫ e ≅ 𝟙 P') {s : P' ⟶ R} {t : P ⟶ S'} {y : S' ⟶ R}
    (n : e ≫ s ≅ t ≫ y) : s ≅ e' ≫ (t ≫ y) :=
  (λ_ s).symm ≪≫ whiskerRightIso ε.symm s ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso e' n

theorem IsModif.bookE_eq {P P' R S' : B} {e : P ⟶ P'} {e' : P' ⟶ P} (ε : e' ≫ e ≅ 𝟙 P') {s s' : P' ⟶ R}
    {t t' : P ⟶ S'} {y : S' ⟶ R} {n : e ≫ s ≅ t ≫ y} {n' : e ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t'}
    (h : IsModif n n' θ θ') : (bookOfE ε n).hom ≫ e' ◁ (θ' ▷ y) = θ ≫ (bookOfE ε n').hom := by
  simp only [bookOfE, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← whiskerLeft_comp, ← h.eq, whiskerLeft_comp, ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]

end SquareTools

end BraidedMonoidalBicategory

end Cattrace
