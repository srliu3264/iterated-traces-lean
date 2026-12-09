import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpStrandNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpStackNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpOverNat

/-!
# The jump over a strand is natural in the jumped strand; a mover passes the top jump

STATEMENT FILE (G3, for the helper), second part of the `jumpOver` mirror (first part: `JumpOverNat_stmt.lean`).
The crossing `crossOver z₁ z₂ w T` of that file is written out here (`(𝟙 w ⊗ₘ assocInv z₁ z₂ T) ≫ assocInv w (z₁ ⊗ z₂) T ≫
(braid w (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (z₁ ⊗ z₂) w T ≫ assoc z₁ z₂ (w ⊗ T)`), so that this file imports landed modules only.
Deliverable: the file with only the `sorry`s replaced; helpers `jo_`-prefixed in a section above.
Consumers: the walk block `g1eRASq21Blk537`: `jumpOverStrand_strand_isModif` for the box `M` on the jumped strand `A` of
`jumpOverStrand A d.dual d.evDual`; `jumpOverTop_isModif` with `G := the sink E6₀ : d* ⊗ (A ⊗ d*) ⟶ d*` is the heart of the
sink brick (G4's decomposition: the sink passes the jump as the naturality of its passage, the creation by
`runitInvNaturality`/`blockInterchange`, the braiding by `braidNat` (= the brick `sinkAcrossZ₀'`), the associator by
`slotKappa`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

section JO2Helpers

omit [SyllepticMonoidalBicategory B] in
/-- Two trivial squares pasted horizontally are the trivial square of the composite letter (`unitSwapIso_comp` at the
identity boxes). -/
theorem jo2_triv_compNat {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    compNat (λ_ f ≪≫ (ρ_ f).symm) (λ_ g ≪≫ (ρ_ g).symm) = λ_ (f ≫ g) ≪≫ (ρ_ (f ≫ g)).symm := by
  rw [← unitSwapIso_refl_refl, ← unitSwapIso_refl_refl, ← unitSwapIso_refl_refl]
  exact unitSwapIso_comp _ _ _ f g

/-- `whiskerNatLeft G (lunitInvNaturality U_T)` is the strand square `blockInterchange G L•_T` inverted, followed by the unit
constraint `tensorIdRight G I T` inverted (`lunitInvNaturality_id`, `whiskerNatLeft_unitSwapIso'`). -/
theorem jo2_whiskerNatLeft_lunitInvNaturality_id {w w' : B} (G : w ⟶ w') (T : B) :
    whiskerNatLeft G (lunitInvNaturality (𝟙 T)) =
      (blockInterchange G (lunitInv T)).symm ≪≫
        whiskerLeftIso (𝟙 w ⊗ₘ lunitInv T) (tensorIdRight G (unitObj B) T).symm := by
  have e : (tensorFun B).map₂Iso (a := (w, T)) (b := (w', T)) (Iso.prod (Iso.refl G) (Iso.refl (𝟙 T))) =
      Iso.refl (G ⊗ₘ 𝟙 T) := Iso.ext (map₂_mkHom_id_id G (𝟙 T))
  rw [lunitInvNaturality_id, whiskerNatLeft_unitSwapIso', e, whiskerRightIso_refl', Iso.refl_trans,
    map₂Iso_prod_refl_symm]
  rfl

/-- `whiskerNatLeft G (whiskerNatRight (λ_S ≪≫ ρ_S⁻¹) U_T)` is the strand square `blockInterchange G (S ⊗ U_T)` inverted,
conjugated by the unit constraints `tensorIdRight G Z T`, `tensorIdRight G W T` (`whiskerNatRight_triv_eq_blockInterchange`,
`blockInterchange_id_right`, `whiskerNatLeft_unitSwapIso'`). -/
theorem jo2_whiskerNatLeft_whiskerNatRight_triv {w w' : B} (G : w ⟶ w') {Z W : B} (S : Z ⟶ W) (T : B) :
    whiskerNatLeft G (whiskerNatRight (λ_ S ≪≫ (ρ_ S).symm) (𝟙 T)) =
      whiskerRightIso (tensorIdRight G Z T) (𝟙 w' ⊗ₘ (S ⊗ₘ 𝟙 T)) ≪≫ (blockInterchange G (S ⊗ₘ 𝟙 T)).symm ≪≫
        whiskerLeftIso (𝟙 w ⊗ₘ (S ⊗ₘ 𝟙 T)) (tensorIdRight G W T).symm := by
  rw [whiskerNatRight_triv_eq_blockInterchange, blockInterchange_id_right, whiskerNatLeft_unitSwapIso',
    map₂Iso_prod_refl_symm]
  rfl

/-- **Stay's `λ•'_{w,T}` is natural in the strand `w`**: along `G : w ⟶ w'`, `lunitInvTensor' w' T` and
`lunitInvTensor' w T` are a modification from `lunitInvNaturality (G ⊗ U_T)` to `(lunitInvNaturality G ⊗ U_T) ; a_{(U_I,G,U_T)}`
(`lunitInvTensor_block_isModif` read through the counit of `a` by `IsModif.varTgtLast`; mirror of
`lunitInvTensor'_isModif`). -/
theorem jo2_lunitInvTensor'_strand {w w' : B} (G : w ⟶ w') (T : B) :
    IsModif (lunitInvNaturality (G ⊗ₘ 𝟙 T))
      (compNat (whiskerNatRight (lunitInvNaturality G) (𝟙 T)) (assocNat (𝟙 (unitObj B)) G (𝟙 T)))
      (lunitInvTensor' w' T).hom (lunitInvTensor' w T).hom := by
  have hε : IsModif (idNat (𝟙 (unitObj B) ⊗ₘ (G ⊗ₘ 𝟙 T)))
      (compNat (assocInvNat (𝟙 (unitObj B)) G (𝟙 T)) (assocNat (𝟙 (unitObj B)) G (𝟙 T)))
      (assocCounit (unitObj B) w' T).symm.hom (assocCounit (unitObj B) w T).symm.hom :=
    IsModif.symm (θ := assocCounit (unitObj B) w' T) (θ' := assocCounit (unitObj B) w T)
      (assocCounit_isModif (𝟙 (unitObj B)) G (𝟙 T))
  have h := IsModif.varTgtLast hε (lunitInvTensor_block_isModif G T)
  unfold lunitInvTensor'
  exact IsModif.symm (θ := varTgtLast (assocCounit (unitObj B) w' T).symm (lunitInvTensor w' T))
    (θ' := varTgtLast (assocCounit (unitObj B) w T).symm (lunitInvTensor w T)) h

/-- **The square `a_{(S, U_r, U_T)}` of `a` is natural in the middle strand**: along `E : r ⟶ r'` its instances satisfy the
modification axiom from `(blockInterchange S E ⊗ U_T) ; a_{(U_W,E,U_T)}` to `a_{(U_Z,E,U_T)} ; ⊗(λ_S ≪≫ ρ_S⁻¹, idNat E ⊗ U_T)`
(`IsModif.interchange` of `a`; the `a`-mirror of `assocInvNat_mid_isModif`). -/
theorem jo2_assocNat_mid_strand {Z W : B} (S : Z ⟶ W) {r r' : B} (E : r ⟶ r') (T : B) :
    IsModif (compNat (whiskerNatRight (blockInterchange S E) (𝟙 T)) (assocNat (𝟙 W) E (𝟙 T)))
      (compNat (assocNat (𝟙 Z) E (𝟙 T))
        (postNat (tensorFun B) (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (whiskerNatRight (idNat E) (𝟙 T)))))
      (assocNat S (𝟙 r') (𝟙 T)).hom (assocNat S (𝟙 r) (𝟙 T)).hom := by
  have h := IsModif.interchange (assocEquiv B).hom
    (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (Iso.prod (idNat E) (ρ_ (𝟙 T) ≪≫ (λ_ (𝟙 T)).symm)) :
      (𝟙 Z ×ₘ (E ×ₘ 𝟙 T)) ≫ (S ×ₘ (𝟙 r' ×ₘ 𝟙 T)) ≅ (S ×ₘ (𝟙 r ×ₘ 𝟙 T)) ≫ (𝟙 W ×ₘ (E ×ₘ 𝟙 T)))
  rw [postNat_assocSource, postNat_assocTarget] at h
  simp only [whiskerNatRight_eq_postNat, blockInterchange_eq_postNat]
  exact h

/-- **The square `a•_{(U_w, S, U_T)}` of `a•` is natural in the first strand**: along `G : w ⟶ w'` its instances satisfy the
modification axiom from `(G ⊗ (λ_S ≪≫ ρ_S⁻¹ ⊗ U_T)) ; a•_{(G,U_W,U_T)}` to `a•_{(G,U_Z,U_T)} ; (blockInterchange G S)⁻¹ ⊗ U_T`
(`IsModif.interchange` of `a•`; the first-slot twin of `assocInvNat_mid_isModif`). -/
theorem jo2_assocInvNat_first_strand {w w' : B} (G : w ⟶ w') {Z W : B} (S : Z ⟶ W) (T : B) :
    IsModif (compNat (whiskerNatLeft G (whiskerNatRight (λ_ S ≪≫ (ρ_ S).symm) (𝟙 T))) (assocInvNat G (𝟙 W) (𝟙 T)))
      (compNat (assocInvNat G (𝟙 Z) (𝟙 T)) (whiskerNatRight (blockInterchange G S).symm (𝟙 T)))
      (assocInvNat (𝟙 w') S (𝟙 T)).hom (assocInvNat (𝟙 w) S (𝟙 T)).hom := by
  have h := IsModif.interchange (assocEquiv B).inv
    (Iso.prod (ρ_ G ≪≫ (λ_ G).symm) (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (ρ_ (𝟙 T) ≪≫ (λ_ (𝟙 T)).symm)) :
      (G ×ₘ (𝟙 Z ×ₘ 𝟙 T)) ≫ (𝟙 w' ×ₘ (S ×ₘ 𝟙 T)) ≅ (𝟙 w ×ₘ (S ×ₘ 𝟙 T)) ≫ (G ×ₘ (𝟙 W ×ₘ 𝟙 T)))
  rw [postNat_assocSource, postNat_assocTarget] at h
  rw [← whiskerNatLeft_triv_eq_blockInterchange_symm]
  simp only [whiskerNatRight_eq_postNat, whiskerNatLeft_eq_postNat]
  exact h

/-- **The inserted unit `U_w ⊗ η` is natural in the strand `w`**: along `G : w ⟶ w'`, `whiskerLeftEquivUnit w' η` and
`whiskerLeftEquivUnit w η` are a modification from `idNat (G ⊗ U_Y)` to the two strand squares `(blockInterchange G s)⁻¹ ;
(blockInterchange G s')⁻¹` (`IsModif.mapId`, `IsModif.map₂`, `tensorLeftComp_isModif_strand`; mirror of
`whiskerRightEquivUnit_isModif_rest`). -/
theorem jo2_whiskerLeftEquivUnit_strand {w w' : B} (G : w ⟶ w') {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y}
    (η : 𝟙 Y ≅ s ≫ s') :
    IsModif (idNat (G ⊗ₘ 𝟙 Y)) (compNat (blockInterchange G s).symm (blockInterchange G s').symm)
      (whiskerLeftEquivUnit w' η).hom (whiskerLeftEquivUnit w η).hom := by
  have hA := IsModif.symm (θ := (tensorFun B).mapId (w', Y)) (θ' := (tensorFun B).mapId (w, Y))
    (IsModif.mapId (tensorFun B) (G ×ₘ 𝟙 Y))
  rw [idNat_prod] at hA
  have hB := IsModif.map₂ (tensorFun B) ((IsModif.id (idNat G)).prod (IsModif.idNat_iso η))
  have e : postNat (tensorFun B) (Iso.prod (idNat G) (λ_ (s ≫ s') ≪≫ (ρ_ (s ≫ s')).symm)) =
      (blockInterchange G (s ≫ s')).symm := by
    rw [blockInterchange_symm_eq_whiskerNatLeft, whiskerNatLeft_eq_postNat]; rfl
  rw [e] at hB
  have hC := IsModif.symm (θ := tensorLeftComp w' s s') (θ' := tensorLeftComp w s s')
    (tensorLeftComp_isModif_strand G (λ_ s ≪≫ (ρ_ s).symm) (λ_ s' ≪≫ (ρ_ s').symm))
  simp only [jo2_triv_compNat, whiskerNatLeft_triv_eq_blockInterchange_symm] at hC
  unfold whiskerLeftEquivUnit
  exact IsModif.trans (A := ((tensorFun B).mapId (w', Y)).symm) (A' := ((tensorFun B).mapId (w, Y)).symm)
    (B := (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 w')) η) ≪≫ (tensorLeftComp w' s s').symm)
    (B' := (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 w)) η) ≪≫ (tensorLeftComp w s s').symm) hA
    (IsModif.trans (A := (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 w')) η))
      (A' := (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 w)) η))
      (B := (tensorLeftComp w' s s').symm) (B' := (tensorLeftComp w s s').symm) hB hC)

end JO2Helpers

section StrandCore

variable {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

/-- **The core of the over-jump is natural in the jumped strand** (the strand twin of `jo_jumpOverCore_isModif`): along
`G : w ⟶ w'`, `jumpOverStrandCore S w' T` and `jumpOverStrandCore S w T` are a modification from the squares of the two
letters `L•_{w⊗T}`, `S ⊗ U_{w⊗T}` (`lunitInvNaturality (G ⊗ U_T)`, `blockInterchange S (G ⊗ U_T)`) to the squares of the five
letters of the core's target (`(blockInterchange G L•_T)⁻¹`, `(blockInterchange G (S ⊗ U_T))⁻¹`, `a•_{(G,U_Z,U_T)}` after the
unit constraint `tensorIdRight G Z T`, `braidNat G U_Z ⊗ U_T`, `a_{(U_Z,G,U_T)}`). Factor by factor:
`jo2_lunitInvTensor'_strand`, `tensorIdRight_isModif_mid` with `jo2_assocNat_mid_strand`, `trComp₂₃_whiskerNatRight_isModif`
of `jumpOverCell_isModif`, `middleTwoUnitorRev_strand_isModif`, `jo2_assocInvNat_first_strand`, with `IsModif.associator`
between; the unit constraints of the first two target letters move into `a•`'s square by
`jo2_whiskerNatLeft_lunitInvNaturality_id`, `jo2_whiskerNatLeft_whiskerNatRight_triv` and `compNat_conj_middle`. -/
theorem jo2_jumpOverCore_strand_isModif {w w' : B} (G : w ⟶ w') (T : B) :
    IsModif (compNat (lunitInvNaturality (G ⊗ₘ 𝟙 T)) (blockInterchange S (G ⊗ₘ 𝟙 T)))
      (compNat (compNat (blockInterchange G (lunitInv T)).symm (blockInterchange G (S ⊗ₘ 𝟙 T)).symm)
        (compNat (whiskerRightIso (tensorIdRight G (z₁ ⊗ z₂) T).symm (assocInv w' (z₁ ⊗ z₂) T) ≪≫
            assocInvNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 T))
          (compNat (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T)) (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T)))))
      (jumpOverStrandCore S w' T).hom (jumpOverStrandCore S w T).hom := by
  -- c1: Stay's lambda `λ•'_{w,T}` along `G`, whiskered right by `S ⊗ U_{w⊗T}`
  have c1 := IsModif.whiskerRight (jo2_lunitInvTensor'_strand G T) (blockInterchange S (G ⊗ₘ 𝟙 T))
  have r1 := IsModif.associator (whiskerNatRight (lunitInvNaturality G) (𝟙 T)) (assocNat (𝟙 (unitObj B)) G (𝟙 T))
    (blockInterchange S (G ⊗ₘ 𝟙 T))
  -- c2: the unit constraint and the associator letter under `L•_w ⊗ U_T`
  have c2a := IsModif.whiskerLeft (whiskerNatRight (lunitInvNaturality G) (𝟙 T))
    (IsModif.whiskerLeft (assocNat (𝟙 (unitObj B)) G (𝟙 T))
      (IsModif.symm (θ := tensorIdRight S w' T) (θ' := tensorIdRight S w T) (tensorIdRight_isModif_mid S G T)))
  have c2b := IsModif.whiskerLeft (whiskerNatRight (lunitInvNaturality G) (𝟙 T))
    (IsModif.symm (θ := assocNat S (𝟙 w') (𝟙 T)) (θ' := assocNat S (𝟙 w) (𝟙 T)) (jo2_assocNat_mid_strand S G T))
  have r2 := IsModif.associator_inv (whiskerNatRight (lunitInvNaturality G) (𝟙 T))
    (whiskerNatRight (blockInterchange S G) (𝟙 T)) (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T))
  -- c3: the whiskered jump, right-whiskered by `assoc Z w T`
  have c3 := IsModif.whiskerRight (trComp₂₃_whiskerNatRight_isModif (jumpOverCell_isModif G S) T)
    (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T))
  have r3 := IsModif.associator (whiskerNatRight (runitInvNaturality G) (𝟙 T))
    (compNat (whiskerNatRight (blockInterchange G S).symm (𝟙 T)) (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T)))
    (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T))
  -- c4: the middle unitor
  have c4 := IsModif.whiskerRight (middleTwoUnitorRev_strand_isModif G T)
    (compNat (compNat (whiskerNatRight (blockInterchange G S).symm (𝟙 T))
      (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T))) (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T)))
  have r4 := IsModif.associator (whiskerNatLeft G (lunitInvNaturality (𝟙 T))) (assocInvNat G (𝟙 (unitObj B)) (𝟙 T))
    (compNat (compNat (whiskerNatRight (blockInterchange G S).symm (𝟙 T))
      (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T))) (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T)))
  -- c5: `a•` at `(U_w, S, U_T)` along `G`, under `U_w ⊗ L•_T`
  have r5 := IsModif.whiskerLeft (whiskerNatLeft G (lunitInvNaturality (𝟙 T)))
    (IsModif.whiskerLeft (assocInvNat G (𝟙 (unitObj B)) (𝟙 T))
      (IsModif.associator (whiskerNatRight (blockInterchange G S).symm (𝟙 T))
        (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T)) (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T))))
  have r6 := IsModif.whiskerLeft (whiskerNatLeft G (lunitInvNaturality (𝟙 T)))
    (IsModif.associator_inv (assocInvNat G (𝟙 (unitObj B)) (𝟙 T)) (whiskerNatRight (blockInterchange G S).symm (𝟙 T))
      (compNat (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T)) (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T))))
  have c5 := IsModif.whiskerLeft (whiskerNatLeft G (lunitInvNaturality (𝟙 T)))
    (IsModif.whiskerRight (IsModif.symm (θ := assocInvNat (𝟙 w') S (𝟙 T)) (θ' := assocInvNat (𝟙 w) S (𝟙 T))
      (jo2_assocInvNat_first_strand G S T))
      (compNat (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T)) (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T))))
  have r7 := IsModif.whiskerLeft (whiskerNatLeft G (lunitInvNaturality (𝟙 T)))
    (IsModif.associator (whiskerNatLeft G (whiskerNatRight (λ_ S ≪≫ (ρ_ S).symm) (𝟙 T)))
      (assocInvNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 T))
      (compNat (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T)) (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T))))
  have r8 := IsModif.associator_inv (whiskerNatLeft G (lunitInvNaturality (𝟙 T)))
    (whiskerNatLeft G (whiskerNatRight (λ_ S ≪≫ (ρ_ S).symm) (𝟙 T)))
    (compNat (assocInvNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 T))
      (compNat (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T)) (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T))))
  have total := IsModif.trans' c1 (IsModif.trans' r1 (IsModif.trans' c2a (IsModif.trans' c2b (IsModif.trans' r2
    (IsModif.trans' c3 (IsModif.trans' r3 (IsModif.trans' c4 (IsModif.trans' r4 (IsModif.trans' r5
      (IsModif.trans' r6 (IsModif.trans' c5 (IsModif.trans' r7 r8))))))))))))
  -- the squares of the first three target letters in the form of the statement
  have eN : compNat (compNat (whiskerNatLeft G (lunitInvNaturality (𝟙 T)))
        (whiskerNatLeft G (whiskerNatRight (λ_ S ≪≫ (ρ_ S).symm) (𝟙 T))))
      (compNat (assocInvNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 T))
        (compNat (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T)) (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T)))) =
      compNat (compNat (blockInterchange G (lunitInv T)).symm (blockInterchange G (S ⊗ₘ 𝟙 T)).symm)
        (compNat (whiskerRightIso (tensorIdRight G (z₁ ⊗ z₂) T).symm (assocInv w' (z₁ ⊗ z₂) T) ≪≫
            assocInvNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 T))
          (compNat (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T)) (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T)))) := by
    rw [jo2_whiskerNatLeft_lunitInvNaturality_id, jo2_whiskerNatLeft_whiskerNatRight_triv, compNat_conj_middle,
      ← Iso.trans_assoc, ← whiskerRightIso_trans', Iso.symm_self_id, whiskerRightIso_refl', Iso.refl_trans,
      ← compNat_whiskerLeft, compNat_conj_middle, compNat_whiskerRight]
  have total' := IsModif.congr_sq total rfl eN
  refine IsModif.congr_cell total' ?_ ?_ <;>
  · simp only [jumpOverStrandCore, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, whiskerLeft_comp, id_whiskerRight,
      Category.comp_id, Category.id_comp, Category.assoc]
    bicategory

end StrandCore

section TopJump

variable {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

/-- **A mover passes the top jump**: along `G : W ⟶ W'`, `jumpOverTop W S : srcIns W S ≅ srcTop W S ≫ (b_{W,Z} ⊙ a)` and
`jumpOverTop W' S` are a modification from the passage of the insertion `srcBottomPast S G` to the passage of the created
pair (`runitInvNaturality G`, `(blockInterchange G S).symm`), of the braiding (`braidNat G (𝟙 Z)`) and of the associator
(`slotKappa z₁ z₂ G`). Mirror-and-extension of `jumpUnderCell_isModif` (JumpNaturality.lean l.131) to the whiskered cell:
`jumpOverTop W S = Iso.refl _ ≪⊗≫ whiskerRightIso (jumpOverCell W S) (assoc z₁ z₂ W) ≪⊗≫ Iso.refl _`
(NecklaceMoves.lean l.516); `srcBottomPast_eq_compNat` (SrcCarry) writes `srcBottomPast S G` as the pasting of
`lunitInvNaturality G`, `blockInterchange S G` and `slotKappa z₁ z₂ G`; then `jumpOverCell_isModif G S`
(JumpOverNat_stmt.lean / JumpOverNat) whiskered on the right by the idle associator letter (`IsModif.whiskerRight`,
`IsModif.associator`, `IsModif.compNatPaste`) and `IsModif.congr_sq` for the coherence isos of `≪⊗≫`. With `G` the sink
`sinkAtF F w` this is the sink brick's core (the `rest`-free part of G4's decomposition). -/
theorem jumpOverTop_isModif {W W' : B} (G : W ⟶ W') :
    IsModif (srcBottomPast S G)
      (compNat (compNat (runitInvNaturality G) (blockInterchange G S).symm)
        (compNat (braidNat G (𝟙 (z₁ ⊗ z₂))) (slotKappa z₁ z₂ G)))
      (jumpOverTop W' S).hom (jumpOverTop W S).hom := by
  have h₀ := IsModif.associator_inv (lunitInvNaturality G) (blockInterchange S G) (slotKappa z₁ z₂ G)
  have h₁ := IsModif.whiskerRight (jumpOverCell_isModif G S) (slotKappa z₁ z₂ G)
  have h₂ := IsModif.associator (runitInvNaturality G) (compNat (blockInterchange G S).symm (braidNat G (𝟙 (z₁ ⊗ z₂))))
    (slotKappa z₁ z₂ G)
  have h₃ := IsModif.whiskerLeft (runitInvNaturality G)
    (IsModif.associator (blockInterchange G S).symm (braidNat G (𝟙 (z₁ ⊗ z₂))) (slotKappa z₁ z₂ G))
  have h₄ := IsModif.associator_inv (runitInvNaturality G) (blockInterchange G S).symm
    (compNat (braidNat G (𝟙 (z₁ ⊗ z₂))) (slotKappa z₁ z₂ G))
  have total := IsModif.trans' h₀ (IsModif.trans' h₁ (IsModif.trans' h₂ (IsModif.trans' h₃ h₄)))
  refine IsModif.congr_cell (IsModif.congr_sq total (srcBottomPast_eq_compNat S G).symm rfl) ?_ ?_ <;>
  · simp only [jumpOverTop, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      id_whiskerRight, Category.comp_id, Category.id_comp]

end TopJump

section StrandJumpW

variable {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

/-- The crossing `⟦w ▷ (z₁ z₂)⟧ ⊗ T` is natural in the jumped strand `w`: a letter `G : w ⟶ w'` passes `U_w ⊗ a•_{z₁,z₂,T}`
(`blockInterchange`), `a•_{w,Z,T}` (the identities `U_Z ⊗ U_T` merged by `tensorIdRight`, then `assocInvNat G U_Z U_T`),
`b_{w,Z} ⊗ U_T` (`whiskerNatRight (braidNat G U_Z) U_T`), `a_{Z,w,T}` (`assocNat U_Z G U_T`) and `a_{z₁,z₂,w⊗T}`
(`slotKappa z₁ z₂ (G ⊗ U_T)`). Mirror of the letters of `jumpUnderStrand_strand_isModif` (JumpStackNat.lean l.205). -/
def crossOver_strandNat {w w' : B} (G : w ⟶ w') (T : B) :
    (G ⊗ₘ 𝟙 (z₁ ⊗ (z₂ ⊗ T))) ≫
        ((𝟙 w' ⊗ₘ assocInv z₁ z₂ T) ≫ assocInv w' (z₁ ⊗ z₂) T ≫ (braid w' (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
          assoc (z₁ ⊗ z₂) w' T ≫ assoc z₁ z₂ (w' ⊗ T)) ≅
      ((𝟙 w ⊗ₘ assocInv z₁ z₂ T) ≫ assocInv w (z₁ ⊗ z₂) T ≫ (braid w (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (z₁ ⊗ z₂) w T ≫
          assoc z₁ z₂ (w ⊗ T)) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (G ⊗ₘ 𝟙 T))) :=
  compNat (blockInterchange G (assocInv z₁ z₂ T)).symm
    (compNat (whiskerRightIso (tensorIdRight G (z₁ ⊗ z₂) T).symm _ ≪≫ assocInvNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 T))
      (compNat (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T))
        (compNat (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T)) (slotKappa z₁ z₂ (G ⊗ₘ 𝟙 T)))))

/-- **The jump over a strand is natural in the jumped strand**: along `G : w ⟶ w'`, `jumpOverStrand w T S` and
`jumpOverStrand w' T S` are a modification from the passage of the insertion `srcBottomPast S (G ⊗ U_T)` to the passage of
`U_w ⊗ ins_T S` (`(blockInterchange G (srcIns T S)).symm`) followed by the naturality letters of the crossing
(`crossOver_strandNat G T`). Mirror of `jumpUnderStrand_strand_isModif` (JumpStackNat.lean l.205-276): from
`jumpOverStrand_eq_core` (JumpOverNat_stmt.lean), the core is natural factor by factor in `w` — `lunitInvTensor'` at `G`,
`tensorIdRight`/`assocNat S (𝟙 w) (𝟙 T)` at `G` (`tensorIdRight_isModif_sqW`-type, SlideStrandNat; `assocNat` naturality),
the whiskered jump `trComp₂₃ (jumpOverCell w S) T` at `G` (`jumpOverCell_isModif G S` under `− ⊗ U_T`, `trComp₂₃_isModif`
of JumpStrandNat l.79 in its strand form), `middleTwoUnitorRev` at `G` (`middleTwoUnitorRev_isModif`-type in the strand,
UpperTriangle), `assocInvNat (𝟙 w) S (𝟙 T)` at `G` — then the inserted unit (`slotKappa_kappaInv_isModif`, Fuse) and the
tensorator (`tensorLeftComp₃_isModif_strand`, JumpStackNat l.92), pasted by the `IsModif` calculus. -/
theorem jumpOverStrand_strand_isModif {w w' : B} (G : w ⟶ w') (T : B) :
    IsModif (srcBottomPast S (G ⊗ₘ 𝟙 T))
      (compNat (blockInterchange G (lunitInv T ≫ (S ⊗ₘ 𝟙 T) ≫ assoc z₁ z₂ T)).symm (crossOver_strandNat G T))
      (jumpOverStrand w' T S).hom (jumpOverStrand w T S).hom := by
  rw [srcBottomPast_eq_compNat S (G ⊗ₘ 𝟙 T)]
  unfold crossOver_strandNat
  -- the core under the idle last letter `a_{z₁,z₂,w⊗T}`
  have s1 := IsModif.associator_inv (lunitInvNaturality (G ⊗ₘ 𝟙 T)) (blockInterchange S (G ⊗ₘ 𝟙 T)) (slotKappa z₁ z₂ (G ⊗ₘ 𝟙 T))
  have s2 := IsModif.whiskerRight (jo2_jumpOverCore_strand_isModif S G T) (slotKappa z₁ z₂ (G ⊗ₘ 𝟙 T))
  -- reassociate the five letters of the core's target with the idle letter
  have s3 := IsModif.associator (compNat (blockInterchange G (lunitInv T)).symm (blockInterchange G (S ⊗ₘ 𝟙 T)).symm) (compNat (whiskerRightIso (tensorIdRight G (z₁ ⊗ z₂) T).symm (assocInv w' (z₁ ⊗ z₂) T) ≪≫ assocInvNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 T)) (compNat (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T)) (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T)))) (slotKappa z₁ z₂ (G ⊗ₘ 𝟙 T))
  have s4 := IsModif.whiskerLeft (compNat (blockInterchange G (lunitInv T)).symm (blockInterchange G (S ⊗ₘ 𝟙 T)).symm) (IsModif.associator (whiskerRightIso (tensorIdRight G (z₁ ⊗ z₂) T).symm (assocInv w' (z₁ ⊗ z₂) T) ≪≫ assocInvNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 T)) (compNat (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T)) (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T))) (slotKappa z₁ z₂ (G ⊗ₘ 𝟙 T)))
  have s5 := IsModif.whiskerLeft (compNat (blockInterchange G (lunitInv T)).symm (blockInterchange G (S ⊗ₘ 𝟙 T)).symm) (IsModif.whiskerLeft (whiskerRightIso (tensorIdRight G (z₁ ⊗ z₂) T).symm (assocInv w' (z₁ ⊗ z₂) T) ≪≫ assocInvNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 T)) (IsModif.associator (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T)) (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T)) (slotKappa z₁ z₂ (G ⊗ₘ 𝟙 T))))
  -- insert the unit of `U_w ⊗ a_{z₁,z₂,T}`
  have s6 := IsModif.whiskerLeft (compNat (blockInterchange G (lunitInv T)).symm (blockInterchange G (S ⊗ₘ 𝟙 T)).symm)
    (IsModif.symm (θ := λ_ _) (θ' := λ_ _) (IsModif.leftUnitor (compNat (whiskerRightIso (tensorIdRight G (z₁ ⊗ z₂) T).symm (assocInv w' (z₁ ⊗ z₂) T) ≪≫ assocInvNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 T)) (compNat (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T)) (compNat (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T)) (slotKappa z₁ z₂ (G ⊗ₘ 𝟙 T)))))))
  have s7 := IsModif.whiskerLeft (compNat (blockInterchange G (lunitInv T)).symm (blockInterchange G (S ⊗ₘ 𝟙 T)).symm)
    (IsModif.whiskerRight (jo2_whiskerLeftEquivUnit_strand G (assocUnit z₁ z₂ T)) (compNat (whiskerRightIso (tensorIdRight G (z₁ ⊗ z₂) T).symm (assocInv w' (z₁ ⊗ z₂) T) ≪≫ assocInvNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 T)) (compNat (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T)) (compNat (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T)) (slotKappa z₁ z₂ (G ⊗ₘ 𝟙 T))))))
  -- reassociate to the two squares of the statement
  have s8 := IsModif.whiskerLeft (compNat (blockInterchange G (lunitInv T)).symm (blockInterchange G (S ⊗ₘ 𝟙 T)).symm) (IsModif.associator (blockInterchange G (assoc z₁ z₂ T)).symm (blockInterchange G (assocInv z₁ z₂ T)).symm (compNat (whiskerRightIso (tensorIdRight G (z₁ ⊗ z₂) T).symm (assocInv w' (z₁ ⊗ z₂) T) ≪≫ assocInvNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 T)) (compNat (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T)) (compNat (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T)) (slotKappa z₁ z₂ (G ⊗ₘ 𝟙 T))))))
  have s9 := IsModif.associator_inv (compNat (blockInterchange G (lunitInv T)).symm (blockInterchange G (S ⊗ₘ 𝟙 T)).symm) (blockInterchange G (assoc z₁ z₂ T)).symm (compNat (blockInterchange G (assocInv z₁ z₂ T)).symm (compNat (whiskerRightIso (tensorIdRight G (z₁ ⊗ z₂) T).symm (assocInv w' (z₁ ⊗ z₂) T) ≪≫ assocInvNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 T)) (compNat (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T)) (compNat (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T)) (slotKappa z₁ z₂ (G ⊗ₘ 𝟙 T))))))
  have s10 := IsModif.whiskerRight (IsModif.associator (blockInterchange G (lunitInv T)).symm (blockInterchange G (S ⊗ₘ 𝟙 T)).symm (blockInterchange G (assoc z₁ z₂ T)).symm) (compNat (blockInterchange G (assocInv z₁ z₂ T)).symm (compNat (whiskerRightIso (tensorIdRight G (z₁ ⊗ z₂) T).symm (assocInv w' (z₁ ⊗ z₂) T) ≪≫ assocInvNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 T)) (compNat (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T)) (compNat (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T)) (slotKappa z₁ z₂ (G ⊗ₘ 𝟙 T))))))
  -- the three letters of `U_w ⊗ ins_T S`
  have hT := tensorLeftComp₃_isModif_strand G (λ_ (lunitInv T) ≪≫ (ρ_ (lunitInv T)).symm)
    (λ_ (S ⊗ₘ 𝟙 T) ≪≫ (ρ_ (S ⊗ₘ 𝟙 T)).symm) (λ_ (assoc z₁ z₂ T) ≪≫ (ρ_ (assoc z₁ z₂ T)).symm)
  simp only [jo2_triv_compNat, whiskerNatLeft_triv_eq_blockInterchange_symm] at hT
  have s11 := IsModif.whiskerRight hT (compNat (blockInterchange G (assocInv z₁ z₂ T)).symm (compNat (whiskerRightIso (tensorIdRight G (z₁ ⊗ z₂) T).symm (assocInv w' (z₁ ⊗ z₂) T) ≪≫ assocInvNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 T)) (compNat (whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T)) (compNat (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T)) (slotKappa z₁ z₂ (G ⊗ₘ 𝟙 T))))))
  have total := IsModif.trans' s1 (IsModif.trans' s2 (IsModif.trans' s3 (IsModif.trans' s4 (IsModif.trans' s5
    (IsModif.trans' s6 (IsModif.trans' s7 (IsModif.trans' s8 (IsModif.trans' s9 (IsModif.trans' s10 s11)))))))))
  refine IsModif.congr_cell total ?_ ?_ <;>
  · rw [jumpOverStrand_eq_core]
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      whiskerLeft_comp, id_whiskerRight, Category.comp_id, Category.id_comp, Category.assoc]
    bicategory

end StrandJumpW

end BraidedMonoidalBicategory
end Cattrace
