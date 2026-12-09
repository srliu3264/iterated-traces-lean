import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpNaturality
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SlideStrandNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpen
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossNat

/-!
# The stacked jump is natural in the strand (G2's generic input for L1''₁(T); module `SlotUnitForms.JumpStackNat`)

For the stacked Ξ-stretch core L1''₁(T) (`jumpsUnderSource_eq_srcAcrossT₁`, G3's `SlotUnitForms.JumpXiCore`): the event
`U_{w₁} ⊗ ins E : w₁ ⊗ w₄ ⟶ w₁ ⊗ (v ⊗ w₄)` acts on the *strand* of the bundle jump `jumpUnderStrand (w₁ ⊗ w₄) T S`, so the
jump must be natural in its strand `W` along a 1-cell `G : W ⟶ W'` (G3's `jumpUnderStrand_isModif` is the naturality in the
stacking `T`). Letter by letter, from `jumpUnderStrand_eq_core`:

* `middleTwoUnitorMirror_strand_isModif`, `middleTwoUnitorRev_strand_isModif`, `middleTwoUnitorRev'_strand_isModif`:
  the middle 2-unitor and its inverse forms are natural in the strand (the strand twins of `middleTwoUnitorMirror_isModif`,
  `middleTwoUnitorRev_isModif`, `middleTwoUnitorRev'_isModif`; from `middleTwoUnitor_isModif f (𝟙 Y)` by the variations).
* `whiskerNatLeft_triv_eq_blockInterchange_symm`, `whiskerNatRight_triv_eq_blockInterchange`: the trivial square of a letter
  under a strand is the (inverse) block interchange.
* `tensorLeftComp₃_isModif_strand`, `trComp₂₃_whiskerNatRight_isModif`: the tensorators under a strand, `− ⊗ U_T` on a
  rewriting of two events into three.
* `jumpCore_strand_isModif`: the core of the stacked jump is natural in the strand (the strand twin of G3's
  `jumpCore_isModif`).
* `jumpUnderStrand_strand_isModif`: **the stacked jump is natural in the strand**, from `whiskerNatLeft G (srcBottomPast S U_T)`
  to `srcBottomPast S (G ⊗ U_T)` pasted with the naturality letters of `crossUnder` at `G` (`slotKappaInv`,
  `assocInvNat U_Z G U_T`, `braidNat U_Z G ⊗ U_T`, `assocNat G U_Z U_T`, `G ⊗ κ_{z₁,z₂}`) — the letters of `srcAcrossCore`.

**Sorries.** None; every declaration uses `propext`, `Classical.choice`, `Quot.sound` only.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

noncomputable section

/-! ### The middle 2-unitor and its inverse forms are natural in the strand -/

/-- `middleTwoUnitorMirror X Y : U_X ⊗ L_Y ≅ a•_{X,I,Y} ⊙ (R_X ⊗ U_Y)` is natural in the strand `X`: along `f : X ⟶ X'`
(the strand twin of `middleTwoUnitorMirror_isModif`; `IsModif.varTgtFirst` of `middleTwoUnitor_isModif f (𝟙 Y)` with
`assocCounit_isModif f (𝟙 I) (𝟙 Y)`). -/
theorem middleTwoUnitorMirror_strand_isModif {X X' : B} (f : X ⟶ X') (Y : B) :
    IsModif (compNat (assocInvNat f (𝟙 (unitObj B)) (𝟙 Y)) (whiskerNatRight (runitNat f) (𝟙 Y)))
      (whiskerNatLeft f (lunitNat (𝟙 Y))) (middleTwoUnitorMirror X' Y).inv (middleTwoUnitorMirror X Y).inv := by
  have h := middleTwoUnitor_isModif f (𝟙 Y)
  unfold middleTwoUnitorSrcNat middleTwoUnitorTgtNat at h
  exact IsModif.varTgtFirst (assocCounit_isModif f (𝟙 (unitObj B)) (𝟙 Y)) h

/-- `middleTwoUnitorRev X Y : R•_X ⊗ U_Y ≅ (U_X ⊗ L•_Y) ⊙ a•_{X,I,Y}` is natural in the strand `X` (the strand twin of
`middleTwoUnitorRev_isModif`: the two variations of `middleTwoUnitorMirror_strand_isModif` along the whiskered unit of
`R_X` and counit of `L_Y`). -/
theorem middleTwoUnitorRev_strand_isModif {X X' : B} (f : X ⟶ X') (Y : B) :
    IsModif (whiskerNatRight (runitInvNaturality f) (𝟙 Y))
      (compNat (whiskerNatLeft f (lunitInvNaturality (𝟙 Y))) (assocInvNat f (𝟙 (unitObj B)) (𝟙 Y)))
      (middleTwoUnitorRev X' Y).hom (middleTwoUnitorRev X Y).hom := by
  have hM := middleTwoUnitorMirror_strand_isModif f Y
  have hin := IsModif.varSrcLast (whiskerRightEquivUnit_isModif (runitUnit_isModif f) Y) hM
  have hout := IsModif.varTgtFirst
    (BraidedMonoidalBicategory.whiskerLeftEquivCounit_isModif (lunitCounit_isModif (𝟙 Y)) f) hin
  unfold middleTwoUnitorRev
  exact IsModif.symm hout

/-- `middleTwoUnitorRev' X Y : U_X ⊗ L•_Y ≅ (R•_X ⊗ U_Y) ⊙ a_{X,I,Y}` is natural in the strand `X` (the strand twin of
`middleTwoUnitorRev'_isModif`: the mate `varSrcLast` of `middleTwoUnitorRev_strand_isModif` along the counit of `a`). -/
theorem middleTwoUnitorRev'_strand_isModif {X X' : B} (f : X ⟶ X') (Y : B) :
    IsModif (whiskerNatLeft f (lunitInvNaturality (𝟙 Y)))
      (compNat (whiskerNatRight (runitInvNaturality f) (𝟙 Y)) (assocNat f (𝟙 (unitObj B)) (𝟙 Y)))
      (middleTwoUnitorRev' X' Y).hom (middleTwoUnitorRev' X Y).hom := by
  have hc := assocCounit_isModif f (𝟙 (unitObj B)) (𝟙 Y)
  unfold middleTwoUnitorRev'
  exact IsModif.varSrcLast hc.symm (middleTwoUnitorRev_strand_isModif f Y).symm

/-- The trivial square of `s` under a strand `G` is the inverse block interchange: `whiskerNatLeft G (λ_ s ≪≫ (ρ_ s).symm)
= (blockInterchange G s).symm`. -/
theorem whiskerNatLeft_triv_eq_blockInterchange_symm {X X' Y Y' : B} (G : X ⟶ X') (s : Y ⟶ Y') :
    whiskerNatLeft G (λ_ s ≪≫ (ρ_ s).symm) = (blockInterchange G s).symm := by
  rw [whiskerNatLeft_eq_postNat, blockInterchange_eq_postNat, postNat_symm']
  congr 1

/-- The trivial square of `S` whiskered right by `k` is the block interchange `blockInterchange S k`. -/
theorem whiskerNatRight_triv_eq_blockInterchange {Y Y' D D' : B} (S : Y ⟶ Y') (k : D ⟶ D') :
    whiskerNatRight (λ_ S ≪≫ (ρ_ S).symm) k = blockInterchange S k := by
  rw [whiskerNatRight_eq_postNat, blockInterchange_eq_postNat]

/-- `tensorLeftComp₃ Z s₁ s₂ s₃` is natural in the strand `Z` along `w : Z ⟶ Z'` (`tensorLeftComp_isModif_strand` twice;
the strand twin of `tensorLeftComp₃_isModif`). -/
theorem tensorLeftComp₃_isModif_strand {Z Z' : B} (w : Z ⟶ Z') {P Q R S T U V W : B} {x : P ⟶ Q} {s₁' : Q ⟶ R}
    {s₂' : R ⟶ S} {s₃' : S ⟶ T} {s₁ : P ⟶ U} {c₁ : U ⟶ R} {s₂ : U ⟶ V} {c₂ : V ⟶ S} {s₃ : V ⟶ W} {b : W ⟶ T}
    (m₁ : x ≫ s₁' ≅ s₁ ≫ c₁) (m₂ : c₁ ≫ s₂' ≅ s₂ ≫ c₂) (m₃ : c₂ ≫ s₃' ≅ s₃ ≫ b) :
    IsModif (compNat (whiskerNatLeft w m₁) (compNat (whiskerNatLeft w m₂) (whiskerNatLeft w m₃)))
      (whiskerNatLeft w (compNat m₁ (compNat m₂ m₃)))
      (tensorLeftComp₃ Z' s₁' s₂' s₃').hom (tensorLeftComp₃ Z s₁ s₂ s₃).hom := by
  unfold tensorLeftComp₃
  exact ((tensorLeftComp_isModif_strand w m₂ m₃).whiskerLeft _).comp
    (tensorLeftComp_isModif_strand w m₁ (compNat m₂ m₃))

end

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

noncomputable section

/-- `− ⊗ U_T` on a rewriting of two events into three (`trComp₂₃`) preserves the modification axiom, the squares being
whiskered by `𝟙 T` (`tensorRightComp_whiskerNatRight_isModif`, `whiskerNatRight_isModif`,
`tensorRightComp₃_whiskerNatRight_isModif`). -/
theorem trComp₂₃_whiskerNatRight_isModif {P Q R S S' U V W X X' : B} {x : P ⟶ Q} {a₁ : Q ⟶ R} {b₁ : R ⟶ S}
    {a : P ⟶ U} {y₁ : U ⟶ R} {b : U ⟶ S'} {y : S' ⟶ S} {a₁' : Q ⟶ V} {b₁' : V ⟶ W} {c₁' : W ⟶ S}
    {a' : P ⟶ X} {y₁' : X ⟶ V} {b' : X ⟶ X'} {y₂' : X' ⟶ W} {c' : X' ⟶ S'}
    {n₁ : x ≫ a₁ ≅ a ≫ y₁} {n₂ : y₁ ≫ b₁ ≅ b ≫ y} {n₁' : x ≫ a₁' ≅ a' ≫ y₁'} {n₂' : y₁' ≫ b₁' ≅ b' ≫ y₂'}
    {n₃' : y₂' ≫ c₁' ≅ c' ≫ y} {θ : a₁ ≫ b₁ ≅ a₁' ≫ b₁' ≫ c₁'} {θ' : a ≫ b ≅ a' ≫ b' ≫ c'}
    (h : IsModif (compNat n₁ n₂) (compNat n₁' (compNat n₂' n₃')) θ.hom θ'.hom) (T : B) :
    IsModif (compNat (whiskerNatRight n₁ (𝟙 T)) (whiskerNatRight n₂ (𝟙 T)))
      (compNat (whiskerNatRight n₁' (𝟙 T)) (compNat (whiskerNatRight n₂' (𝟙 T)) (whiskerNatRight n₃' (𝟙 T))))
      (trComp₂₃ θ T).hom (trComp₂₃ θ' T).hom := by
  have h₁ := tensorRightComp_whiskerNatRight_isModif n₁ n₂ (𝟙 T)
  have h₂ := whiskerNatRight_isModif h (𝟙 T)
  have h₃ := IsModif.symm (θ := tensorRightComp₃ a₁' b₁' c₁' T) (θ' := tensorRightComp₃ a' b' c' T)
    (tensorRightComp₃_whiskerNatRight_isModif n₁' n₂' n₃' T)
  refine IsModif.congr_cell (IsModif.trans' h₁ (IsModif.trans' h₂ h₃)) ?_ ?_ <;>
    simp only [trComp₂₃, trWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]

/-- **The core of the stacked jump is natural in the strand**: along `G : u ⟶ u'`, `jumpUnderStrandCore u' t S` and
`jumpUnderStrandCore u t S` are a modification from the squares of the two letters `U_u ⊗ L•_t`, `U_u ⊗ (S ⊗ U_t)` (the
strand squares `whiskerNatLeft G −`) to the squares of the five letters of the core's target (`lunitInvNaturality`,
`blockInterchange S −`, `assocInvNat U_Z G U_t`, `braidNat U_Z G ⊗ U_t`, `assocNat G U_Z U_t`). Factor by factor:
`middleTwoUnitorRev'_strand_isModif`, `assocNat_isModif_strand`, the whiskered jump (`jumpUnderCell_isModif` under
`trComp₂₃_whiskerNatRight_isModif`), `lunitInvTensor_block_isModif`, `assocInvNat_mid_isModif`, `tensorIdRight_isModif_mid`,
with `IsModif.associator` between (the strand twin of G3's `jumpCore_isModif`). -/
theorem jumpCore_strand_isModif {u u' : B} (G : u ⟶ u') (t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    IsModif
      (compNat (whiskerNatLeft G (lunitInvNaturality (𝟙 t)))
        (whiskerNatLeft G (whiskerNatRight (λ_ S ≪≫ (ρ_ S).symm) (𝟙 t))))
      (compNat (compNat (lunitInvNaturality (G ⊗ₘ 𝟙 t)) (blockInterchange S (G ⊗ₘ 𝟙 t)))
        (compNat (assocInvNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 t))
          (compNat (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) G) (𝟙 t)) (assocNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 t)))))
      (jumpUnderStrandCore u' t S).hom (jumpUnderStrandCore u t S).hom := by
  -- the letters' squares
  have c1 := IsModif.whiskerRight (middleTwoUnitorRev'_strand_isModif G t)
    (whiskerNatLeft G (whiskerNatRight (λ_ S ≪≫ (ρ_ S).symm) (𝟙 t)))
  have r1 := IsModif.associator (whiskerNatRight (runitInvNaturality G) (𝟙 t)) (assocNat G (𝟙 (unitObj B)) (𝟙 t))
    (whiskerNatLeft G (whiskerNatRight (λ_ S ≪≫ (ρ_ S).symm) (𝟙 t)))
  have c2 := IsModif.whiskerLeft (whiskerNatRight (runitInvNaturality G) (𝟙 t))
    (IsModif.symm (θ := assocNat (𝟙 u') S (𝟙 t)) (θ' := assocNat (𝟙 u) S (𝟙 t))
      (assocNat_isModif_strand (λ_ S ≪≫ (ρ_ S).symm) G t))
  rw [whiskerNatLeft_triv_eq_blockInterchange_symm] at c2
  have r2 := IsModif.associator_inv (whiskerNatRight (runitInvNaturality G) (𝟙 t))
    (whiskerNatRight (blockInterchange G S).symm (𝟙 t)) (assocNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 t))
  have c3 := IsModif.whiskerRight (trComp₂₃_whiskerNatRight_isModif (jumpUnderCell_isModif G S) t)
    (assocNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 t))
  have r3 := IsModif.associator (whiskerNatRight (lunitInvNaturality G) (𝟙 t))
    (compNat (whiskerNatRight (blockInterchange S G) (𝟙 t)) (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) G) (𝟙 t)))
    (assocNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 t))
  have c4 := IsModif.whiskerRight (lunitInvTensor_block_isModif G t)
    (compNat (compNat (whiskerNatRight (blockInterchange S G) (𝟙 t)) (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) G) (𝟙 t)))
      (assocNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 t)))
  have r4 := IsModif.associator (lunitInvNaturality (G ⊗ₘ 𝟙 t)) (assocInvNat (𝟙 (unitObj B)) G (𝟙 t))
    (compNat (compNat (whiskerNatRight (blockInterchange S G) (𝟙 t)) (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) G) (𝟙 t)))
      (assocNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 t)))
  have c5a := IsModif.symm (θ := assocInvNat S (𝟙 u') (𝟙 t)) (θ' := assocInvNat S (𝟙 u) (𝟙 t))
    (assocInvNat_mid_isModif S G t)
  have c5b := IsModif.whiskerRight (tensorIdRight_isModif_mid S G t) (assocInvNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 t))
  have r5 := IsModif.whiskerLeft (lunitInvNaturality (G ⊗ₘ 𝟙 t)) (IsModif.whiskerLeft (assocInvNat (𝟙 (unitObj B)) G (𝟙 t))
    (IsModif.associator (whiskerNatRight (blockInterchange S G) (𝟙 t)) (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) G) (𝟙 t))
      (assocNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 t))))
  have r6 := IsModif.whiskerLeft (lunitInvNaturality (G ⊗ₘ 𝟙 t)) (IsModif.associator_inv (assocInvNat (𝟙 (unitObj B)) G (𝟙 t))
    (whiskerNatRight (blockInterchange S G) (𝟙 t))
    (compNat (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) G) (𝟙 t)) (assocNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 t))))
  have c5 := IsModif.whiskerLeft (lunitInvNaturality (G ⊗ₘ 𝟙 t)) (IsModif.whiskerRight (IsModif.trans' c5a c5b)
    (compNat (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) G) (𝟙 t)) (assocNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 t))))
  have r7 := IsModif.whiskerLeft (lunitInvNaturality (G ⊗ₘ 𝟙 t)) (IsModif.associator (blockInterchange S (G ⊗ₘ 𝟙 t))
    (assocInvNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 t))
    (compNat (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) G) (𝟙 t)) (assocNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 t))))
  have r8 := IsModif.associator_inv (lunitInvNaturality (G ⊗ₘ 𝟙 t)) (blockInterchange S (G ⊗ₘ 𝟙 t))
    (compNat (assocInvNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 t))
      (compNat (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) G) (𝟙 t)) (assocNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 t))))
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

/-- **The stacked jump is natural in the strand**: along `G : u ⟶ u'`, `jumpUnderStrand u' t S` and `jumpUnderStrand u t S`
are a modification from the strand square of `U_u ⊗ ins_t S` (`whiskerNatLeft G (srcBottomPast S U_t)`) to the pasting
of `srcBottomPast S (G ⊗ U_t)` with the naturality letters of `crossUnder` at `G` (`slotKappaInv`, `assocInvNat U_Z G U_t`,
`braidNat U_Z G ⊗ U_t`, `assocNat G U_Z U_t`, `U_G ⊗ κ_{z₁,z₂}`). From `jumpUnderStrand_eq_core`: the tensorator
(`tensorLeftComp₃_isModif_strand`), the core (`jumpCore_strand_isModif`), the inserted unit of `a_{z₁,z₂,u⊗t}`
(`slotKappa_kappaInv_isModif`), with `IsModif.associator` between (the strand twin of G3's `jumpUnderStrand_isModif`). -/
theorem jumpUnderStrand_strand_isModif {u u' : B} (G : u ⟶ u') (t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    IsModif (whiskerNatLeft G (srcBottomPast S (𝟙 t)))
      (compNat (srcBottomPast S (G ⊗ₘ 𝟙 t))
        (compNat (slotKappaInv z₁ z₂ (G ⊗ₘ 𝟙 t))
          (compNat (assocInvNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 t))
            (compNat (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) G) (𝟙 t))
              (compNat (assocNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 t)) (whiskerNatLeft G (slotKappa z₁ z₂ (𝟙 t))))))))
      (jumpUnderStrand u' t S).hom (jumpUnderStrand u t S).hom := by
  rw [srcBottomPast_eq_compNat S (G ⊗ₘ 𝟙 t), srcBottomPast_eq_compNat S (𝟙 t),
    ← whiskerNatRight_triv_eq_blockInterchange S (𝟙 t)]
  -- the three letters of `U_u ⊗ ins_t S`
  have s1 := IsModif.symm (θ := tensorLeftComp₃ u' (lunitInv t) (S ⊗ₘ 𝟙 t) (assoc z₁ z₂ t))
    (θ' := tensorLeftComp₃ u (lunitInv t) (S ⊗ₘ 𝟙 t) (assoc z₁ z₂ t))
    (tensorLeftComp₃_isModif_strand G (lunitInvNaturality (𝟙 t)) (whiskerNatRight (λ_ S ≪≫ (ρ_ S).symm) (𝟙 t))
      (slotKappa z₁ z₂ (𝟙 t)))
  have s2 := IsModif.associator_inv (whiskerNatLeft G (lunitInvNaturality (𝟙 t)))
    (whiskerNatLeft G (whiskerNatRight (λ_ S ≪≫ (ρ_ S).symm) (𝟙 t))) (whiskerNatLeft G (slotKappa z₁ z₂ (𝟙 t)))
  -- the core, whiskered right by `U_u ⊗ a`
  have s3 := IsModif.whiskerRight (jumpCore_strand_isModif G t S) (whiskerNatLeft G (slotKappa z₁ z₂ (𝟙 t)))
  have s4 := IsModif.associator (compNat (lunitInvNaturality (G ⊗ₘ 𝟙 t)) (blockInterchange S (G ⊗ₘ 𝟙 t)))
    (compNat (assocInvNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 t))
      (compNat (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) G) (𝟙 t)) (assocNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 t))))
    (whiskerNatLeft G (slotKappa z₁ z₂ (𝟙 t)))
  have s5 := IsModif.whiskerLeft (compNat (lunitInvNaturality (G ⊗ₘ 𝟙 t)) (blockInterchange S (G ⊗ₘ 𝟙 t)))
    (IsModif.associator (assocInvNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 t))
      (compNat (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) G) (𝟙 t)) (assocNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 t)))
      (whiskerNatLeft G (slotKappa z₁ z₂ (𝟙 t))))
  have s6 := IsModif.whiskerLeft (compNat (lunitInvNaturality (G ⊗ₘ 𝟙 t)) (blockInterchange S (G ⊗ₘ 𝟙 t)))
    (IsModif.whiskerLeft (assocInvNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 t))
      (IsModif.associator (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) G) (𝟙 t)) (assocNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 t))
        (whiskerNatLeft G (slotKappa z₁ z₂ (𝟙 t)))))
  -- insert the unit of `a_{z₁,z₂,u⊗t}`
  have s7 := IsModif.whiskerLeft (compNat (lunitInvNaturality (G ⊗ₘ 𝟙 t)) (blockInterchange S (G ⊗ₘ 𝟙 t)))
    (IsModif.symm (θ := λ_ _) (θ' := λ_ _) (IsModif.leftUnitor (compNat (assocInvNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 t))
      (compNat (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) G) (𝟙 t))
        (compNat (assocNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 t)) (whiskerNatLeft G (slotKappa z₁ z₂ (𝟙 t))))))))
  have s8 := IsModif.whiskerLeft (compNat (lunitInvNaturality (G ⊗ₘ 𝟙 t)) (blockInterchange S (G ⊗ₘ 𝟙 t)))
    (IsModif.whiskerRight (IsModif.symm (θ := (assocUnit z₁ z₂ (u' ⊗ t)).symm)
      (θ' := (assocUnit z₁ z₂ (u ⊗ t)).symm) (slotKappa_kappaInv_isModif z₁ z₂ (G ⊗ₘ 𝟙 t)))
      (compNat (assocInvNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 t))
        (compNat (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) G) (𝟙 t))
          (compNat (assocNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 t)) (whiskerNatLeft G (slotKappa z₁ z₂ (𝟙 t)))))))
  -- reassociate to the two squares of the statement
  have s9 := IsModif.whiskerLeft (compNat (lunitInvNaturality (G ⊗ₘ 𝟙 t)) (blockInterchange S (G ⊗ₘ 𝟙 t)))
    (IsModif.associator (slotKappa z₁ z₂ (G ⊗ₘ 𝟙 t)) (slotKappaInv z₁ z₂ (G ⊗ₘ 𝟙 t))
      (compNat (assocInvNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 t))
        (compNat (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) G) (𝟙 t))
          (compNat (assocNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 t)) (whiskerNatLeft G (slotKappa z₁ z₂ (𝟙 t)))))))
  have s10 := IsModif.associator_inv (compNat (lunitInvNaturality (G ⊗ₘ 𝟙 t)) (blockInterchange S (G ⊗ₘ 𝟙 t)))
    (slotKappa z₁ z₂ (G ⊗ₘ 𝟙 t))
    (compNat (slotKappaInv z₁ z₂ (G ⊗ₘ 𝟙 t)) (compNat (assocInvNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 t))
      (compNat (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) G) (𝟙 t))
        (compNat (assocNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 t)) (whiskerNatLeft G (slotKappa z₁ z₂ (𝟙 t)))))))
  have s11 := IsModif.whiskerRight (IsModif.associator (lunitInvNaturality (G ⊗ₘ 𝟙 t))
    (blockInterchange S (G ⊗ₘ 𝟙 t)) (slotKappa z₁ z₂ (G ⊗ₘ 𝟙 t)))
    (compNat (slotKappaInv z₁ z₂ (G ⊗ₘ 𝟙 t)) (compNat (assocInvNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 t))
      (compNat (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) G) (𝟙 t))
        (compNat (assocNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 t)) (whiskerNatLeft G (slotKappa z₁ z₂ (𝟙 t)))))))
  have total := IsModif.trans' s1 (IsModif.trans' s2 (IsModif.trans' s3 (IsModif.trans' s4 (IsModif.trans' s5
    (IsModif.trans' s6 (IsModif.trans' s7 (IsModif.trans' s8 (IsModif.trans' s9 (IsModif.trans' s10 s11)))))))))
  refine IsModif.congr_cell total ?_ ?_ <;>
  · rw [jumpUnderStrand_eq_core]
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      whiskerLeft_comp, id_whiskerRight, Category.comp_id, Category.id_comp, Category.assoc]
    bicategory

end

end BraidedMonoidalBicategory
end Cattrace
