import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry

/-!
# The slot bricks at the closed slot, part `UpperTriangle`: the opened upper triangle `T*_A` past an event

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (imports the parts `Modif` and `SrcCarry`), the left twin of
Modif v4's `lowerTriangleOpen_isModif` / `lowerTriangleOpen_natural` / `lowerTriangleOpen_slide` for the upper triangle
`d.TStar = R•_A ⊙ (U_A ⊗ E*) ⊙ a• ⊙ (C* ⊗ U_A) ⊙ L_A` opened by `upperTriangleOpen` (G4's right dual-triangle brick).

* The stage lemmas of `upperTriangleOpen`, as modifications (`IsModif`): `middleTwoUnitorRev_isModif` (through
  `whiskerRightEquivUnit_isModif_rest`, the unit square of `runitEquiv` whiskered by a varying event, and
  `IsModif.idNat_iso`), `pentRevShift_isModif` (`pentRev_isModif` with the varying unit `assocUnit`),
  `leftTwoUnitorAssocInv_isModif` (Stay's `λ` for `a•`, from `leftTwoUnitor_isModif`).
* The unit-constraint conversions between the `blockInterchange` squares of the split chain and the stage squares, the
  mirrors of Modif's `sinkIn_eq`, `sinkOut_eq`, `pentIn_eq`, `whiskerNatRight_runitNat_id`, `whiskerNatRight_assocNat_id`,
  `whiskerNatLeft_whiskerRightIso`: `srcIn_eq`, `srcOut_eq`, `pentRevIn_eq`, `slotKappaInvIn_eq`, `whiskerNatRight_lunitNat_id`,
  `whiskerNatRight_assocInvNat_id`, `whiskerNatLeft_whiskerLeftIso`.
* `upperTriangleOpen_isModif`, `upperTriangleOpen_natural` (`blockInterchange d.TStar G` conjugated by the opened triangle
  is `compNat (tlComp₂₂ A (srcBottomPast d.evDual G)) (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ G))`) and its hom-level form
  `upperTriangleOpen_slide`, the statement G4's generated bridges use.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory (compNat)

namespace MonoidalBicategory

section Stages

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- Stay's `λ` for `a•` is natural in the strands: along `G : R ⟶ R'`, `leftTwoUnitorAssocInv X R : a•_{I,X,R} ⊙ (L_X ⊗ U_R)
≅ L_{X⊗R}` satisfies the axiom from `compNat (assocInvNat (𝟙 I) (𝟙 X) G) (whiskerNatRight (lunitNat (𝟙 X)) G)` to
`lunitNat (𝟙 X ⊗ₘ G)` (`leftTwoUnitor_isModif (𝟙 X) G` under `a•`, the counit of `a` at `(U, U, G)`, the unitor). -/
theorem leftTwoUnitorAssocInv_isModif (X : B) {R R' : B} (G : R ⟶ R') :
    IsModif (compNat (assocInvNat (𝟙 (unitObj B)) (𝟙 X) G) (whiskerNatRight (lunitNat (𝟙 X)) G))
      (lunitNat (𝟙 X ⊗ₘ G)) (leftTwoUnitorAssocInv X R').hom (leftTwoUnitorAssocInv X R).hom := by
  have h := leftTwoUnitor_isModif (𝟙 X) G
  unfold leftTwoUnitorSrcNat leftTwoUnitorTgtNat at h
  unfold leftTwoUnitorAssocInv
  exact (h.whiskerLeft (assocInvNat (𝟙 (unitObj B)) (𝟙 X) G)).comp
    ((IsModif.associator_inv _ _ _).comp
      (((assocCounit_isModif (𝟙 (unitObj B)) (𝟙 X) G).whiskerRight _).comp (IsModif.leftUnitor _)))

/-- `pentRevShift` is natural in the three strands: along `(g, h, k)` (first factor `𝟙 X`) its instances satisfy the axiom
from `compNat (assocInvNat (𝟙 X) (g ⊗ₘ h) k) (whiskerNatRight (assocInvNat (𝟙 X) g h) k)` to
`compNat (whiskerNatLeft (𝟙 X) (assocNat g h k)) (compNat (assocInvNat (𝟙 X) g (h ⊗ₘ k)) (assocInvNat (𝟙 X ⊗ₘ g) h k))`
(`IsModif.varSrcFirst` of `pentRev_isModif` along the unit of `a` whiskered by `X`). -/
theorem pentRevShift_isModif (X : B) {Y Y' Z Z' W W' : B} (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W ⟶ W') :
    IsModif (compNat (assocInvNat (𝟙 X) (g ⊗ₘ h) k) (whiskerNatRight (assocInvNat (𝟙 X) g h) k))
      (compNat (whiskerNatLeft (𝟙 X) (assocNat g h k))
        (compNat (assocInvNat (𝟙 X) g (h ⊗ₘ k)) (assocInvNat (𝟙 X ⊗ₘ g) h k)))
      (pentRevShift X Y' Z' W').hom (pentRevShift X Y Z W).hom := by
  unfold pentRevShift
  exact IsModif.varSrcFirst
    (IsModif.symm (θ := whiskerLeftEquivUnit X (assocUnit Y' Z' W')) (θ' := whiskerLeftEquivUnit X (assocUnit Y Z W))
      (whiskerLeftEquivUnit_isModif (assocUnit_isModif g h k) X))
    (pentRev_isModif (𝟙 X) g h k)

omit [MonoidalBicategory B] in
/-- A 2-isomorphism `e : 𝟙 Y ≅ g` is a modification between the identity squares along `𝟙 Y` (unitor naturality). -/
theorem IsModif.idNat_iso {Y : B} {g : Y ⟶ Y} (e : 𝟙 Y ≅ g) :
    IsModif (idNat (𝟙 Y)) (λ_ g ≪≫ (ρ_ g).symm) e.hom e.hom := by
  unfold IsModif
  simp only [idNat_hom, Iso.trans_hom, Iso.symm_hom]
  rw [leftUnitor_naturality_assoc, unitors_equal, rightUnitor_inv_naturality]
  simp

/-- The whiskered unit `whiskerRightEquivUnit η W : 𝟙 (Y ⊗ W) ≅ (s ⊗ U_W) ⊙ (s' ⊗ U_W)` is natural in the whiskering strand:
along `k : W ⟶ W'` its instances satisfy the axiom from `idNat (𝟙 Y ⊗ₘ k)` to
`compNat (blockInterchange s k) (blockInterchange s' k)` (`IsModif.mapId`, `IsModif.map₂` at the product square,
`tensorRightComp_inv_isModif`). -/
theorem whiskerRightEquivUnit_isModif_rest {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') {W W' : B}
    (k : W ⟶ W') :
    IsModif (idNat (𝟙 Y ⊗ₘ k)) (compNat (blockInterchange s k) (blockInterchange s' k))
      (whiskerRightEquivUnit η W').hom (whiskerRightEquivUnit η W).hom := by
  have hA := IsModif.symm (θ := (tensorFun B).mapId (Y, W')) (θ' := (tensorFun B).mapId (Y, W))
    (IsModif.mapId (tensorFun B) (𝟙 Y ×ₘ k))
  rw [idNat_prod] at hA
  have hB := IsModif.map₂ (tensorFun B) ((IsModif.idNat_iso η).prod (IsModif.id (idNat k)))
  have e : postNat (tensorFun B) (Iso.prod (λ_ (s ≫ s') ≪≫ (ρ_ (s ≫ s')).symm) (idNat k)) =
      blockInterchange (s ≫ s') k := (blockInterchange_eq_postNat _ _).symm
  rw [e] at hB
  unfold whiskerRightEquivUnit
  exact IsModif.trans (A := ((tensorFun B).mapId (Y, W')).symm) (A' := ((tensorFun B).mapId (Y, W)).symm)
    (B := (tensorFun B).map₂Iso (Iso.prod η (Iso.refl (𝟙 W'))) ≪≫ (tensorRightComp s s' W').symm)
    (B' := (tensorFun B).map₂Iso (Iso.prod η (Iso.refl (𝟙 W))) ≪≫ (tensorRightComp s s' W).symm) hA
    (IsModif.trans (A := (tensorFun B).map₂Iso (Iso.prod η (Iso.refl (𝟙 W'))))
      (A' := (tensorFun B).map₂Iso (Iso.prod η (Iso.refl (𝟙 W))))
      (B := (tensorRightComp s s' W').symm) (B' := (tensorRightComp s s' W).symm) hB
      (tensorRightComp_inv_isModif s s' k))

/-- **`middleTwoUnitorRev` is natural in the strands** (stage (2) of `upperTriangleOpen`, the mirror of
`lunitInvTensor_isModif`): along `G : R ⟶ R'`, `middleTwoUnitorRev X R : R•_X ⊗ U_R ≅ (U_X ⊗ L•_R) ⊙ a•_{X,I,R}` satisfies
the axiom from `blockInterchange (runitInv X) G` to `compNat (whiskerNatLeft (𝟙 X) (lunitInvNaturality G)) (slotKappaInv X I G)`
(the two variations of `middleTwoUnitorMirror_isModif` along the whiskered unit of `R` and counit of `L`). -/
theorem middleTwoUnitorRev_isModif (X : B) {R R' : B} (G : R ⟶ R') :
    IsModif (blockInterchange (runitInv X) G)
      (compNat (whiskerNatLeft (𝟙 X) (lunitInvNaturality G)) (slotKappaInv X (unitObj B) G))
      (middleTwoUnitorRev X R').hom (middleTwoUnitorRev X R).hom := by
  have hM := middleTwoUnitorMirror_isModif X G
  rw [whiskerNatRight_runitNat_id, ← compNat_conj_middle] at hM
  have hin := IsModif.varSrcLast (whiskerRightEquivUnit_isModif_rest (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) X) G)
    hM
  have hout := IsModif.varTgtFirst (BraidedMonoidalBicategory.whiskerLeftEquivCounit_isModif (lunitCounit_isModif G) (𝟙 X)) hin
  unfold middleTwoUnitorRev
  exact IsModif.symm hout

/-- `whiskerNatRight (lunitNat (𝟙 X)) G` is `blockInterchange (lunit X) G` read from the split box `(U_I ⊗ U_X) ⊗ G`
(the mirror of `whiskerNatRight_runitNat_id`). -/
theorem whiskerNatRight_lunitNat_id (X : B) {R R' : B} (G : R ⟶ R') :
    whiskerNatRight (lunitNat (𝟙 X)) G =
      whiskerRightIso (tensorIdLeft (unitObj B) X G) (lunit X ⊗ₘ 𝟙 R') ≪≫ blockInterchange (lunit X) G := by
  rw [lunitNat_id, whiskerNatRight_unitSwapIso, Iso.refl_symm, map₂Iso_prod_refl]
  ext
  simp [tensorIdLeft]

/-- `whiskerNatRight (assocInvNat (𝟙 X) (𝟙 Y) (𝟙 Z)) G` is `blockInterchange (assocInv X Y Z) G` conjugated by the unit
constraints of the split boxes (the mirror of `whiskerNatRight_assocNat_id`). -/
theorem whiskerNatRight_assocInvNat_id (X Y Z : B) {R R' : B} (G : R ⟶ R') :
    whiskerNatRight (assocInvNat (𝟙 X) (𝟙 Y) (𝟙 Z)) G =
      whiskerRightIso ((tensorFun B).map₂Iso
          (Iso.prod (tlWhisk X ((tensorFun B).mapId (Y, Z)) ≪≫ (tensorFun B).mapId (X, Y ⊗ Z)) (Iso.refl G)))
        (assocInv X Y Z ⊗ₘ 𝟙 R') ≪≫
        blockInterchange (assocInv X Y Z) G ≪≫
        whiskerLeftIso (assocInv X Y Z ⊗ₘ 𝟙 R) ((tensorFun B).map₂Iso
          (Iso.prod (tensorIdLeft X Y (𝟙 Z) ≪≫ (tensorFun B).mapId (X ⊗ Y, Z)).symm (Iso.refl G))) := by
  rw [assocInvNat_id_id_id, whiskerNatRight_unitSwapIso]

/-- The chain's square at a source `S : W ⟶ Y₁ ⊗ Y₂` of depth one, read from the box `(U_X ⊗ U_W) ⊗ G`: the block
interchange is `whiskerNatRight (whiskerNatLeft (𝟙 X) m) G` for the unit-swap square `m` of `S`, up to the unit constraint
`⊗(ι₃, 1)` on the way out (the mirror of `sinkIn_eq`). -/
theorem srcIn_eq (X Y₁ Y₂ W : B) (S : W ⟶ Y₁ ⊗ Y₂) {R R' : B} (G : R ⟶ R') :
    whiskerRightIso (tensorIdLeft X W G) ((𝟙 X ⊗ₘ S) ⊗ₘ 𝟙 R') ≪≫ blockInterchange (𝟙 X ⊗ₘ S) G =
      whiskerNatRight (whiskerNatLeft (𝟙 X) (unitSwapIso (Iso.refl (𝟙 W)) ((tensorFun B).mapId (Y₁, Y₂)) S)) G ≪≫
        whiskerLeftIso ((𝟙 X ⊗ₘ S) ⊗ₘ 𝟙 R) ((tensorFun B).map₂Iso (Iso.prod
          (tlWhisk X ((tensorFun B).mapId (Y₁, Y₂)) ≪≫ (tensorFun B).mapId (X, Y₁ ⊗ Y₂)) (Iso.refl G))) := by
  rw [whiskerNatLeft_unitSwapIso, whiskerNatRight_unitSwapIso]
  have e : tlWhisk X (Iso.refl (𝟙 W)) ≪≫ (tensorFun B).mapId (X, W) = (tensorFun B).mapId (X, W) := by
    unfold tlWhisk
    rw [map₂Iso_prod_refl, Iso.refl_trans]
  rw [e, map₂Iso_prod_symm]
  unfold tensorIdLeft
  rw [Iso.trans_assoc, Iso.trans_assoc, whiskerLeftIso_symm_self, Iso.trans_refl]

/-- The unit-swap square of a source `S : W ⟶ Y₁ ⊗ Y₂` whiskered by `G` is `blockInterchange S G` followed by the unit
constraint `ι_{Y₁,Y₂}⁻¹` on the way out (the mirror of `sinkOut_eq`). -/
theorem srcOut_eq (Y₁ Y₂ W : B) (S : W ⟶ Y₁ ⊗ Y₂) {R R' : B} (G : R ⟶ R') :
    whiskerNatRight (unitSwapIso (Iso.refl (𝟙 W)) ((tensorFun B).mapId (Y₁, Y₂)) S) G =
      blockInterchange S G ≪≫ whiskerLeftIso (S ⊗ₘ 𝟙 R) (tensorIdLeft Y₁ Y₂ G).symm := by
  rw [whiskerNatRight_unitSwapIso, map₂Iso_prod_refl, whiskerRightIso_refl', Iso.refl_trans, map₂Iso_prod_symm]
  rfl

/-- `whiskerNatRight (assocInvNat (𝟙 X) (𝟙 Y) (𝟙 Z)) G` closed by the unit constraint `⊗(ι_{X,Y} ▷ 1 ; ι, 1)` on the way out
is `blockInterchange (assocInv X Y Z) G` opened by `⊗(1 ◁ ι_{Y,Z} ; ι, 1)` on the way in (`whiskerNatRight_assocInvNat_id`
with its last factor cancelled): the entry to `pentRevShift_isModif`. -/
theorem pentRevIn_eq (X Y Z : B) {R R' : B} (G : R ⟶ R') :
    whiskerNatRight (assocInvNat (𝟙 X) (𝟙 Y) (𝟙 Z)) G ≪≫ whiskerLeftIso (assocInv X Y Z ⊗ₘ 𝟙 R)
        ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft X Y (𝟙 Z) ≪≫ (tensorFun B).mapId (X ⊗ Y, Z)) (Iso.refl G))) =
      whiskerRightIso ((tensorFun B).map₂Iso
          (Iso.prod (tlWhisk X ((tensorFun B).mapId (Y, Z)) ≪≫ (tensorFun B).mapId (X, Y ⊗ Z)) (Iso.refl G)))
        (assocInv X Y Z ⊗ₘ 𝟙 R') ≪≫ blockInterchange (assocInv X Y Z) G := by
  rw [whiskerNatRight_assocInvNat_id, map₂Iso_prod_symm, Iso.trans_assoc, Iso.trans_assoc, whiskerLeftIso_symm_self,
    Iso.trans_refl]

/-- `assocInvNat (𝟙 X ⊗ₘ 𝟙 Y) (𝟙 Z) G` closed by the unit constraint `⊗(ι_{X,Y} ▷ 1 ; ι, 1)` is `slotKappaInv (X ⊗ Y) Z G`
opened by `ι_{X,Y} ▷ (𝟙 Z ⊗ G)` (`assocInvNat_tensorIdLeft`): the exit of `pentRevShift_isModif` into the sink stage. -/
theorem slotKappaInvIn_eq (X Y Z : B) {R R' : B} (G : R ⟶ R') :
    assocInvNat (𝟙 X ⊗ₘ 𝟙 Y) (𝟙 Z) G ≪≫ whiskerLeftIso (assocInv (X ⊗ Y) Z R)
        ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft X Y (𝟙 Z) ≪≫ (tensorFun B).mapId (X ⊗ Y, Z)) (Iso.refl G))) =
      whiskerRightIso (tensorIdLeft X Y (𝟙 Z ⊗ₘ G)) (assocInv (X ⊗ Y) Z R') ≪≫ slotKappaInv (X ⊗ Y) Z G := by
  unfold slotKappaInv
  rw [← Iso.trans_assoc, assocInvNat_tensorIdLeft, Iso.trans_assoc, ← whiskerLeftIso_trans', map₂Iso_prod_trans]
  rfl

/-- `whiskerNatLeft f` of a square whose exit is rewritten by `φ`: the rewriting passes through `⊗` as `U_f ⊗ φ`
(the twin of `whiskerNatLeft_whiskerRightIso`). -/
theorem whiskerNatLeft_whiskerLeftIso {A A' : B} (f : A ⟶ A') {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y}
    {y y' : Y ⟶ Y'} (n : x ≫ s' ≅ s ≫ y) (φ : y ≅ y') :
    whiskerNatLeft f (n ≪≫ whiskerLeftIso s φ) =
      whiskerNatLeft f n ≪≫ whiskerLeftIso (𝟙 A ⊗ₘ s) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) φ)) := by
  rw [whiskerNatLeft_eq_postNat, whiskerNatLeft_eq_postNat, postNat_whiskerLeft]
  congr 1
  ext
  all_goals
    simp only [Iso.trans_hom, Iso.prod_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.refl_hom,
      CategoryTheory.prod_comp_fst, CategoryTheory.prod_comp_snd]
    simp

end Stages

end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory

section UpperTriangle

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **The opened upper triangle is a modification** (stage by stage, the left twin of `lowerTriangleOpen_isModif`):
the tensorators of stage (1) by `tensorRightComp_inv_isModif`, `middleTwoUnitorRev_isModif`, `assocInvNat_middle_isModif`
at the source `E*`, `pentRevShift_isModif`, `srcEventBox_isModif` at the sink `C*`, `leftTwoUnitorAssocInv_isModif`,
`tensorLeftComp₃_isModif`, with the unit constraints moved between the `blockInterchange` squares of stage (1) and the split
squares of stages (3)-(6) by `srcIn_eq`, `srcOut_eq`, `whiskerNatLeft_whiskerLeftIso`, `pentRevIn_eq`,
`slotKappaInvIn_eq`, `whiskerNatLeft_whiskerRightIso`, `whiskerNatRight_lunitNat_id`; the `≪⊗≫` glue is structural
(`bicategory`). -/
theorem upperTriangleOpen_isModif {A : B} (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') :
    IsModif (blockInterchange d.TStar G)
      (compNat (tlComp₂₂ A (srcBottomPast d.evDual G)) (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ G)))
      (d.upperTriangleOpen R').hom (d.upperTriangleOpen R).hom := by
  have h₁ := (tensorRightComp_inv_isModif (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ assocInv A d.dual A) ≫
      (d.coevDual ⊗ₘ 𝟙 A)) (lunit A) G).comp
    (((tensorRightComp_inv_isModif ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) G).comp
      (((tensorRightComp_inv_isModif (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A) G).comp
        ((tensorRightComp_inv_isModif (runitInv A) (𝟙 A ⊗ₘ d.evDual) G).whiskerRight
          (blockInterchange (assocInv A d.dual A) G))).whiskerRight
        (blockInterchange (d.coevDual ⊗ₘ 𝟙 A) G))).whiskerRight (blockInterchange (lunit A) G))
  have h₂ := (middleTwoUnitorRev_isModif A G).whiskerRight (compNat (blockInterchange (𝟙 A ⊗ₘ d.evDual) G)
    (compNat (blockInterchange (assocInv A d.dual A) G)
      (compNat (blockInterchange (d.coevDual ⊗ₘ 𝟙 A) G) (blockInterchange (lunit A) G))))
  have h₃₀ := (assocInvNat_middle_isModif A
      (unitSwapIso (Iso.refl (𝟙 (unitObj B))) ((tensorFun B).mapId (d.dual, A)) d.evDual) G).postWhisker
    ((tensorFun B).map₂Iso (Iso.prod
      (tlWhisk A ((tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, d.dual ⊗ A)) (Iso.refl G)))
  rw [compNat_whiskerLeft, compNat_whiskerLeft, ← srcIn_eq, srcOut_eq, whiskerNatLeft_whiskerLeftIso,
    compNat_conj_middle] at h₃₀
  have h₃ := (h₃₀.whiskerRight (compNat (blockInterchange (assocInv A d.dual A) G)
    (compNat (blockInterchange (d.coevDual ⊗ₘ 𝟙 A) G) (blockInterchange (lunit A) G)))).whiskerLeft
    (whiskerNatLeft (𝟙 A) (lunitInvNaturality G))
  have h₄₀ := ((pentRevShift_isModif A (𝟙 d.dual) (𝟙 A) G).postWhisker
    ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft A d.dual (𝟙 A) ≪≫ (tensorFun B).mapId (A ⊗ d.dual, A))
      (Iso.refl G)))).preWhisker
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (tensorIdLeft d.dual A G).symm))
  rw [compNat_whiskerLeft, compNat_whiskerLeft, compNat_whiskerLeft, pentRevIn_eq, slotKappaInvIn_eq,
    compNat_whiskerRight, compNat_whiskerRight, ← whiskerNatLeft_whiskerRightIso] at h₄₀
  have h₄ := ((h₄₀.whiskerRight (compNat (blockInterchange (d.coevDual ⊗ₘ 𝟙 A) G)
    (blockInterchange (lunit A) G))).whiskerLeft (whiskerNatLeft (𝟙 A) (blockInterchange d.evDual G))).whiskerLeft
    (whiskerNatLeft (𝟙 A) (lunitInvNaturality G))
  have h₅ := (((((srcEventBox_isModif d.coevDual A G).whiskerRight (blockInterchange (lunit A) G)).whiskerLeft
    (slotKappaInv A d.dual (𝟙 A ⊗ₘ G))).whiskerLeft (whiskerNatLeft (𝟙 A) (slotKappa d.dual A G))).whiskerLeft
    (whiskerNatLeft (𝟙 A) (blockInterchange d.evDual G))).whiskerLeft (whiskerNatLeft (𝟙 A) (lunitInvNaturality G))
  have h₆₀ := leftTwoUnitorAssocInv_isModif A G
  rw [whiskerNatRight_lunitNat_id] at h₆₀
  have h₆ := ((((h₆₀.whiskerLeft (blockInterchange d.coevDual (𝟙 A ⊗ₘ G))).whiskerLeft
    (slotKappaInv A d.dual (𝟙 A ⊗ₘ G))).whiskerLeft (whiskerNatLeft (𝟙 A) (slotKappa d.dual A G))).whiskerLeft
    (whiskerNatLeft (𝟙 A) (blockInterchange d.evDual G))).whiskerLeft (whiskerNatLeft (𝟙 A) (lunitInvNaturality G))
  have h₇ := (tensorLeftComp₃_isModif A (lunitInvNaturality G) (blockInterchange d.evDual G)
    (slotKappa d.dual A G)).whiskerRight (compNat (slotKappaInv A d.dual (𝟙 A ⊗ₘ G))
      (compNat (blockInterchange d.coevDual (𝟙 A ⊗ₘ G)) (lunitNat (𝟙 A ⊗ₘ G))))
  rw [tlComp₂₂_eq_whiskerNatLeft, srcBottomPast_eq_compNat, sinkBottomPast_eq_compNat]
  unfold TwoDualizableData.upperTriangleOpen
  refine IsModif.bicategoricalIsoComp h₁ ?_ (IsModif.bicategoricalIsoComp h₂ ?_ (IsModif.bicategoricalIsoComp h₃ ?_
    (IsModif.bicategoricalIsoComp h₄ ?_ (IsModif.bicategoricalIsoComp h₅ ?_ (IsModif.bicategoricalIsoComp h₆ ?_
      (IsModif.bicategoricalIsoComp h₇ ?_ (IsModif.id _)))))))
  all_goals
    unfold IsModif
    simp only [compNat_hom, slotKappa, slotKappaInv, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

/-- **The opened upper triangle moves past an event** (the left twin of `lowerTriangleOpen_natural`):
`blockInterchange d.TStar G` conjugated by `upperTriangleOpen` at both ends is the pasting of the source move
`U_A ⊗ srcBottomPast d.evDual G` and the sink move `sinkBottomPast d.coevDual (𝟙 A ⊗ₘ G)` (`upperTriangleOpen_isModif`). -/
theorem upperTriangleOpen_natural {A : B} (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') :
    blockInterchange d.TStar G ≪≫ whiskerRightIso (d.upperTriangleOpen R) (𝟙 A ⊗ₘ G) =
      whiskerLeftIso (𝟙 A ⊗ₘ G) (d.upperTriangleOpen R') ≪≫
        compNat (tlComp₂₂ A (srcBottomPast d.evDual G)) (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ G)) := by
  ext
  exact (d.upperTriangleOpen_isModif G).eq.symm

/-- `upperTriangleOpen_natural` solved for the slide of the opened pair `(E*, C*)` past an event `G : R₁ ⟶ R₂` (G4's
right dual-triangle brick): the opened triangle at `R₁` whiskered by `U_A ⊗ G`, then the inverse moves, is the block
interchange backwards followed by the opened triangle at `R₂`. -/
theorem upperTriangleOpen_slide {A : B} (d : TwoDualizableData A) {R₁ R₂ : B} (G : R₁ ⟶ R₂) :
    (d.upperTriangleOpen R₁).hom ▷ (𝟙 A ⊗ₘ G) ≫ (α_ _ _ _).hom ≫
        (𝟙 A ⊗ₘ (lunitInv R₁ ≫ (d.evDual ⊗ₘ 𝟙 R₁) ≫ assoc d.dual A R₁)) ◁
          (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ G)).inv ≫
        (α_ _ _ _).inv ≫
        (tlComp₂₂ A (srcBottomPast d.evDual G)).inv ▷
          (assocInv A d.dual (A ⊗ R₂) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ R₂)) ≫ lunit (A ⊗ R₂)) ≫
        (α_ _ _ _).hom =
      (blockInterchange d.TStar G).inv ≫ (𝟙 A ⊗ₘ G) ◁ (d.upperTriangleOpen R₂).hom := by
  have h := congrArg Iso.hom (d.upperTriangleOpen_natural G)
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
  rw [(Iso.eq_inv_comp _).mpr h, compNat_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc,
    hom_inv_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]

end UpperTriangle

end TwoDualizableData

end Cattrace
