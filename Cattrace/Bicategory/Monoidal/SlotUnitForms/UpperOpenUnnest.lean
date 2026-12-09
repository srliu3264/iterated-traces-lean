import Cattrace.Bicategory.Monoidal.SlotUnitForms.UpperOpenUnnest.Defs
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UpperOpenUnnest.SrcUnderLemmas
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UpperOpenUnnestY
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SlotBoxLowerNest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UpperOpenRegroup
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpenY
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpSquares
import Cattrace.Bicategory.Monoidal.SlotUnitForms.LunitTensorAssoc
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkTopCoreGlue

/-! # The two openings of the nested closed slot agree, upper triangle (`upperTriangleOpen_boxLower_unnestY`)

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (G3, a1c63, 2026-10-26); the upper twin of `LowerOpenUnnest`
(item 4'), for the pair `(A, Y)` with an arbitrary second strand `Y` (ZsOpenY's `slotEventsUnnestY`; `Y = A*` is the side-B
stage square `g1eBStg16`'s right opening `g1eBOp16A`, `Y = A* ⊗ (A ⊗ A*)` the enclosed slide of step 28). G4's opening of the
nested slot `a• ⊙ ((T*_A ⊗ U_Y) ⊗ U_R) ⊙ a` at the full rest, `slotBoxLower d.TStar R ≪≫ upperTriangleOpen (Y ⊗ R)`, equals the
pair-level opening followed by the left unnesting, `slotIso (upperTriangleOpen Y) R ≪≫ slotEventsUnnestY d Y R`.

**Route** (G2's upper dictionary `upperTriangleOpen_eq_regroup` at the rests `R` and `Y ⊗ R`). Writing `Q* = R• ⊙ (U_A ⊗ E*)`,
`P* = a• ⊙ (C* ⊗ U_A) ⊙ L` (`T*_A ≅ Q* ⊙ P*`), `Φ_X = srcNest A A* A X`:

* `SlotBoxLowerNest` (the generic sorry-free layer): `slotBoxLower'` with `slotBoxLower'_comp`, `slotBoxLower'_natural`, the nest
  coherence `nestAssoc`/`nestAssocInv`, the nest glue `nestGlue` (shared with the lower triangle: the dictionary inserts the same
  `srcNestCounit A A* A X` between the two blocks);
* the two block laws as GENERIC cores (`sorry`, with their routes), each the mirror of a lower-triangle core: `srcUnder_core`
  (a source `S` under the top strand `W`: `srcRegroupR S W` at the rests `Y`, `Y ⊗ T` against the source half of the unnesting —
  the mirror of `lowerOpen_sinkBlock`'s core for `sinkRegroupR`) and `sinkTop_core` (a sink `F` on the pair at the top:
  `sinkRegroup F r` at the rests `Y`, `Y ⊗ T` against the sink half of the unnesting — the mirror of a65b's `sh_core` for
  `srcRegroup`); `upperOpen_srcBlock`, `upperOpen_sinkBlock` are their instances at `(A*, A, evDual, A)` and `(A, A*, coevDual, A)`;
* `upperTriangleOpen_boxLower_unnestY`: the assembly (the dictionary at both rests, `slotBoxLower'_natural`, `slotBoxLower'_comp`,
  the tensorator toolkit `map₂_prod_id_*`, the two block laws and the nest glue after interchanges, `bicategory`) — the proof of
  `lowerTriangleOpen_boxLower_unnest` with the two blocks exchanged; `upperTriangleOpen_boxLower_unnest` is `Y = A*`.

The statements of the two cores are frozen (hand-off to the workers proving them); their proofs and the assembly are filled
in place. -/


universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]


section SrcUnderCore

variable (z₁ z₂ : B) (S : unitObj B ⟶ z₁ ⊗ z₂) (W Y T : B)

/-- **The source-under-the-strand block law** (generic core; `upperOpen_srcBlock` is its instance at `(A*, A, evDual, A)`). The
block `Q = R•_W ⊙ (U_W ⊗ S) : W → W ⊗ (z₁ ⊗ z₂)` with the nest `Φ_Y = srcNest W z₁ z₂ Y`, tensored with `U_T` and followed by the
three associators `Ψ` of the deeper rest, regrouped at the pair rest (`srcRegroupR S W Y`) and unnested (the source half of
`slotEventsUnnestY`: `a•` at `(U_W, E_Y, U_T)`, the counit of `a` at `(W, z₁ ⊗ (z₂ ⊗ Y), T)`, `tensorLeftComp₃`, `srcRegroup S Y T`),
equals: the nest coherence `ν = nestAssoc W z₁ z₂ Y T`, the lowering of the box `Q` (`slotBoxLower'`), the regroup at the full rest
(`srcRegroupR S W (Y ⊗ T)`). The mirror of the lower triangle's sink-under-the-strand law (`lowerOpen_sinkBlock`, G1's core).
Route: `ext`; unfold `srcRegroupR` (`tensorLeftComp₃`, `middleTwoUnitorRev'`, `assocNat (𝟙 W) S (𝟙 X)`, `tensorRightComp`),
`srcRegroup S Y T` (`tensorRightComp₃`, `lunitInvTensor Y T`, `assocInvNat S (𝟙 Y) (𝟙 T)`, `tensorIdRight`, `pentagonator z₁ z₂ Y T`,
`assocCounit (z₁ ⊗ z₂) Y T`), `nestAssoc` (`assocNat (𝟙 W) a (𝟙 T)`, `U_W ⊗ π_{z₁,z₂,Y,T}`, `π_{W,z₁⊗z₂,Y,T}`), `slotBoxLower'`. Content:
the pentagonator's modification axiom at `S` (`π_{W,z₁⊗z₂,Y,T}` against `π_{W,I,Y,T}`: `pentagonator_isModif`), Stay's `unit_XIZW`
(`middleTwoUnitorRev'` at `(W, Y ⊗ T)` against `(W, Y)`), Stay's `unit_IYZW` for `lunitInvTensor`, the two `π_{z₁,z₂,Y,T}`
cancelling, the pseudofunctor laws of `⊗`, interchanges, `bicategory` (a65b's `SH_ROUTE.md` §3–5 with the letters mirrored). -/
theorem srcUnder_core :
    whiskerLeftIso (assocInv W Y T)
        (whiskerRightIso (tensorRightComp ((runitInv W ≫ (𝟙 W ⊗ₘ S)) ⊗ₘ 𝟙 Y) (srcNest W z₁ z₂ Y) T ≪≫
            trWhisk (srcRegroupR S W Y).symm T)
          (assoc W (z₁ ⊗ (z₂ ⊗ Y)) T ≫ (𝟙 W ⊗ₘ assoc z₁ (z₂ ⊗ Y) T) ≫ (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ assoc z₂ Y T)))) ≪≫
      srcUnderUnnest W z₁ z₂ S Y T =
    Iso.refl _ ≪⊗≫
      whiskerLeftIso (assocInv W Y T ≫ (((runitInv W ≫ (𝟙 W ⊗ₘ S)) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) (nestAssoc W z₁ z₂ Y T) ≪⊗≫
      whiskerRightIso (slotBoxLower' (y₂ := Y) (runitInv W ≫ (𝟙 W ⊗ₘ S)) T) (srcNest W z₁ z₂ (Y ⊗ T)) ≪⊗≫
      (srcRegroupR S W (Y ⊗ T)).symm ≪⊗≫ Iso.refl _ := by
  have E := su_bookE_eq (assocCounit W Y T) (su_main_isModif z₁ z₂ S W Y T)
  rw [su_bookOfE_sqOfM, su_bookOfE_sqOfM] at E
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc] at E
  rw [← whiskerLeft_comp, whisker_exchange, whiskerLeft_comp] at E
  -- cancel the merging of the tail on both sides
  have E0 : (srcUnderUnnest W z₁ z₂ S Y T).inv ≫
      assocInv W Y T ◁ (((trWhisk (srcRegroupR S W Y) T).hom ≫
        (tensorRightComp ((runitInv W ≫ (𝟙 W ⊗ₘ S)) ⊗ₘ 𝟙 Y) (srcNest W z₁ z₂ Y) T).inv) ▷
        (assoc W (z₁ ⊗ (z₂ ⊗ Y)) T ≫ (𝟙 W ⊗ₘ assoc z₁ (z₂ ⊗ Y) T) ≫ (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ assoc z₂ Y T)))) =
      (srcRegroupR S W (Y ⊗ T)).hom ≫ (su_RHS' z₁ z₂ S W Y T).inv := by
    have E1 := congrArg (· ≫ assocInv W Y T ◁ ((((runitInv W ≫ (𝟙 W ⊗ₘ S)) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫
      (srcNest W z₁ z₂ Y ⊗ₘ 𝟙 T)) ◁ (assoc W (z₁ ⊗ (z₂ ⊗ Y)) T ◁
        (tensorLeftComp W (assoc z₁ (z₂ ⊗ Y) T) (𝟙 z₁ ⊗ₘ assoc z₂ Y T)).inv)) E
    simpa only [Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id] using E1
  clear E
  have E := E0
  have hR : (Iso.refl _ ≪⊗≫
      whiskerLeftIso (assocInv W Y T ≫ (((runitInv W ≫ (𝟙 W ⊗ₘ S)) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) (nestAssoc W z₁ z₂ Y T) ≪⊗≫
      whiskerRightIso (slotBoxLower' (y₂ := Y) (runitInv W ≫ (𝟙 W ⊗ₘ S)) T) (srcNest W z₁ z₂ (Y ⊗ T)) ≪⊗≫
      (srcRegroupR S W (Y ⊗ T)).symm ≪⊗≫ Iso.refl _ :
        assocInv W Y T ≫ (((((runitInv W ≫ (𝟙 W ⊗ₘ S)) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (srcNest W z₁ z₂ Y ⊗ₘ 𝟙 T)) ≫
          (assoc W (z₁ ⊗ (z₂ ⊗ Y)) T ≫ (𝟙 W ⊗ₘ assoc z₁ (z₂ ⊗ Y) T) ≫ (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ assoc z₂ Y T)))) ≅
        𝟙 W ⊗ₘ (lunitInv (Y ⊗ T) ≫ (S ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc z₁ z₂ (Y ⊗ T))) =
      su_RHS' z₁ z₂ S W Y T ≪≫ (srcRegroupR S W (Y ⊗ T)).symm := by
    ext
    simp only [su_RHS', bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Category.assoc, Category.comp_id, Category.id_comp, id_whiskerRight]
  rw [hR]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at E ⊢
  rw [Iso.inv_comp_eq] at E
  have e1 : (trWhisk (srcRegroupR S W Y).symm T).hom = (trWhisk (srcRegroupR S W Y) T).inv := rfl
  rw [e1]
  have hA : assocInv W Y T ◁
      (((tensorRightComp ((runitInv W ≫ (𝟙 W ⊗ₘ S)) ⊗ₘ 𝟙 Y) (srcNest W z₁ z₂ Y) T).hom ≫
        (trWhisk (srcRegroupR S W Y) T).inv) ▷
        (assoc W (z₁ ⊗ (z₂ ⊗ Y)) T ≫ (𝟙 W ⊗ₘ assoc z₁ (z₂ ⊗ Y) T) ≫ (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ assoc z₂ Y T)))) ≫
      assocInv W Y T ◁
      (((trWhisk (srcRegroupR S W Y) T).hom ≫
        (tensorRightComp ((runitInv W ≫ (𝟙 W ⊗ₘ S)) ⊗ₘ 𝟙 Y) (srcNest W z₁ z₂ Y) T).inv) ▷
        (assoc W (z₁ ⊗ (z₂ ⊗ Y)) T ≫ (𝟙 W ⊗ₘ assoc z₁ (z₂ ⊗ Y) T) ≫ (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ assoc z₂ Y T)))) = 𝟙 _ := by
    simp only [← whiskerLeft_comp, ← comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      id_whiskerRight, whiskerLeft_id]
  calc _ = assocInv W Y T ◁
        (((tensorRightComp ((runitInv W ≫ (𝟙 W ⊗ₘ S)) ⊗ₘ 𝟙 Y) (srcNest W z₁ z₂ Y) T).hom ≫
          (trWhisk (srcRegroupR S W Y) T).inv) ▷
          (assoc W (z₁ ⊗ (z₂ ⊗ Y)) T ≫ (𝟙 W ⊗ₘ assoc z₁ (z₂ ⊗ Y) T) ≫ (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ assoc z₂ Y T)))) ≫
        (assocInv W Y T ◁
          (((trWhisk (srcRegroupR S W Y) T).hom ≫
            (tensorRightComp ((runitInv W ≫ (𝟙 W ⊗ₘ S)) ⊗ₘ 𝟙 Y) (srcNest W z₁ z₂ Y) T).inv) ▷
            (assoc W (z₁ ⊗ (z₂ ⊗ Y)) T ≫ (𝟙 W ⊗ₘ assoc z₁ (z₂ ⊗ Y) T) ≫ (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ assoc z₂ Y T)))) ≫
          (su_RHS' z₁ z₂ S W Y T).hom ≫ (srcRegroupR S W (Y ⊗ T)).inv) := by
        rw [E]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
    _ = _ := by rw [← Category.assoc, hA, Category.id_comp]

end SrcUnderCore

section SinkTopCore

variable (y₁ y₂ : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) (r Y T : B)

/-- **The sink-on-the-pair block law** (generic core; `upperOpen_sinkBlock` is its instance at `(A, A*, coevDual, A)`). The nest
`Φ_Y• = srcNestInv y₁ y₂ r Y` tensored with `U_T` and followed by the block `P = a• ⊙ (F ⊗ U_r) ⊙ L_r : y₁ ⊗ (y₂ ⊗ r) → r`
tensored with `U_Y`, `U_T` and the associator `a_{r,Y,T}`, regrouped at the pair rest (`sinkRegroup F r Y`) and unnested (the sink
half of `slotEventsUnnestY`: the units of `a` at `(y₁, y₂ ⊗ (r ⊗ Y), T)` and `(y₂, r ⊗ Y, T)`, `sinkRegroup F (r ⊗ Y) T`,
`sinkBottomPast F a_{r,Y,T}`), equals: the unit of `a` at `(y₁ ⊗ (y₂ ⊗ r), Y, T)`, the lowering of the box `P` (`slotBoxLower'`),
the mate nest coherence `ν• = nestAssocInv y₁ y₂ r Y T`, the regroup at the full rest (`sinkRegroup F r (Y ⊗ T)`). The mirror of
a65b's `sh_core` (`srcRegroup S r` at the two rests, `srcBottomPast`): the same chase with the sink letters (`L` for `L•`,
`lunitTensor` for `lunitInvTensor`, `assocNat` for `assocInvNat`). Content: the associahedron on `(y₁, y₂, r, Y, T)`
(`pentagonator y₁ y₂ r X` of `sinkRegroup` at the nested rests against the two pentagonators of `ν•`), the pentagonator's
modification axiom at `F` (`pentagonator_isModif`), Stay's unit axiom for `L` (`sinkRegroup`'s `lunitTensor`-type cell at the
three rests), the pseudofunctor laws of `⊗`, interchanges, `bicategory` (a65b's `SH_ROUTE.md` §3–5 mirrored). -/
theorem sinkTop_core :
    whiskerRightIso (tensorRightComp (srcNestInv y₁ y₂ r Y) ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 Y) T ≪≫
          trWhisk (sinkRegroup F r Y).symm T) (assoc r Y T) ≪≫
      sinkTopUnnest y₁ y₂ F r Y T =
    Iso.refl _ ≪⊗≫
      whiskerLeftIso (srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T)
        (whiskerRightIso (assocUnit (y₁ ⊗ (y₂ ⊗ r)) Y T)
          ((((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ assoc r Y T)) ≪⊗≫
      whiskerLeftIso ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ (y₂ ⊗ r)) Y T)
        (slotBoxLower' (y₂ := Y) (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) T) ≪⊗≫
      whiskerRightIso (nestAssocInv y₁ y₂ r Y T) ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 (Y ⊗ T)) ≪⊗≫
      whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))
        (sinkRegroup F r (Y ⊗ T)).symm ≪⊗≫ Iso.refl _ := by
  exact Iso.ext (st_sinkTop_core_hom y₁ y₂ F r Y T)

end SinkTopCore

end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : TwoDualizableData A) (Y R : B)

/-- The `Q*`-block law of `T*_A` on the pair `(A, Y)`: `srcUnder_core` at `(A*, A, evDual, A, Y, R)`. -/
theorem upperOpen_srcBlock :
    whiskerLeftIso (assocInv A Y R)
        (whiskerRightIso (tensorRightComp ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ⊗ₘ 𝟙 Y) (srcNest A d.dual A Y) R ≪≫
            trWhisk (srcRegroupR d.evDual A Y).symm R)
          (assoc A (d.dual ⊗ (A ⊗ Y)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) R) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A Y R)))) ≪≫
      d.slotSrcEventUnnestY Y R =
    Iso.refl _ ≪⊗≫
      whiskerLeftIso (assocInv A Y R ≫ (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R)) (nestAssoc A d.dual A Y R) ≪⊗≫
      whiskerRightIso (slotBoxLower' (y₂ := Y) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) R) (srcNest A d.dual A (Y ⊗ R)) ≪⊗≫
      (srcRegroupR d.evDual A (Y ⊗ R)).symm ≪⊗≫ Iso.refl _ := by
  exact srcUnder_core d.dual A d.evDual A Y R

/-- The `P*`-block law of `T*_A` on the pair `(A, Y)`: `sinkTop_core` at `(A, A*, coevDual, A, Y, R)`. -/
theorem upperOpen_sinkBlock :
    whiskerRightIso (tensorRightComp (srcNestInv A d.dual A Y)
          ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 Y) R ≪≫
          trWhisk (sinkRegroup d.coevDual A Y).symm R) (assoc A Y R) ≪≫
      d.slotSinkEventUnnestY Y R =
    Iso.refl _ ≪⊗≫
      whiskerLeftIso (srcNestInv A d.dual A Y ⊗ₘ 𝟙 R)
        (whiskerRightIso (assocUnit (A ⊗ (d.dual ⊗ A)) Y R)
          ((((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ assoc A Y R)) ≪⊗≫
      whiskerLeftIso ((srcNestInv A d.dual A Y ⊗ₘ 𝟙 R) ≫ assoc (A ⊗ (d.dual ⊗ A)) Y R)
        (slotBoxLower' (y₂ := Y) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) R) ≪⊗≫
      whiskerRightIso (nestAssocInv A d.dual A Y R) ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 (Y ⊗ R)) ≪⊗≫
      whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ Y)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) R) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A Y R)))
        (sinkRegroup d.coevDual A (Y ⊗ R)).symm ≪⊗≫ Iso.refl _ := by
  exact sinkTop_core A d.dual d.coevDual A Y R

/-- **The two openings of the nested closed slot agree, upper triangle, general second strand**: G4's opening at the full
rest equals the pair-level opening followed by the left unnesting (`slotEventsUnnestY`). Proof: the dictionary
`upperTriangleOpen_eq_regroup` at `Y ⊗ R` and at `Y`, `slotBoxLower'_natural` (the re-association `T*_A ≅ Q* ⊙ P*`),
`slotBoxLower'_comp` (the lowering of `Q* ⊙ P*`), the tensorator toolkit on `slotIso` of the dictionary (`map₂_prod_id_comp`,
`_whiskerLeft`, `_whiskerRight`, `_associator_hom/inv`, `map₂_prod_id_leftUnitor_inv'`), then `upperOpen_sinkBlock`,
`upperOpen_srcBlock`, `nestGlue` after interchanges, and `bicategory`. -/
theorem upperTriangleOpen_boxLower_unnestY :
    slotBoxLower (y₂ := Y) d.TStar R ≪≫ d.upperTriangleOpen (Y ⊗ R) =
      slotIso (d.upperTriangleOpen Y) R ≪≫ slotEventsUnnestY d Y R := by
  exact uoy_assembly d Y R (upperOpen_srcBlock d Y R) (upperOpen_sinkBlock d Y R)

/-- The case `Y = A*` (the right opening `g1eBOp16A` of the side-B stage square 16): `slotEventsUnnestY d A* R` is
`slotEventsUnnest d R` by definition. -/
theorem upperTriangleOpen_boxLower_unnest (R : B) :
    slotBoxLower d.TStar R ≪≫ d.upperTriangleOpen (d.dual ⊗ R) =
      slotIso (d.upperTriangleOpen d.dual) R ≪≫ d.slotEventsUnnest R :=
  upperTriangleOpen_boxLower_unnestY d d.dual R

end TwoDualizableData

end Cattrace
